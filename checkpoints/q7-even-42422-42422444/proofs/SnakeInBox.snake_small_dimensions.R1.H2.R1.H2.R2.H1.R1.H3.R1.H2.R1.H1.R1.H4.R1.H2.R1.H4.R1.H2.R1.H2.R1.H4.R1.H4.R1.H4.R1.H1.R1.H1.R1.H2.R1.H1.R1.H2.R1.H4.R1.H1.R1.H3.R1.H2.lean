import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s37286 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 7969759141945038684196) (lf 90117)) (node (lf 127005875298467) (lf 16643981402) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490495625) (lf 9150503904843137646664) (lf 13490495625) (lf 13490495625)) (node (lf 2040039) (lf 7231790284410349322248) (lf 2040039) (lf 2040039))) (node (node (lf 900799099506311300) (lf 94560953106439) (lf 972886383511928902) (lf 900799099506311300)) (node (lf 12819226795) (lf 1053954470104891432) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 8486529212276024311894) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 7969885227341442498568) (lf 974951) (lf 974951))) (node (node (lf 14161191059) (lf 1008918473160097803) (lf 14161191059) (lf 14161191059)) (node (lf 34638710399003) (lf 8412679162496524402732) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426865737) (lf 137998105427980) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 7453367388276404027404) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 112162400469046) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 954868679756480570) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690051161) (lf 1130511269750145062) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195205) (lf 882806692101259286) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204359) (lf 3359103) (lf 891803990382477350) (lf 1204359)) (node (lf 58827831877675) (lf 963864884028997672) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 9150593976835685220424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164155175485482) (lf 5903651732698609958920) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 774698310208405636) (lf 136348502523944) (lf 972885279034245188) (lf 774698310208405636)) (node (lf 3959840787) (lf 1026943867054456872) (lf 3959840787) (lf 3959840787)) (node (lf 119311307530437) (lf 8634112177562782056544) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307144792) (lf 7453151215494289850380) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10256777031044682629126) (lf 1053959967663112203) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 954863182198292534) (lf 1564735) (lf 1564735)) (node (lf 1117015867454570708) (lf 1130496975025029142) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277089) (lf 8191048004439824875540) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454609) (lf 15301640250) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571875973) (lf 1026932871938015290) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101272225) (lf 138001460478000) (lf 15101272225) (lf 15101272225)) (node (lf 3342667) (lf 738675004505620506) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 12214919222) (lf 7969903258232626429990) (lf 4630618117)) (node (lf 26941055131685) (lf 1116992771199516712) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758931085) (lf 8412724216084984234060) (lf 13758931085) (lf 13758931085)) (node (lf 7449927759) (lf 7969732104954111623176) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695889) (lf 1008906381418037302) (lf 1695889) (lf 1695889)) (node (lf 34638307680295) (lf 9150404810258172526636) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470535) (lf 1130484879457419272) (lf 52232641470535) (lf 52232641470535)) (node (lf 210014640652382) (lf 7453178237092054122508) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 86871821664394) (lf 1117019160754192486) (lf 86871821664394) (lf 86871821664394)) (node (lf 105015575691422) (lf 8633941017687197483062) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241869909) (lf 1130507970409906202) (lf 6241869909) (lf 6241869909)) (node (lf 3391789) (lf 765693303735009300) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 117661166649416) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1053965465221333050) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442787) (lf 1130522266477199422) (lf 15772442787) (lf 15772442787)) (node (lf 3318163) (lf 7010501426313609642016) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 1106010) (lf 12348932144) (lf 73735)) (node (lf 11611226276) (lf 1026926274868150312) (lf 11611226276) (lf 11611226276)) (node (lf 14966972615) (lf 1117009263874228308) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 855785093397463048) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 918839882200645639) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 7527172396562072010796) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068439) (lf 666609718516678668) (lf 135804653068439) (lf 135804653068439)) (node (lf 3547567) (lf 828753600296828940) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020239884300) (lf 100067101294636) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 5033730115) (lf 8486466144289054965814) (lf 5033730115) (lf 5033730115)) (node (lf 6510338135) (lf 1130525562998865952) (lf 6510338135) (lf 6510338135)) (node (lf 3440955) (lf 8191327227616722354196) (lf 3440955) (lf 3440955))) (node (node (lf 15369281699) (lf 14227816532) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 9150548936441364922432) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 5460866824533992112136) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539303) (lf 999900283084193824) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 155659) (lf 3473785) (lf 891802890870849572) (lf 155659)) (node (lf 1035927981531652230) (lf 136354475212896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1777865) (lf 8412670170690432434248) (lf 1777865) (lf 1777865)) (node (lf 1876169) (lf 8191020976244990836744) (lf 1876169) (lf 1876169))) (node (node (lf 106507) (lf 100059182333963) (lf 999917876880851032) (lf 106507)) (node (lf 35737416605737) (lf 1008922871206674472) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 1035951066443415642) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 972852293685411848) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 1053954470104891403) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 1053936877918961708) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622509781) (lf 1130493676355878932) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227927) (lf 7969885229540465754124) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 123157516910646) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 1026926274868150330) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 1130525563401519142) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211591) (lf 7305766419586253045782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 3506559) (lf 882806693175001126) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1035922479140667432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576194228362) (lf 8265096220299510841420) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 137454725709994) (lf 6051252706886319079432) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 918828891447050372) (lf 94567328596012) (lf 8191327255104513048646) (lf 918828891447050372)) (node (lf 12282388643) (lf 1117018059967332392) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237781) (lf 137998105485324) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905708208312) (lf 5682272791614206427148) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 118209782145171) (lf 123154631229530) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 1026920777309962294) (lf 4362592287) (lf 4362592287)) (node (lf 52233044189211) (lf 1130511268676403222) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227943) (lf 828750302298767380) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453079184) (lf 109964048269376) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 963886874261880890) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 138003205521456) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 7231871359099246788634) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 1138746) (lf 855777391849898026) (lf 9463472261)) (node (lf 59926403964941) (lf 116553870164008) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 8486529206778466173004) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 7231871349203642138632) (lf 958547) (lf 958547))) (node (node (lf 1302663) (lf 105557411708939) (lf 1302663) (lf 1302663)) (node (lf 65424633159703) (lf 94564040261676) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 1130493675550572552) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 720652909414711308) (lf 3162371) (lf 3162371))) (node (node (lf 2214813717) (lf 475176) (lf 2214813717) (lf 2214813717)) (node (lf 11806208975238779502624) (lf 8265042165009354391606) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6510321741) (lf 1130525562596212762) (lf 6510321741) (lf 6510321741)) (node (lf 3178801) (lf 7969849205141493235732) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 126457259802696) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 7822320312737077985344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604257418382426180) (lf 1130512371275055172) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440993) (lf 7231871362397781671968) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122439) (lf 15033524320) (lf 972885277557686320) (lf 1122439)) (node (lf 1433647) (lf 918844280247222312) (lf 1433647) (lf 1433647)) (node (lf 1843407) (lf 8634103163766457532500) (lf 1843407) (lf 1843407)) (node (lf 1859795) (lf 972878683709308936) (lf 1859795) (lf 1859795))) (node (node (lf 1187981) (lf 1026926274868150283) (lf 1187981) (lf 1187981)) (node (lf 135802505322647) (lf 7822338316140471222316) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 1130491476795719692) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 7231889365801174908940) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 112161729380396) (lf 4228128799) (lf 4228128799)) (node (lf 5570650179) (lf 1026920777310224438) (lf 5570650179) (lf 5570650179)) (node (lf 6376087631) (lf 137999715532836) (lf 6376087631) (lf 6376087631)) (node (lf 3244351) (lf 7231817313704694988822) (lf 3244351) (lf 3244351))) (node (node (lf 15369281669) (lf 128657088397396) (lf 15369281669) (lf 15369281669)) (node (lf 1477229061188665352) (lf 1116998268757950528) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 13208400242012120989734) (lf 6051162634893771505672) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457387) (lf 8191237162221244547104) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 7305793448880598712356) (lf 548883)) (node (lf 26940786663433) (lf 136354877866086) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 963880277460566088) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 6124994647185017716744) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 112159514787880) (lf 7969876249829001691198) (lf 1155211)) (node (lf 11215841098488869093392) (lf 1026938369496236072) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 1053967664244621402) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 6051198665889813790732) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704425491) (lf 1008922874092453972) (lf 5704425491) (lf 5704425491)) (node (lf 11584825526706189451290) (lf 8486529189186280128556) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930391) (lf 1130507970007253012) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195163) (lf 8191029990041315360788) (lf 3195163) (lf 3195163))) (node (node (lf 4362346527) (lf 136351656640566) (lf 4362346527) (lf 4362346527)) (node (lf 125907571876035) (lf 954873077803057210) (lf 125907571876035) (lf 125907571876035)) (node (lf 1585320401323098144) (lf 1130507971483648042) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3342663) (lf 6272613645666841002010) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 117656804573195) (lf 999900283486847014) (lf 1597603)) (node (lf 129204361732267) (lf 864791188308672552) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 9150539935839179931724) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 7305631303900850290696) (lf 7315742765) (lf 7315742765))) (node (node (lf 385055) (lf 1116987274916986924) (lf 999917871914795096) (lf 385055)) (node (lf 12013838485) (lf 819749694074175532) (lf 12013838485) (lf 12013838485)) (node (lf 990910679573217428) (lf 137999716098084) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 892989) (lf 6051225687487578062860) (lf 892989) (lf 892989))) (node (node (lf 963870385950048390) (lf 128652189450330) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96111964126363120197550110) (lf 7379562420672666271798) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 50033349713947) (lf 137998776516630) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424553) (lf 7969714097152671875092) (lf 3424553) (lf 3424553))) (node (node (lf 2617548835) (lf 12885639232) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1026938369496236090) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023779) (lf 138001998348358) (lf 15504023779) (lf 15504023779)) (node (lf 3277145) (lf 882806692369694746) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 13422878792) (lf 7969849217236121141290) (lf 10000375941)) (node (lf 59926672416781) (lf 126450682773544) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989319) (lf 9150639015030982262860) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 8191102041038283653128) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 123151745236999) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503480342) (lf 1116987273641410604) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804250415303) (lf 138001058430984) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 7305631306099873546252) (lf 3227907) (lf 3227907))) (node (node (lf 1812111373) (lf 14227767336) (lf 1812111373) (lf 1812111373)) (node (lf 1441187618913386528) (lf 8265060179407863906358) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 761933) (lf 1130496975696117792) (lf 761933) (lf 761933)) (node (lf 3309873) (lf 7969876226739257507860) (lf 3309873) (lf 3309873))) (node (node (lf 8338730055520019054755) (lf 117661435084876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 8265060184905422045248) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789637) (lf 1130514570432561222) (lf 15369789637) (lf 15369789637)) (node (lf 3391845) (lf 882793492458635296) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122313) (lf 15436144742) (lf 972888576092618800) (lf 1122313)) (node (lf 7449485359) (lf 1026930672914726952) (lf 7449485359) (lf 7449485359)) (node (lf 15101173905) (lf 1026938369496268886) (lf 15101173905) (lf 15101173905)) (node (lf 991349) (lf 7305766411889671651336) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 109960223211592) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 8412634126500250615852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 76973666074636) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 882782497342357516) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 123156845821996) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 8634085132875273601078) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162911) (lf 1130514568150859812) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375425) (lf 6272631657866327261206) (lf 3375425) (lf 3375425))) (node (node (lf 30239724216359) (lf 125358687682646) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 8486529200181396406336) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 828739306377019400) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 972865487824945184) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 765703199339659302) (lf 1138821)) (node (lf 1333091880732508168) (lf 864785690750451752) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 58829979607107) (lf 1008916274136957000) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 7453160220494521352200) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 125351036780555) (lf 7453376426261984362564) (lf 1155085)) (node (lf 3959873587) (lf 125351037190184) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 1117021358502264922) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 828743704692031500) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 1117009264881107028) (lf 14295408773) (lf 14295408773)) (node (lf 499771) (lf 9150638997438796218412) (lf 499771) (lf 499771)) (node (lf 136903762026697) (lf 1130488178931875862) (lf 136903762026697) (lf 136903762026697)) (node (lf 3490077) (lf 7010456383720266088468) (lf 3490077) (lf 3490077))) (node (node (lf 6510092321) (lf 14227767354) (lf 6510092321) (lf 6510092321)) (node (lf 117111747322053) (lf 954875276826345530) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025179297) (lf 1130522265135022122) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162443) (lf 7231844337501482516506) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 327691) (lf 7969876236634862157862) (lf 1409359877)) (node (lf 1053937981860438154) (lf 100061598367784) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832738507) (lf 1026932871938129996) (lf 14832738507) (lf 14832738507)) (node (lf 7449960551) (lf 738665108900970504) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187979) (lf 918834388870463542) (lf 1187979) (lf 1187979)) (node (lf 101167016476820) (lf 7822239236948668891180) (lf 101167016476820) (lf 101167016476820)) (node (lf 1761367) (lf 138002266234954) (lf 1761367) (lf 1761367)) (node (lf 2048220) (lf 828747003226963980) (lf 2048220) (lf 2048220))) (node (node (lf 3959644179) (lf 1053965467436007520) (lf 3959644179) (lf 3959644179)) (node (lf 105565935550638) (lf 864791190053584950) (lf 105565935550638) (lf 105565935550638)) (node (lf 12765561280206010400794) (lf 765696606900404250) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244331) (lf 7231871355800711905300) (lf 3244331) (lf 3244331))) (node (node (lf 6644097059) (lf 128655746220096) (lf 6644097059) (lf 6644097059)) (node (lf 56629748359235) (lf 126450683035706) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772475619) (lf 16845832302) (lf 15772475619) (lf 15772475619)) (node (lf 3473755) (lf 8191210137324945391642) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 13690830859) (lf 107764488110128) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 918839882200645672) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695943) (lf 9150548947436481200212) (lf 1695943) (lf 1695943)) (node (lf 13651122103079349665842) (lf 7969759126551875895304) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1140957193) (lf 126453166161978) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 8265006130714777223212) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 1130514566271811592) (lf 122609976631447) (lf 122609976631447)) (node (lf 3318163) (lf 7010501415318493364236) (lf 3318163) (lf 3318163))) (node (node (lf 4093812749) (lf 15301640232) (lf 4093812749) (lf 4093812749)) (node (lf 12953567392) (lf 8265096208204882935862) (lf 12953567392) (lf 12953567392)) (node (lf 123160135106764) (lf 1130507970812559392) (lf 123160135106764) (lf 123160135106764)) (node (lf 3473719) (lf 7969885233938512265236) (lf 3473719) (lf 3473719))) (node (node (lf 55528088969221) (lf 126457528238156) (lf 55528088969221) (lf 55528088969221)) (node (lf 8486466157489772093574) (lf 9150503900445091135552) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 125909249589412) (lf 1130525565817438282) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539301) (lf 882806692772347936) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760605864921497911300) (lf 16643981319) (lf 972881985465417790) (lf 79791760605864921497911300)) (node (lf 4228243495) (lf 963882476215304232) (lf 4228243495) (lf 4228243495)) (node (lf 1843345) (lf 8412724221582542372950) (lf 1843345) (lf 1843345)) (node (lf 991351) (lf 7969876220142187741192) (lf 991351) (lf 991351))) (node (node (lf 3422740499) (lf 1117002668079775816) (lf 3422740499) (lf 3422740499)) (node (lf 16711622839) (lf 8412670155297269645356) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 1130511268005314572) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 855785093665898508) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 136350985551916) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 9150620988537844842550) (lf 15235342531) (lf 15235342531)) (node (lf 123160269275294) (lf 137999849750566) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506497) (lf 828755799991205910) (lf 3506497) (lf 3506497))) (node (node (lf 88859811084653856798556166) (lf 15033172058) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 8265060189303468556360) (lf 14564270279) (lf 14564270279)) (node (lf 1108012517094375590) (lf 5682263782215928414216) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359091) (lf 7969741127546529169444) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 765702103988781092) (lf 155653)) (node (lf 819750800901554310) (lf 125359358771296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270277) (lf 7896161336625625464904) (lf 14564270277) (lf 14564270277)) (node (lf 1892553) (lf 7305577260705321746440) (lf 1892553) (lf 1892553))) (node (node (lf 109960357789828) (lf 94567060045864) (lf 999907981276201030) (lf 109960357789828)) (node (lf 12819226791) (lf 1117004865827602472) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 9150611998930776129622) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 8191246156226359771144) (lf 974935) (lf 974935))) (node (node (lf 10403111059) (lf 1026932871938015243) (lf 10403111059) (lf 10403111059)) (node (lf 33539064422427) (lf 1008900880974168108) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769417) (lf 1130485979774369812) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195157) (lf 7969876222341210996748) (lf 3195157) (lf 3195157))) (node (node (lf 12819095707) (lf 116560447045686) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 963875879145439290) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690051105) (lf 1130512369261789222) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227973) (lf 909828289865531414) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335431) (lf 3383707) (lf 972868784883105830) (lf 1335431)) (node (lf 58827831894059) (lf 94564040146984) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206375243971) (lf 8634103157169387765832) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 6272586614173472079880) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 918813498284261508) (lf 136348770959400) (lf 7969903275824812474438) (lf 918813498284261508)) (node (lf 1499315) (lf 1035951066443415592) (lf 1499315) (lf 1499315)) (node (lf 121510330785941) (lf 9150621011627589025888) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130777) (lf 7969660049559096819724) (lf 16712130777) (lf 16712130777))) (node (node (lf 10256777044238822162438) (lf 1053959969877868630) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356244535) (lf 963870381587251254) (lf 35738356244535) (lf 35738356244535)) (node (lf 1117012018962530504) (lf 137998776008726) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178789) (lf 6125039689778361270292) (lf 3178789) (lf 3178789))) (node (node (lf 105563922088080) (lf 15435874362) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377247941) (lf 1035940071326974010) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764448) (lf 138001863180336) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457357) (lf 7231862351899992031258) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483200005) (lf 12214255627) (lf 8191327237512327004198) (lf 2483200005)) (node (lf 26941055131661) (lf 105557411708968) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738445) (lf 8486511192379956658252) (lf 14832738445) (lf 14832738445)) (node (lf 7449927727) (lf 6272640657369000624136) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302667) (lf 1026920777309929483) (lf 1302667) (lf 1302667)) (node (lf 30239992635415) (lf 864785690750566444) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 1130485978969063432) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652350) (lf 7969687071156861091852) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10604470410) (lf 1117021359777448042) (lf 10604470410) (lf 10604470410)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 6241869901) (lf 1130511268944838682) (lf 6241869901) (lf 6241869901)) (node (lf 3440941) (lf 7231889370199221420052) (lf 3440941) (lf 3440941))) (node (node (lf 12013838499) (lf 13422510152) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1117015860944044090) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8634112179769926238370) (lf 999903578733396030) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342687) (lf 747685502295261216) (lf 3342687) (lf 3342687)))) (node (node (node (lf 188423) (lf 1138778) (lf 882809985133166640) (lf 188423)) (node (lf 11611226252) (lf 1035933474257109032) (lf 11611226252) (lf 11611226252)) (node (lf 15101190349) (lf 8412724220483030745172) (lf 15101190349) (lf 15101190349)) (node (lf 2056419) (lf 882806691161735176) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 918839882200645643) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 8412616112101741101100) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 1130484879725854732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3383707) (lf 7969741114352389636108) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 11543199788) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 8634040096878999814198) (lf 5033746499) (lf 5033746499)) (node (lf 6510338127) (lf 137999447605280) (lf 6510338127) (lf 6510338127)) (node (lf 3506491) (lf 5903651740395191353366) (lf 3506491) (lf 3506491))) (node (node (lf 11611185285) (lf 123159530176596) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 1008911876090445888) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012121219142) (lf 5534653800828964536328) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359083) (lf 7969849211738563002400) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286731) (lf 3506553) (lf 972867685371478052) (lf 286731)) (node (lf 8486322024707295297670) (lf 126459138850916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270217) (lf 8486457146985404858440) (lf 14564270217) (lf 14564270217)) (node (lf 16711983305) (lf 666607519023661064) (lf 16711983305) (lf 16711983305))) (node (node (lf 221195) (lf 100064886702120) (lf 118759604731992) (lf 221195)) (node (lf 26941055115281) (lf 1026937269984591912) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134467) (lf 1053965465221333082) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 5534689831825006821388) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1053954472319729740) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051498) (lf 1116987273641672748) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 119311441764553) (lf 1130494775867523092) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277079) (lf 8191327223218675843084) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 125356540198966) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 1035933474257109050) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600517664) (lf 137999850258470) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227975) (lf 7969876227838769135638) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 3539327) (lf 891813892429758502) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 1053936877918584872) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1053954476615417994) (lf 8412670172889455689804) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1126029114627145898) (lf 6125039683181291503624) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 253969) (lf 918828891312324652) (lf 972886378545872966) (lf 253969)) (node (lf 12282388627) (lf 1053968763756265512) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 137998776573974) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 828744804203675660) (lf 2056427) (lf 2056427))) (node (node (lf 118209782210711) (lf 125351037190155) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576148527) (lf 1035927976698921014) (lf 34638576148527) (lf 34638576148527)) (node (lf 51133398212635) (lf 1130512368188047382) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260711) (lf 7010483405318030360596) (lf 3260711) (lf 3260711))) (node (node (lf 1008911880453079184) (lf 112163071557696) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172896167502018) (lf 116554273030202) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778806339) (lf 138003608223792) (lf 6778806339) (lf 6778806339)) (node (lf 3490133) (lf 765696602269892634) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000343173) (lf 12886007872) (lf 972870983906361386) (lf 10000343173)) (node (lf 26941055082509) (lf 6040272936) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 8634103159368411021388) (lf 5302214727) (lf 5302214727)) (node (lf 958515) (lf 7305658325498614562824) (lf 958515) (lf 958515))) (node (node (lf 1433735) (lf 9060433978) (lf 1433735) (lf 1433735)) (node (lf 11437260579116744491030) (lf 1026915279751823404) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610110881991) (lf 1130494775062216712) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 828750301761896460) (lf 3187075) (lf 3187075))) (node (node (lf 2214813709) (lf 12885426216) (lf 2214813709) (lf 2214813709)) (node (lf 1441187619047702576) (lf 9150485880549023481910) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 794717) (lf 137999044952090) (lf 794717) (lf 794717)) (node (lf 3211569) (lf 8191210134026410508308) (lf 3211569) (lf 3211569))) (node (node (lf 15235080355) (lf 128656283091016) (lf 15235080355) (lf 15235080355)) (node (lf 118210990497987) (lf 7896107289032050409536) (lf 118210990497987) (lf 118210990497987)) (node (lf 13134604257418382426148) (lf 1130522266879852612) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490145) (lf 7969741125347505913888) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1237127) (lf 15301927012) (lf 909835981346619440) (lf 1237127)) (node (lf 3288719403) (lf 954873077803057192) (lf 3288719403) (lf 3288719403)) (node (lf 15101173961) (lf 9150611997831264501844) (lf 15101173961) (lf 15101173961)) (node (lf 1859763) (lf 999900281473581064) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 1053947873035026443) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 7896125292435443646508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 1130493675819008012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260681) (lf 7453250294686092181516) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 116559775957036) (lf 6375612447) (lf 6375612447)) (node (lf 6644392003) (lf 1035927976699183158) (lf 6644392003) (lf 6644392003)) (node (lf 6376087583) (lf 138001058660388) (lf 6376087583) (lf 6376087583)) (node (lf 3277119) (lf 828750302432985110) (lf 3277119) (lf 3277119))) (node (node (lf 1026915284114751620) (lf 136353669906516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477229061188648968) (lf 8412724209487914467392) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 15504007367) (lf 6124949611188743929864) (lf 15504007367) (lf 15504007367)) (node (lf 3506539) (lf 7453376406470775062560) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548899) (lf 3375485) (lf 7969876235535350530084) (lf 548899)) (node (lf 26940786647049) (lf 136355146301546) (lf 26940786647049) (lf 26940786647049)) (node (lf 50032947060803) (lf 8265105225299742343240) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030211084363) (lf 6272568599774962565128) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1269899) (lf 117656804573224) (lf 8191237178713918963774) (lf 1269899)) (node (lf 11215908654132681342992) (lf 1035945568885194792) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 1117018059967332442) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 6124985642184786214924) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704425477) (lf 1026937272601968724) (lf 5704425477) (lf 5704425477)) (node (lf 11584834533905444192282) (lf 8634103141776224976940) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136903762043081) (lf 1130514567077117972) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244315) (lf 6125012668180596998164) (lf 3244315) (lf 3244315))) (node (node (lf 6509830175) (lf 12885426234) (lf 6509830175) (lf 6509830175)) (node (lf 117111747289283) (lf 963880277192015930) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321437) (lf 1130511270018580522) (lf 15101321437) (lf 15101321437)) (node (lf 3408201) (lf 720660605996105754) (lf 3408201) (lf 3408201)))) (node (node (node (lf 7158066364012550996100) (lf 123154362793995) (lf 101166210727974) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 900819985864507432) (lf 129204227498147) (lf 129204227498147)) (node (lf 59928551661581) (lf 8412679180088710447180) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693645) (lf 7969714090555602108424) (lf 7315693645) (lf 7315693645))) (node (node (lf 647199) (lf 100064886734902) (lf 647199) (lf 647199)) (node (lf 12416491669) (lf 7084369473998944649260) (lf 12416491669) (lf 12416491669)) (node (lf 972894631594852500) (lf 138000118751274) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 761917) (lf 6125012663782550487052) (lf 761917) (lf 761917))) (node (node (lf 963870386419851398) (lf 136348770959450) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691372719) (lf 7527136373262611120182) (lf 106115691372719) (lf 106115691372719)) (node (lf 12765570287955625001034) (lf 1130491477735243802) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3457321) (lf 8191075026037589147668) (lf 3457321) (lf 3457321))) (node (node (lf 2885984291) (lf 123158187999296) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 1117010363385823290) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772459235) (lf 138002266783818) (lf 15772459235) (lf 15772459235)) (node (lf 3359067) (lf 909828290133966874) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 13422362635) (lf 8191327239711350259754) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 128649974464552) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449731143) (lf 963886874530332756) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 765686706665242632) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 123151745237003) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 7379562415175108132908) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 1130507969201946632) (lf 119311441649815) (lf 119311441649815)) (node (lf 3252619) (lf 7969714092754625363980) (lf 3252619) (lf 3252619))) (node (node (lf 4093861901) (lf 14362001448) (lf 4093861901) (lf 4093861901)) (node (lf 106115691389089) (lf 8412634131997808754742) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305045) (lf 137999447097376) (lf 15101305045) (lf 15101305045)) (node (lf 3359031) (lf 8191237155624174780436) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 13690945612) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 8412634137495366893632) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789605) (lf 1130525565549002822) (lf 15369789605) (lf 15369789605)) (node (lf 3424613) (lf 972865486348222496) (lf 3424613) (lf 3424613)))) (node (node (node (lf 40134926016521) (lf 15435874315) (lf 999917870841004080) (lf 40134926016521)) (node (lf 3154468903) (lf 1053952271081603112) (lf 3154468903) (lf 3154468903)) (node (lf 1679505) (lf 1035945568885227606) (lf 1679505) (lf 1679505)) (node (lf 958565) (lf 7969849198544423469064) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 1026930675532202056) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 8486421102795223040044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 137998104920076) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 891789696731316236) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 125355869110316) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 9150593966940080570422) (lf 15235326147) (lf 15235326147)) (node (lf 123160269340878) (lf 1130525563267301412) (lf 123160269340878) (lf 123160269340878)) (node (lf 3408193) (lf 828752501456273430) (lf 3408193) (lf 3408193))) (node (node (lf 56628540153895) (lf 126458199326806) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270279) (lf 9150611986836148224064) (lf 14564270279) (lf 14564270279)) (node (lf 15503777959) (lf 7305541231908302716936) (lf 15503777959) (lf 15503777959)) (node (lf 3309935) (lf 6272640672762163413028) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 828755801064947750) (lf 1204357)) (node (lf 1333091880732491784) (lf 900814488306286632) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 99739700883462732043010058) (lf 1053952271081750600) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164705535475786) (lf 7969669054559328321544) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 3020038157) (lf 125353654517800) (lf 7969885260326791331908) (lf 3020038157)) (node (lf 3691405347) (lf 126450683035688) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726248130400632852) (lf 8486529217773582450784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 7010429357724455305228) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 116558232961156) (lf 117656804606038) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362575917) (lf 864791188308705334) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930377) (lf 1130491477466808342) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522845) (lf 7231817312605183361044) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293649) (lf 14362001466) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840344261) (lf 963882476215304250) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321377) (lf 1130525563669954602) (lf 15101321377) (lf 15101321377)) (node (lf 3195211) (lf 7305631313796454940698) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 1138728) (lf 8191237165519779430438) (lf 2483101701)) (node (lf 1053936882281627786) (lf 1008906378532012072) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980237) (lf 1035940071327088716) (lf 13758980237) (lf 13758980237)) (node (lf 61030076833871) (lf 828752500516749320) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187975) (lf 954863185889493046) (lf 1187975) (lf 1187975)) (node (lf 11946721428) (lf 819749696221659180) (lf 11946721428) (lf 11946721428)) (node (lf 52232775721031) (lf 138003608412254) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986864223) (lf 7010456379322219577356) (lf 7986864223) (lf 7986864223))) (node (node (lf 6107389979) (lf 1053967664244621323) (lf 6107389979) (lf 6107389979)) (node (lf 105565935550622) (lf 8265006136212335362102) (lf 105565935550622) (lf 105565935550622)) (node (lf 12765570287405265141786) (lf 1130496975293464602) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 7305658332095684329492) (lf 3309867) (lf 3309867))) (node (node (lf 3422904355) (lf 136352327729216) (lf 3422904355) (lf 3422904355)) (node (lf 47834058006599) (lf 128649974726714) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007363) (lf 1130511271360757822) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 6125057710773940551712) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 14228185172) (lf 108863999754288) (lf 13221798021)) (node (lf 90673421238059478307602444) (lf 954868679756480552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1827023) (lf 1008922871206723668) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 101164196954120) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 128649974464519) (lf 2214731789) (lf 2214731789)) (node (lf 135802505339063) (lf 8412580083304722071596) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 1130522262853320712) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 7969732107153134878732) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020239933460) (lf 15435874344) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 12953518240) (lf 8486457137089800208438) (lf 12953518240) (lf 12953518240)) (node (lf 1826911) (lf 1130511269347491872) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 8191246162823429537812) (lf 3522871) (lf 3522871))) (node (node (lf 10773096719422698307588) (lf 128656551526476) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489704943750) (lf 7896161332227578953792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 138002266177610) (lf 1892455) (lf 1892455)) (node (lf 3359079) (lf 891813892027105312) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740205152083120300038) (lf 16644104312) (lf 891820490707484740) (lf 9740205152083120300038)) (node (lf 7449468967) (lf 1008918473160097832) (lf 7449468967) (lf 7449468967)) (node (lf 1008919579920498832) (lf 8486511197877514797142) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8121147495) (lf 8191237149027105013768) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 112156226453515) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 8634031084182186917932) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882121) (lf 1130512367516958732) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 882806691430170636) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 12214288438) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 9150639002936354357302) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926440472734) (lf 101166210785318) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522881) (lf 101165136478230) (lf 3522881) (lf 3522881))) (node (node (lf 88859811120685952419553286) (lf 15301640282) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512009) (lf 8412634141893413404744) (lf 13490512009) (lf 13490512009)) (node (lf 1892581) (lf 5903624711100845686792) (lf 1892581) (lf 1892581)) (node (lf 3391859) (lf 765702099828031524) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 101166076002340) (lf 286725)) (node (lf 1035923583015338118) (lf 126458870415456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502109321) (lf 954873078205808712) (lf 119310502109321) (lf 119310502109321)) (node (lf 16711999689) (lf 7453151213295266594824) (lf 16711999689) (lf 16711999689))) (node (node (lf 109960827576454) (lf 94560953106443) (lf 108864000081990) (lf 109960827576454)) (node (lf 104465350082726) (lf 963886874261880872) (lf 104465350082726) (lf 104465350082726)) (node (lf 14430150867) (lf 9150639020528540401750) (lf 14430150867) (lf 14430150867)) (node (lf 974903) (lf 7969903241739952013320) (lf 974903) (lf 974903))) (node (node (lf 12013723795) (lf 1026932874555457612) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 1026915279752085548) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691792317210438565960) (lf 1130488178797658132) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162391) (lf 882782500161093644) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 117659958689846) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 105559156588602) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 1130514568285077542) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342661) (lf 972878684648833046) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 3408255) (lf 91266847473702) (lf 1597575)) (node (lf 58827831861283) (lf 1008900880973791272) (lf 58827831861283) (lf 58827831861283)) (node (lf 927853687049044106) (lf 9150611991234194735176) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 137454725906634) (lf 828747002958528520) (lf 137454725906634) (lf 137454725906634))) (node (node (lf 7527046280383705464964) (lf 94561892663303) (lf 8191264204709729747014) (lf 7527046280383705464964)) (node (lf 1466531) (lf 1053965465221333032) (lf 1466531) (lf 1466531)) (node (lf 117112149942421) (lf 9150639026026098540640) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130745) (lf 8191020978444014092300) (lf 16712130745) (lf 16712130745))) (node (node (lf 10256777044239291965446) (lf 1117010364392734806) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592315) (lf 100061598400566) (lf 4362592315) (lf 4362592315)) (node (lf 1117015867454570696) (lf 138001058545686) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162407) (lf 6272613642368306118676) (lf 3162407) (lf 3162407))) (node (node (lf 123156108132496) (lf 15704342586) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111747289221) (lf 1053954470104891450) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 138001997414448) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 6272640667264605274138) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 12214951990) (lf 972868786359828518) (lf 4630683653)) (node (lf 59926672416811) (lf 109955995090984) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793800333) (lf 8634085144969901506636) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 747672308155727880) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433739) (lf 1026920779927552054) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 918828887084318764) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1130488177992351752) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640521278) (lf 6125039685380314759180) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10403070090) (lf 11543085096) (lf 10403070090) (lf 10403070090)) (node (lf 35738356260913) (lf 7822320307239519846454) (lf 35738356260913) (lf 35738356260913)) (node (lf 761947) (lf 1130512368456482842) (lf 761947) (lf 761947)) (node (lf 3457325) (lf 882786895388868628) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 123158724870216) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821732469624815622) (lf 1117018059967332410) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1130525565012131902) (lf 1876069) (lf 1876069)) (node (lf 3375457) (lf 828753601639006240) (lf 3375457) (lf 3375457)))) (node (node (node (lf 319495) (lf 15033491552) (lf 999903577189630000) (lf 319495)) (node (lf 95119165653132) (lf 1053947873035026472) (lf 95119165653132) (lf 95119165653132)) (node (lf 1695949) (lf 8634085149367948017748) (lf 1695949) (lf 1695949)) (node (lf 2056403) (lf 891813890416492552) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 954868679756480523) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 8633977040986658373676) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 1130485979237498892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 765688905688498188) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 105564659515436) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 9150548930943806783542) (lf 5570617411) (lf 5570617411)) (node (lf 6510338079) (lf 1130494776941264932) (lf 6510338079) (lf 6510338079)) (node (lf 3522875) (lf 6272586621870053474326) (lf 3522875) (lf 3522875))) (node (node (lf 15369347237) (lf 125358553464916) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 1026926274868363328) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400242012121219110) (lf 5682227753418909384712) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391851) (lf 8191210140623480274976) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548875) (lf 3539321) (lf 855785095276511268) (lf 548875)) (node (lf 26940786663461) (lf 128658162139236) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646729) (lf 8634031099575349706824) (lf 1646729) (lf 1646729)) (node (lf 2040009) (lf 5682272789415183171592) (lf 2040009) (lf 2040009))) (node (node (lf 352267) (lf 9328607272) (lf 122058139615326) (lf 352267)) (node (lf 35737416572945) (lf 1117009263874179112) (lf 35737416572945) (lf 35737416572945)) (node (lf 14430134419) (lf 1117015860944044122) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 5682263784414951669772) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 1117004867103031372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455804051482) (lf 8412724198492798189612) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136903762043093) (lf 1130496974890811412) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293463) (lf 5682272796012252938260) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104918) (lf 126456051843126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 1053947873035026490) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348640) (lf 138000118186026) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260743) (lf 6051252716781923729434) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 1105931) (lf 909828290939273254) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 1116987273641295912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053955576127045770) (lf 8486457149184428113996) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742821) (lf 720650710391455752) (lf 7315742821) (lf 7315742821))) (node (node (lf 647185) (lf 1026915282369413164) (lf 8191327257303536304202) (lf 647185)) (node (lf 12416606373) (lf 1117019159478976552) (lf 12416606373) (lf 12416606373)) (node (lf 121510330671253) (lf 137999045009434) (lf 121510330671253) (lf 121510330671253)) (node (lf 958573) (lf 7231799293808627335180) (lf 958573) (lf 958573))) (node (node (lf 819742003734659206) (lf 125353654517850) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576148511) (lf 1053942375476838454) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909905947) (lf 1130514567211335702) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309863) (lf 7231844334202947633172) (lf 3309863) (lf 3309863))) (node (node (lf 123158188531856) (lf 116561118134336) (lf 123158188531856) (lf 123158188531856)) (node (lf 7822338331541218279556) (lf 1117009263874179130) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778806307) (lf 16845226032) (lf 6778806307) (lf 6778806307)) (node (lf 3359063) (lf 828755800259641370) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 12885426187) (lf 882806693443436586) (lf 11074084997)) (node (lf 59926672416805) (lf 123151745237032) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989323) (lf 9150611993433217990732) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7453232278088559411208) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 6040272907) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 1035922479140782124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653084887) (lf 1130496974085505032) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195139) (lf 7010483400919983849484) (lf 3195139) (lf 3195139))) (node (node (lf 4093911067) (lf 13422362664) (lf 4093911067) (lf 4093911067)) (node (lf 1441187619047702560) (lf 7822338321638029361206) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241820749) (lf 1130493677161185312) (lf 6241820749) (lf 6241820749)) (node (lf 3244337) (lf 7305793440084505690132) (lf 3244337) (lf 3244337))) (node (node (lf 12013887651) (lf 136352864600136) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 9150485886046581620800) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134604253569890156580) (lf 1130525565414785092) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3514795) (lf 8191102054232423186464) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 15301640203) (lf 972886377069330480) (lf 1368199)) (node (lf 3288719399) (lf 109957203165224) (lf 3288719399) (lf 3288719399)) (node (lf 1679561) (lf 9150639019429028773972) (lf 1679561) (lf 1679561)) (node (lf 1728691) (lf 101164197462024) (lf 1728691) (lf 1728691))) (node (node (lf 1187977) (lf 1116998270033264704) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925158) (lf 918828888023990316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1130494775330652172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 7969759128750899150860) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 117659287601196) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 1116992771199811638) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 1130507971080994852) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 7231844335302459260950) (lf 3309887) (lf 3309887))) (node (node (lf 1368103) (lf 14362034262) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 8486511185782886891584) (lf 13490512069) (lf 13490512069)) (node (lf 15504007335) (lf 6272523563778688778248) (lf 15504007335) (lf 15504007335)) (node (lf 3539307) (lf 7969885240535582031904) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 7453376408669798318116) (lf 77978150488493595035746308)) (node (lf 1333091880732508196) (lf 819749693805658152) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 58829979623499) (lf 8634040106774604464200) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084331) (lf 828744803935240200) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1400971) (lf 9328869416) (lf 7969885257028256448574) (lf 1400971)) (node (lf 11215908654132681310224) (lf 1117010363385823272) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133264076869) (lf 1053968763756265562) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 6272559594774731063308) (lf 16577650871) (lf 16577650871))) (node (node (lf 1243039678052057092) (lf 1053958868151468043) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362575931) (lf 9150611975841031946284) (lf 4362575931) (lf 4362575931)) (node (lf 123709622493385) (lf 1130525562193559572) (lf 123709622493385) (lf 123709622493385)) (node (lf 3375389) (lf 6272586620770541846548) (lf 3375389) (lf 3375389))) (node (node (lf 53330676293663) (lf 13422362682) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907840311491) (lf 109957203165242) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212065) (lf 1130512369530224682) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457353) (lf 828750302701420570) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1089541) (lf 327687) (lf 7231979452087373643814) (lf 1089541)) (node (lf 783720904639398026) (lf 918834384642424872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939107644646129676) (lf 8634040108973627719756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 6125057697579801018376) (lf 7315693613) (lf 7315693613))) (node (node (lf 647215) (lf 864791188308672523) (lf 647215) (lf 647215)) (node (lf 12349489316) (lf 7379517379178834346028) (lf 12349489316) (lf 12349489316)) (node (lf 990909030104334484) (lf 16845283376) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1711431637323710524) (lf 6272586616372495335436) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7896026205551422750854) (lf 1026943867054456839) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691372703) (lf 7822284278442500816950) (lf 106115691372703) (lf 106115691372703)) (node (lf 12765570287955625000986) (lf 1130493676758532122) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162411) (lf 8191093040436098662420) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 125357211287616) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 123151745499194) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 138003206307928) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 999900282681540634) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 13422911560) (lf 972870985383084074) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 136347495383080) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449862223) (lf 8265105231896812109908) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 828755799051681800) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 125351036928011) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957911) (lf 7527136367765052981292) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 1130511267736879112) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 8191075021639542636556) (lf 3260675) (lf 3260675))) (node (node (lf 2214764557) (lf 737320) (lf 2214764557) (lf 2214764557)) (node (lf 106115624272032) (lf 8486421108292781178934) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101305037) (lf 101165808132128) (lf 15101305037) (lf 15101305037)) (node (lf 3408183) (lf 882786898207604756) (lf 3408183) (lf 3408183))) (node (node (lf 24741763391493) (lf 123158993305676) (lf 24741763391493) (lf 24741763391493)) (node (lf 8486430125394151096454) (lf 8486421113790339317824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 125909316706469) (lf 138001997742150) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457381) (lf 999887084515098656) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740061023700435124228) (lf 15704342539) (lf 882809992917844030) (lf 9740061023700435124228)) (node (lf 4228243499) (lf 1117002666804314152) (lf 4228243499) (lf 4228243499)) (node (lf 1843401) (lf 1053959967663145046) (lf 1843401) (lf 1843401)) (node (lf 958549) (lf 8191210127429340741640) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 1035937874518523976) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 8633995055385167888428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 138001058463756) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 972854491231944716) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 126455380754476) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 8486529194683838267446) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926440472734) (lf 137999716040740) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440961) (lf 828753600967917590) (lf 3440961) (lf 3440961))) (node (node (lf 30239724199971) (lf 128657222615126) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646791) (lf 7822338331533634011208) (lf 1646791) (lf 1646791)) (node (lf 127008828350631) (lf 7969624018563054534664) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342703) (lf 828753601907441700) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 101166210220070) (lf 1335429)) (node (lf 1400875) (lf 918828887084204072) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 1117002666804461640) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164705535475754) (lf 8191029983444245594120) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 5167751181) (lf 126450682626059) (lf 8191246189211708604484) (lf 5167751181)) (node (lf 3691405331) (lf 128649974726696) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 8634103170363527299168) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716307161204) (lf 7231790286609372577804) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1237015) (lf 1026938372113596502) (lf 1237015) (lf 1237015)) (node (lf 532541) (lf 900819985864540214) (lf 532541) (lf 532541)) (node (lf 9150593986187843240136) (lf 1130493676490096662) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3178785) (lf 7305604288900155785236) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516225552) (lf 737338) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377215173) (lf 112156226453562) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305049) (lf 138000118693930) (lf 15101305049) (lf 15101305049)) (node (lf 3244363) (lf 7969714100451206758426) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 11543085067) (lf 7969885243834116915238) (lf 4630585349)) (node (lf 1053937981793255562) (lf 1026920777309929512) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 112713566560397) (lf 1053954470105006156) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076833839) (lf 7231862342004387381256) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302673) (lf 963870384875814966) (lf 1302673) (lf 1302673)) (node (lf 12349374612) (lf 8264961094718503436332) (lf 12349374612) (lf 12349374612)) (node (lf 52232775720983) (lf 16845283438) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986864191) (lf 7231817308207136849932) (lf 7986864191) (lf 7986864191))) (node (node (lf 50031738740763) (lf 1053967666459263076) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935485086) (lf 8412580088802280210486) (lf 105565935485086) (lf 105565935485086)) (node (lf 1810525) (lf 137999044444186) (lf 1810525) (lf 1810525)) (node (lf 3326251) (lf 7969741118750436147220) (lf 3326251) (lf 3326251))) (node (node (lf 6644129827) (lf 112163608428616) (lf 6644129827) (lf 6644129827)) (node (lf 56630151028807) (lf 136347495645242) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 1130512370872401982) (lf 15504007331) (lf 15504007331)) (node (lf 3539291) (lf 6272631663363885400096) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7231862348606289805445) (lf 14227767307) (lf 111063023042608) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 963875879145439272) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1026937269984641108) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 891787497708060680) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 128652189450298) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 8633941012189639344172) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 1130525561388253192) (lf 135804653068487) (lf 135804653068487)) (node (lf 3449251) (lf 6272640659568023879692) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020239933452) (lf 15704342568) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1597507) (lf 9150539923744552026166) (lf 1597507) (lf 1597507)) (node (lf 53332690034775) (lf 1130512368859136032) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 891794097462362132) (lf 3359035) (lf 3359035))) (node (node (lf 11611185315) (lf 136353133035596) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 9150539929242110165056) (lf 1646665) (lf 1646665)) (node (lf 61029808365607) (lf 138003205701720) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424615) (lf 909828290536620064) (lf 3424615) (lf 3424615)))) (node (node (node (lf 79174032212100) (lf 16643981323) (lf 972885284000301124) (lf 79174032212100)) (node (lf 7449600047) (lf 1026932871938015272) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 8634085150467459645526) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 882780301137838088) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 112159514902604) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 963864884297777196) (lf 16711688377) (lf 16711688377)) (node (lf 53332287332425) (lf 1130514566540247052) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 891813890684928012) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 105565330604086) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 900825483422728250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122609909481630) (lf 138001058676774) (lf 122609909481630) (lf 122609909481630)) (node (lf 3547567) (lf 999881586956959766) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952352403462) (lf 15435874394) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270277) (lf 8486421118188385828936) (lf 14564270277) (lf 14564270277)) (node (lf 16711999717) (lf 6124985639985762959368) (lf 16711999717) (lf 16711999717)) (node (lf 3424627) (lf 7010528450110397169700) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 855774093315014692) (lf 548869)) (node (lf 1035927981061849222) (lf 128657893703776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490495625) (lf 8265096218100487585864) (lf 13490495625) (lf 13490495625)) (node (lf 2040037) (lf 7969660047360073564168) (lf 2040037) (lf 2040037))) (node (node (lf 1138699) (lf 94567328481320) (lf 972888582535184458) (lf 1138699)) (node (lf 35737416622121) (lf 116554273030184) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916739) (lf 1026943867054456922) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 8191327221019652587528) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 1053954470104891399) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 1035922479141044268) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987498056) (lf 1130491477332590612) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211543) (lf 7453376395475658784780) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 12214550582) (lf 12819095703) (lf 12819095703)) (node (lf 55530236715013) (lf 1008911876090232890) (lf 55530236715013) (lf 55530236715013)) (node (lf 53332555800609) (lf 1130522264866586662) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162439) (lf 101165136986134) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 3441023) (lf 855785095410728998) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 1026915279751708712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634004080183119200394) (lf 954875277229064268) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 137454725906602) (lf 7231817306008113594376) (lf 137454725906602) (lf 137454725906602))) (node (node (lf 918828891648401546) (lf 94561892663307) (lf 909835983762571334) (lf 918828891648401546)) (node (lf 1466515) (lf 1117015860944044072) (lf 1466515) (lf 1466515)) (node (lf 121510599237829) (lf 9150639028225121796196) (lf 121510599237829) (lf 121510599237829)) (node (lf 16711884985) (lf 666609718046916620) (lf 16711884985) (lf 16711884985))) (node (node (lf 84023517546408279781031942) (lf 1117010364661170262) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592311) (lf 1008906378532044854) (lf 4362592311) (lf 4362592311)) (node (lf 1117015867454554312) (lf 1130507970141470742) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211559) (lf 720657307461222420) (lf 3211559) (lf 3211559))) (node (node (lf 123158188531870) (lf 16643981370) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907840311429) (lf 1117004865827602490) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 138002265882672) (lf 6913040483) (lf 6913040483)) (node (lf 3391829) (lf 828753601236353050) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 1105978) (lf 101166478655530) (lf 4630814725)) (node (lf 24741897609229) (lf 112155286781992) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 9150593979034708475980) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958563) (lf 828753600028393480) (lf 958563) (lf 958563))) (node (node (lf 1695883) (lf 1053942377691824182) (lf 1695883) (lf 1695883)) (node (lf 65425170161703) (lf 954857684640153644) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748167) (lf 1130491476527284232) (lf 119311441748167) (lf 119311441748167)) (node (lf 210014103650366) (lf 6272613637970259607564) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 86871821664394) (lf 12214255656) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356162593) (lf 7896107283534492270646) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321749) (lf 1130514567479771162) (lf 6510321749) (lf 6510321749)) (node (lf 3522861) (lf 891794094777827348) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 125357748158536) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 1117021358502264890) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930162274341) (lf 138001460871230) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408225) (lf 7010510433512864399392) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581639) (lf 15033171979) (lf 891820483057057840) (lf 581639)) (node (lf 11611177100) (lf 1116998268757737512) (lf 11611177100) (lf 11611177100)) (node (lf 1695945) (lf 9150593983432754987092) (lf 1695945) (lf 1695945)) (node (lf 2056371) (lf 909828288926007304) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 105559156588555) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322663) (lf 9150485875051465343020) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 1130488178260787212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 828755799320117260) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 109962706092076) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 1008906378532306998) (lf 6644359235) (lf 6644359235)) (node (lf 6376087639) (lf 1130496975964553252) (lf 6376087639) (lf 6376087639)) (node (lf 3162431) (lf 828747003898052630) (lf 3162431) (lf 3162431))) (node (node (lf 125905692565637) (lf 126458065109076) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229061188665412) (lf 1035933474257322048) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 13208400238163494748198) (lf 5903588682303826657288) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3441003) (lf 7969876233336327274528) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 8191210142822503530532) (lf 286739)) (node (lf 22542605918217) (lf 136354743648356) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270217) (lf 9150539933640156676168) (lf 14564270217) (lf 14564270217)) (node (lf 136354878750920) (lf 5903633718300100444168) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 614411) (lf 109960223064104) (lf 7305793463174249873470) (lf 614411)) (node (lf 91880723694654925561987088) (lf 117653784674344) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 963886882651390098) (lf 1035953265466703962) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130743) (lf 5903624713299868942348) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 116554273030155) (lf 1220629) (lf 1220629)) (node (lf 11584834534455803985946) (lf 9150593961442522431532) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709622509769) (lf 137998641790996) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326231) (lf 7231799298206673846292) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 128655075131446) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 1116998268757737530) (lf 117111478853827) (lf 117111478853827)) (node (lf 1585320401457315872) (lf 138001058709546) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293511) (lf 6125039693076896153626) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 100064886702087) (lf 972878685722574886) (lf 1597587)) (node (lf 96218878664867) (lf 100059450884136) (lf 96218878664867) (lf 96218878664867)) (node (lf 1679437) (lf 8634031101774372962380) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 828750301493461000) (lf 7315742797) (lf 7315742797))) (node (node (lf 253963) (lf 1053936880133685292) (lf 972888577569128522) (lf 253963)) (node (lf 12416606357) (lf 1117021358502264872) (lf 12416606357) (lf 12416606357)) (node (lf 990910679573217476) (lf 137999447662624) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 893021) (lf 7969669056758351577100) (lf 893021) (lf 893021))) (node (node (lf 963857191810515078) (lf 128649974726667) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228341815) (lf 1116992771199549494) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 1130525562327777302) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 7305631310497920057364) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 117660629778496) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 117653784674362) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181492323) (lf 138001461477438) (lf 7181492323) (lf 7181492323)) (node (lf 3178841) (lf 7010528444612839030810) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221568645) (lf 13422362631) (lf 909828291207708714) (lf 13221568645)) (node (lf 33538393350157) (lf 125351036928040) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731147) (lf 8634112166567665778764) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7969741112153366380552) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 9328869434) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 1053936877918699564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881943) (lf 137997836484616) (lf 122610110881943) (lf 122610110881943)) (node (lf 3219847) (lf 7231844329804901122060) (lf 3219847) (lf 3219847))) (node (node (lf 6241394715) (lf 13690830888) (lf 6241394715) (lf 6241394715)) (node (lf 1441187619047604256) (lf 918834385582129206) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 761941) (lf 1130494776672829472) (lf 761941) (lf 761941)) (node (lf 3260721) (lf 7453367392674450538516) (lf 3260721) (lf 3260721))) (node (node (lf 15235113123) (lf 116561923440716) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 918839883140268096) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134604257418382180388) (lf 138001863524420) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375461) (lf 101165807566880) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1630343) (lf 15435874311) (lf 999907975236206640) (lf 1630343)) (node (lf 4228259887) (lf 1008916274136809512) (lf 4228259887) (lf 4228259887)) (node (lf 1843405) (lf 1008923970718351446) (lf 1843405) (lf 1843405)) (node (lf 1126035161941164210) (lf 7231979435594699227144) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1319057) (lf 963880280480464968) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651925142) (lf 8265060173910305767468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1130496974353940492) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 855760899175481356) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 11543461932) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 8412724203990356328502) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 1130512369127571492) (lf 123710025162959) (lf 123710025162959)) (node (lf 3350935) (lf 7969714098252183502870) (lf 3350935) (lf 3350935))) (node (node (lf 30239321546787) (lf 123159664394326) (lf 30239321546787) (lf 30239321546787)) (node (lf 119310502125765) (lf 9150593972437638709312) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 630578717843881992) (lf 16577781959) (lf 16577781959)) (node (lf 3162479) (lf 8191327234213792120864) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 8191327236412815376420) (lf 1106053)) (node (lf 1333088032240467976) (lf 94561892663336) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 58829979639883) (lf 9150548940839411433544) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801099) (lf 7305586267904576503816) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1663115) (lf 123154362794024) (lf 8191327250706466537534) (lf 1663115)) (node (lf 1466419) (lf 123151745499176) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1117019159478976602) (lf 48933972254741) (lf 48933972254741)) (node (lf 1117028512710705334) (lf 666609713886167052) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14295408787) (lf 1053958870366240852) (lf 14295408787) (lf 14295408787)) (node (lf 4094124077) (lf 9150620983040286703660) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930389) (lf 137998642298900) (lf 136904298930389) (lf 136904298930389)) (node (lf 3391773) (lf 828747003763834900) (lf 3391773) (lf 3391773))) (node (node (lf 4362346513) (lf 13690830906) (lf 4362346513) (lf 4362346513)) (node (lf 125908377182403) (lf 1117002666804314170) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321433) (lf 1130514568553513002) (lf 15101321433) (lf 15101321433)) (node (lf 3490121) (lf 7010483408616565243930) (lf 3490121) (lf 3490121)))) (node (node (node (lf 872488965) (lf 1105960) (lf 8191210143922015158310) (lf 872488965)) (node (lf 8633859947400709554314) (lf 954863182198259752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980293) (lf 9150548943038434689100) (lf 13758980293) (lf 13758980293)) (node (lf 7315497005) (lf 6272631650169745866760) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044590002182) (lf 900819990092513334) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349489300) (lf 7527091331768779194412) (lf 12349489300) (lf 12349489300)) (node (lf 990910679573102740) (lf 138001460928574) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056413) (lf 693631311650439180) (lf 2056413) (lf 2056413))) (node (node (lf 1269787) (lf 1026943869671735392) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 7896071254737473241142) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12765570287955624935450) (lf 1130494776270176282) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195179) (lf 828753600833699860) (lf 3195179) (lf 3195179))) (node (node (lf 3422871587) (lf 126456722931776) (lf 3422871587) (lf 3422871587)) (node (lf 47833655337027) (lf 125351037190202) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789603) (lf 138003608961118) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 7969849208440028119066) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 13691314252) (lf 104465953177648) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 900825483422728232) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695947) (lf 8634040113371674230868) (lf 1695947) (lf 1695947)) (node (lf 679987) (lf 7231889363602151653384) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 125353654517818) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 864785692495446060) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 1130512367248523272) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293443) (lf 6272631652368769122316) (lf 3293443) (lf 3293443))) (node (node (lf 6241394701) (lf 15033172008) (lf 6241394701) (lf 6241394701)) (node (lf 12953567416) (lf 8633995060882726027318) (lf 12953567416) (lf 12953567416)) (node (lf 14832804045) (lf 138001058627616) (lf 14832804045) (lf 14832804045)) (node (lf 3424567) (lf 7453376399873705295892) (lf 3424567) (lf 3424567))) (node (node (lf 55528357437477) (lf 125358016593996) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 8633995066380284166208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1130522267282505802) (lf 15369543845) (lf 15369543845)) (node (lf 3506533) (lf 855785095008075808) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205138888510980100) (lf 15704612970) (lf 891817192172601406) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 954875276826345512) (lf 7449468971) (lf 7449468971)) (node (lf 1646737) (lf 1117010363385856086) (lf 1646737) (lf 1646737)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 1053952273296474184) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 9150503889449974857772) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 1130507969470382092) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 76973196312588) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 128654404042796) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 9150611981338590085174) (lf 14161600707) (lf 14161600707)) (node (lf 123160269340830) (lf 1130496976098770982) (lf 123160269340830) (lf 123160269340830)) (node (lf 3473729) (lf 8191102048734865047574) (lf 3473729) (lf 3473729))) (node (node (lf 88858040197222780681601030) (lf 136353804124246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 918844281186779208) (lf 13490512009) (lf 13490512009)) (node (lf 135805189808295) (lf 5534689829625983565832) (lf 135805189808295) (lf 135805189808295)) (node (lf 3482023) (lf 7305658340891777351716) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 882796790993518630) (lf 1597573)) (node (lf 32438613270563) (lf 954857684640038952) (lf 32438613270563) (lf 32438613270563)) (node (lf 99740291233317385855918090) (lf 8634085142770878251080) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355929156955920744490) (lf 675614718278418440) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 81000834017446539126980612) (lf 128652189450280) (lf 8191327254005001420868) (lf 81000834017446539126980612)) (node (lf 3959840803) (lf 136347495645224) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400518164) (lf 9150612004428334268512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 7305577262904345001996) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256632915856606773254) (lf 1035945571099918422) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499757) (lf 918834384642457654) (lf 499757) (lf 499757)) (node (lf 1008925627905638600) (lf 1130494776001740822) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3244321) (lf 7969687075554907602964) (lf 3244321) (lf 3244321))) (node (node (lf 123708011454623) (lf 15033172026) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 1008918473160097850) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101304993) (lf 16845832240) (lf 15101304993) (lf 15101304993)) (node (lf 3293515) (lf 6272631660065350516762) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 11543863340) (lf 8191246172719034187814) (lf 1409392645)) (node (lf 1417261) (lf 1053942375476805672) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 1117004865827717196) (lf 14832738501) (lf 14832738501)) (node (lf 7449960527) (lf 7305649318299359805448) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433745) (lf 100064886997046) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 8412535047308448284716) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1130480481410842632) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449862207) (lf 7305604284502109274124) (lf 7449862207) (lf 7449862207))) (node (node (lf 85232590957989897410068490) (lf 1053968765970890854) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144030826654) (lf 8486367065097252634678) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321755) (lf 138001058578458) (lf 6510321755) (lf 6510321755)) (node (lf 3375405) (lf 8191102047635353419796) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 116561655005256) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1026943867054456890) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442819) (lf 1130514569895690302) (lf 15772442819) (lf 15772442819)) (node (lf 3277151) (lf 738678303040503840) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1105927) (lf 14362402902) (lf 118759604551728) (lf 1105927)) (node (lf 95119165653132) (lf 105559156588584) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972619) (lf 1053958868151517268) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 972852292208689160) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 136348770959418) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 9150449846254446313516) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 137997836992520) (lf 122609976533143) (lf 122609976533143)) (node (lf 3514795) (lf 747674507178983436) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998019837231116) (lf 16643981352) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 4765294659) (lf 8412679167994082541622) (lf 4765294659) (lf 4765294659)) (node (lf 6510338139) (lf 1130514567882424352) (lf 6510338139) (lf 6510338139)) (node (lf 3391803) (lf 8191264177221939052564) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565667) (lf 117661971955796) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 8412679173491640680512) (lf 48933166964805) (lf 48933166964805)) (node (lf 65428391780391) (lf 138003608354910) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457383) (lf 972878685319921696) (lf 3457383) (lf 3457383)))) (node (node (node (lf 900799099506311300) (lf 16644137080) (lf 107764488454212) (lf 900799099506311300)) (node (lf 11745452199) (lf 1035940071326973992) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7453376393276635529224) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1008918473160097799) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 8265105209906579554348) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 1130525561656688652) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 7969849200743446724620) (lf 3293455) (lf 3293455))) (node (node (lf 14966595743) (lf 109963377180726) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 918839882200645690) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1130507971215212582) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 855785094336987158) (lf 3178821) (lf 3178821))) (node (node (lf 127005338427555) (lf 15704342618) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646789) (lf 8633995070778330677320) (lf 1646789) (lf 1646789)) (node (lf 15504023753) (lf 666607514862911496) (lf 15504023753) (lf 15504023753)) (node (lf 3252619) (lf 7453250307880231714852) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p37286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x362c10891c2a2d701b414181bf22d6080a8e4c16d023d471e14182f0a32f47040298069238d0cee8e082231b5a084412e8d9d036a09ac15f91970675471e8dd807ca2470a3c89181f6a38b203c39251c3a1e6337a8e0d1bd044546fe4088710a37b1aac1318267012a0a048db51bb84461aac05c80bf01d2098c8dcc267236f070411e51b5901e1e1a8d9c8110df1088e1118db8a357464438e518ba316052c0488d00a35305f41a9833ca34b060c8b7519b81f604b28cbc06503ee1c9436586e501c2466c8cb800300e9465e0328211023e07dc8c7c70b0fe21caa8c6c11f00ea4426382880f0dc9088e11180cb2319088e88482f7044628846ce833d017a030c6d68241048635d43818d00a31b442416b8d8b044628846ce86ab017e36b412082431aea3404029807d19be08444a4822112b944261118a211b3a460c6d68241048635d468080910e07014c050422590221c0a111c225231a36e417b8cbd0682088c05f9108a31b089419e8223017e032c884c2831b1636b4108820d19be35d4026807c94431aac443c0952351220e21d84288d8f025c88445e38db21cb2112c0bd0186060c0be918c84471aac332865b1446465c111818b0306377c6a585670a5e28846ed912709d9088e3558a2b142e221c8d58d9d044608942f189730c5a16a44408883110a288c8d28321231e0ce419e82bf017e0a0c6c58dad03ee1ca436986fb0d8e02dc06e80e11a02337c8d8c04900f91b1e8c384170d8e186c3f2c825102e1f928c7cdb906861aac5158a17110e46ac6ce82231102221451191a506a6358c6d680e3232a11248c38417231e377c6ed857908e210a28cbca17110e288c0c391970276352a8d7c2d9025946b639680b70db21bfa8d5c6ab23530a0411c51a7a1ce377a8d2d19b1ac6467c6a5816d1a6236e48d1c2d923430d4c19c519f82c646760498142880b1014041519b82c605940b38d4b1a62466604991968dc706d40fb433b867634c22f1c5e3197a1b8a8cbc103028d46561479193816e1d248c8c80f0ded463e8c581431a9546366a58d63231705240a58d171a02462602880a0a30f1aac228844d22f337548938dda997b032406583408dc745e42f19183197a0c848c382831b1636b437190c714591b8e10886e319bd461e2f191830dc6337c4a28dad0422084c6c59185a2fa35d2371c6e300f9460e05e9181817e0d028bfc06d050645f60df8202a2f3178c19c82fd1b71020e03480828bc745e42f186a71b7145ee0368283037e08128bcc9790bc613bc19086dca2eb02fc8acc35b06791b8e331804d009e176236ec6790d86431434d45e38dc61aac36e85e316311b7632d91588bc71b8c3048ddd15ce17ec58b86810b5e45d441386dd0fba178c1f183df19be373c8bbc04f080145d619086c2a2e31adc3329170a2e703ac03e5171873a12ba8b7c093028d1b8e19086e2a18f19e4863516d8cca196c1ea83d708c2139a371c6790dc545ae16b8db886770b646dc43398676033c19c46e38d8620843718801197a1a728b4c0d10679459e1cc875b8aae12ba370c6e10eb5459628686a8a2c707240e5866e8dbf1b7c40547718ee20d320adc13b02b5458640086e31042457e33c86c4a287450c3ae515d85460ada8a3c6b50b1a451c40a515b8d1e456617c86a885f71a3c17d86a8a2af1de41a65155838600ca8a9c77122a31b8c410914ca29f070402981eaa29b1a14362514b8ee21d4e4118752a29316243d39147902e1f1a3d4c8070f51451615b805703d51d8e3dd87cd0ec51ece41187b2a287208c40047fd8a6a19643db88070ff91eb641187aca28300b401785c2a27f0a0411a513d8d3644ee2c49139900a201c3e451378d0a0c9c16651358cea13cc23f8498a267006c01783aca2633c0c1259068a25f02540e08281046d44b626f84d7021944a62a99128881f01a42078082a2571554894c1a7034a05f41ab44eb86ea13aa893c09708ba0dd421651258522448e392880f0e91448605e80c10af11d9e4078766a23f030406881a4a23b01bc1ea869107a5446e3c691198fe21c2a88bc3d5222b17ac2f7866ea227031c0668032a22319cc2e7910f8d6a1f4c40388188387070c0e2866ea21b01bc22e83d2a217025c3558cdd2213117c21651078d4e149a882c06901de102c03f510381d605ec0d151018202123a87fc65d0cd2139a87ec45b21f705fc2ba50f982f6069287bc0eb21e543d687390ec835b03ec08d41a9817603240d441a7835a02f40d350f380d2103404044eb812e117421244e589d6197c27250f18b3e1ae2877c5930d7143b666c852f19b916560bf81a50b2a1ae2875c4e709ca1a4487450e1812e0dbc87050e988b215de03783ed06da0f522b9c57701a215ca873c17f0b36439622d8578a1c701a422c83f707a9100603480ed080201fa870c43708ae109286fc6b50696205440b8772a1bb07a40f08032a1b714cc35a87b321b3208c40950d7838e08d286ac6710d3a172c869c8030fa3205c3e850d18d6a1d143fb881aa19f1994866c5550d71432e2a184150a71432629f8534a18f1a7436190c59002430e41188208283042c0a050c18ce2140c35050bf8ce219fc34f50bd890e122401950bb85320c8c18a830aa173071c13f820aa16f14fc2ae84830a6542ce27b90b2a16b07cc10a469b8ce21a6a859c3bf07cd) (ReplayFast.packedGroup 6 0x3ec0a48d0aa3f7088c8fd923f1a3e48ec0b381752486353a8fdc6ab010e022c0468d371aee060c8fd523f81ae03846658069247d48ee1118d1f2476018c09c924704e202dc37b86fb0d961b4c38e8709249a353c0be91a906a602fc0698339057e490425c857d0356362425e85a11b0d493691d8063023e048415f84b906720d0c0ce857f0ae615846c4524b81ca01f2924c2bf06720d0c14a52478d56113c22992459b0a449c6c15243a1ce3622920c063016e47e4093523f81c2037466591b119d948ee07880f7247548f6411875ca477469469b523981a20d0291bc6ab012e449c214843b19f548d607180e1198d48ce0c1919ca463059c0b68d32a45f0904675522d807201d2915c6670cb605f48d482f1068148a66c285e11ba1475e8eb809e8de720443795193a3260a42913c6ab1a6e351c2f091271a89436632c86b521b21fe2912c6c510431ad486c8820a43f33ec8ed8cfea1eb43d46635217811e487c032818723b6366c0b89217016e465437d83430da60ce439482bf03f5487e03580d701c20374666921f19dd485e0c391db1b3614bc0b8808f00ca08fc91180b701ae038406e8ccd242e33ba911c23f011e019437c86fb0d9e1b4c3cd872903f607e415f801323060d0420d80c5085e02740538ceea443204439b521f80920fdc03f51f7a3ee1ca290ec0652409476e23091daa24b361466c920501c2449290dc6f7101e1bc290cc0dd04960a4290bc09100920282441c4571105485622784531ba11b6e3c880b70db61c028f4c7250e5a1b2c36c86e50f1e47a2909c6d324231bec05b520f816e1bdc37d86cb0da61b943c591e9a3d201e2906c7ff0f15482e12e8238a41301940338d82a40f06bc11e4db79ac2468c6db5205836a07e2901cda5240317841b183c8910702443558882a3ff199c32d82f106b60ce28fec36309860f228fdd16f050200b411e51db89be15f28acc6ab089e114c6cfcda7224e369267ad1271ba5088e11191bd144204e48ac8cf51b1d349607880f7234a34ea67ac13904464564141808d1b3e33d41ad8339067a0afc17281630316060c8ed4cf59b3e04e41119159237a0a0c0be833d06820b946928cf4a3cb01d4001811e9b6701348794d259a4a01b48f2816d00c60374121834304ee02346d980ef01aa11248f84db38d56025c45786191b6547968ce8d3ea3af1bcc408874a9b3f04e411191591b3d4756025807ca3a7025c8e0c45701a945668de8a21050601b435582d723520ce48c1834104060d0c06180d102c6062c0c1801d006206bc0df842d22b247046a98d3d23a3052c67951c180c647448e091d30482090c67551c180c635c48ea91c0a3a333bc69d91c3829635428acc187018628848e88d2084470a0c03691c3037e475c8e18283027245648f281630316061c0c1817d06b60ce415f8222a3df47bc05b51f38ffe1c22111c0910446367c8f9805300da01f28edc2711a4a355c69f806301ee038c08f91db23f31c248fbc7ff0df547ce8f38d2519a2018c13880e11a7e476c07b91ef8dfa446408f51e5850645648e181bf00a60244111806d02720cf41a080d506860d6c172919d23ca08fc8f3820523de34fc6cf8271089201b42f9807d1a4a018c8f991f581c247c28f9c6ab0cca196c66b8ccd08ae116c87a8cd909da337430c84c318e947c605b86ff05261d4636c8750a3df34940b68d3ea3db47ac6a481751a3147ae0b681711a5d47a600383c2a3cf022c0468d3aa3cb199c8f082b6a3c734ec0b68d20a3c302448c451cf901e1c128e1d1c3050601b433391cf0405342604881490142014468451df80ea464605b91910dc947762618126a3b734946db806308aa02da8ecc28300da475e16b8202a3ab084c12091d300fa33628e9c277011a1aac2278619161208a439b86cf0df202dc0718d330a5e35828e8c02d234a00c435580d10316061c2168d231a3a34646968d2f048218642978b08a387199c8e191cf85ae0ad28acc0bd01ce45628e6c2210c7229428e5c6ab145618e451451c3803a0a0c048822304c2460c05051c184ee02346d38d711abe376412080e308aa4652111c6ab238504e635582232382024409c8735050609848e1c1c7047946ee1f683aea32f176c1e44db985ae0ce239ac1391aea47048dd8d8b0e6a083c6dc4735827235d46c581b100ca088c11f8735015602c40b18dad04c20a041a0833d22d70afc1a191228e6b1cd46d64db999be01248794735827235d46c581b123820244111823f0d560984140823d005a46946a5808b0e6a0cec0718d63235236e239ac2810d564704048823d004646ec224918701aa062c6ef433b84da019405b91950df60d0c36983390e520afc0fb4139a38246ec111823f04ba014c6ce8dad011a09ac09c80c902c6062c0c3817d1bbe34c46b1918700c6038c05b86fb0da61ca48b58d8b067646543718343057e0ce219dc21100fa337a09cd1c1044636b412e8d9d04d6023411f919d1a96470c09c828306820cf416b82e506860d6c698919700c605b466f80e1234d04e68dd8db90272358c1a981a2827347041118dad232e337c070825d1b3a362c0da8065238646746a5805323760244051826b011a08fc19d833906860a3c3a486cb088210ec36487351b9e376c113803d06c204e400a51a7a32a461c8d351c3a38236b402991bb22d6)) (q (ReplayFast.packedGroup 6 0x13bc2d14cad997a49c469e9173195a33141088d3f1a6e0b5c6a08359251532b66568d0500d2012c8d85173995a34149408cc500d2012c8b952819a7a32b4682927104264a02945c6ab251d4a069408d3e995b34fc9488d35021e32b46628069009a492c87b8ce6995b4a2c6568cbd24e21aac17c89a51372284c19283151a820b5c69b821106964624949d27b0ee94a46087866703a60aea947c9a5064a26e2945c10f251632f2946c1c704fe08f2945c66705ee0ada944c7c10dad4a1e35f8d30a50b1a74941c6b51006205c40a47338fee1cca93fc01b028932f6918927f19794a061598d34a4ff1aac197898ea4fb02f406491d48dbf1b7c3d55273a272162a918c6ab134932f635589a50d5632f44c751898cf21a7265ed27d197a1aac4dc4cbda4e632f46a0809306b2050e0bc8142997b46243428353197a48cc9185275a3f635e2918c2b3053249c469e831919ce0c34029924b0ec2331440382110eae0b328c4d27d0cce0ad415d810f24fe4a041a99189197a49d491886cf1a794a0633382bb2396350293fc2ff0d560bf44dc47b5902e1ed2939c66724e636ba93ec31524fa0a6418687650efa20ac1a183391b5e49dc08e82ff229a1dc62ad865b0d5619944ff855f0ace281c3b889f4a4fb1aac4c747718a22139a39cc06306960d34144828702ce08a408f91f30e711d76442875d10461dc293dc807100949e637f80b6a4ef35048cc8d26a4eb49d40c3919905b204b407d8d04a4eb34648c48d028f4f205c3d35273856e462469f52718d562572933c23d1b212d061a186ab1682499a936c6ab24d949be3558acf064a2b72936cb41171949ae6a592698d7e35225a0c32f0d560c945a05267864e2cb2932c6830ac21b12931cdbf089e371a92fc0930d56497a930c1830681497e11d8239005a033c8b7525b82f24672922c88106b546660c09198a397024c6b550f5812600e46888d6b81fa0512442c299065e0c32440c0e723c11b4e51086670cc6196c35586d30272088c1388d6b142e288c51588851102472c31f85f9224e491487a925524af462415b50f5827a464c07080e321e9495669d86191a8d491633391751b660ad26b5c2230da635f410682111ad633446d99175817a03ac8ba50eda1da3312921c13d0ad635228eec26b04da35da692c0631b363654692817523b91b4e36991faa35f11442269244a347061c16c8340a31303f48d24d07817a030c8c44ce79a0e468c671814919cd468e0aa814b1a09467e0358187235d442e1598cc08da71b3c369919f00d2058c885801b248646bc92e510b80d243dc92e82d9230601f2369c6cf015e058c136806514421aac3698b0914562b3c108924d027a15ac6668cc5036a45bc114802d003600bc07880fd0e7207ac8858cc10ffe175c66c86d119aa0d8402280148da71b3c0b181391442468c92b925b24ba024c92a80d30da60d0292ed2311a32059468d525b8272288436791a324ae18640b181ed0cc6196c16c91990682034c92e817102ca3584663857d09be084492d525d83da198c32d86ab198a351c108912724b717e48e5525782c635440b281671a76466469051a38d9e04e451091a32352031406992552466478a92ac26d03da0194331865b0d56186492a82112396176c892c5f9224e449292ac1630d56330c66c816d085a3314017916ea45f047c07b80f31a09359e1148aab816e46cc39b46d99ace48bc67746d385ee0cf2367c6cb0675103e026840e8d9701a4076840d01090cee555813923f61b2c19d844f08a648ea19dc13923f62aac36580e300ca09c419d8ccd011a02dc68986f90dfe1b3c36c87370f361fcc92a86d3048632fc04892568da7019409c8271011a02dc37d86d30e521be43678737036a08a430c923b0bc207f415f91f106860ce292bd24d011a09c4029888319b2186432285db0bc2335c03780e908b20fd405283d5085e0d7420e5255836a0234138823f237a08a430c888319b10cee3558095050208e411e823f237a097401681af249a469419d808b19891b2e10886ab10721b2c31f895ca4931aac6cb91271b291b2e10880e300ca09c435580b70dee1bec36586d30dca1ca403a895d000a18e40fc4d1380ca09c405b86fb0da61ca437b86cb0e924922555d1fb00ca04e413882230d56198c32d8d1324aa48d4663821124ae357c89385f91aba114c2f0889d155649646a891cd2325495e0328271011e113c05b86f70df61b2c36987490e52495c6a89259812a0a043558239047a08fc0d7833aa4af01941389249a4921b8a92ac17d23520d4c05f81a2a4a706d42f081fca4a3019437181fb0bc23652927c7ff0e51493610682111991359e12582431acd344e689817d24870d4c07581a29a2701a468991b181da01f2689c01b0092012c8d28d0799d2341c0a88d329a1b01ac0c382d92346460c1a080c501a60a0468680e301ba48d48d88ce89a1b46648f3806b1a2634ec6a8812d01f60524686523f8ffe1ba2689cd13233201ac355812d003600bc03e842d198a351c108861912b9344e03586ab025a006c01780fb00fa10b491f86cb0dca490c6608d1304221864529813b1539490e9168149198d48fe03282710dee1c9405b844f08a648ec1088641240948ee3558cd9224e335a916c065042248b28fdc22323f601ac0c382d9234604b48cc8d371a9e) (q (ReplayFast.packedGroup 6 0x62c45a80bd0186018468280f702963454090874d0ac21ffc67f8d730dd2014c0518075007a11046e64d059a6a35242b0812101e60acc68252bd81be22d40b180cf01860184355820f24ee1b94374880f0ffe1c1438f874d033a345469e826d051e08fc12082391a7534560c5816301ee05240a581210ac236ac67f8d1504da0a3c11f8d06a4ef0184107803b00e9342e68592bd2501342e95e88b523ba037c0b180611a6e35fc8b992770e1233b40a487ff1a161da468392c71aee09d4964c30706614af645a91dd01be4af469b8d7f24ee33b40a48d0b1a0e4b1c6858d7d05660982963c23f00c209746bc8d6504de084c01d828f00ea4afe91f874ca4ef22d40a58d36a3bb0d0c8ee82bf067249dc95ec2c524ce4afc45a8d4101ee022c06f80d10186018435592c500ee1b9440786c9002a0d7421692bd1b7d4b1605e80c3006a00dc01e8cf7257636ea95ec8b51a82022c06f806100ee1b9440786c9002a0d8495e8dbaa4cf033c06186ab035e06d493352bf831e047445a818d257e36ec1f083e51b7a3704961c4cb2583165c2b952bf916a350495ec0bd018605240a58d1119ee014495dc441014549de1a191dd057e0ce41938d7ea3bb037c45a816300c24a0469b808b22e61c14385880f0fe21b9437e9277016e47746b2803b00ea084c6bc51dd81be02f40618061257601d401a803719da02846bc825d23b94aee1438d78a4ef46bc6c4818b24ee35fa943c0df042209b48c6528181be058c0309281011645cc382870b101e1fc437286fd250e08441078163019e46dc13992b7816e4ad68ac8daca50f037c0b180cf00c2463403a826d04e600ec8db528181be22d40b19281231a09b469e5281916a084469e4d6b8422369a45ac0cf01861aac0c288b51ad6362495b8d77250e08f293bc3471af135ae8ec928124ee47dc6b55277811a02240478cef24bf220c6cb4d6ba3b205e40c1816300c24ad46c88d5101be497c6b580b6a4bf47649594d6b9ad6497c93b52b5a576497c6b5818302c6030c030814501e2047c38587f10dfa4ad295dc179253301c494c52b5816e4a8e13a92b4a503476492f8d6b02f206140c1816300c237146b08d9b01be023413a9281016e49de37d87ff0e1249da940c1850d564a046ec91271ba6114c6ef5281889e377a92fd25f030a0afc45a8d8923b2366c09b814301a2033c06480c30d56080c018842d1bbe18646ec525f916a05e40c1816301a2033c06180610d564a8c9408d7f1a9e46bc95b8d7724be08f411f8031038210b46b28d85011e35e41a3826f0426465295bc8b5235e060c6bf9281026e050c0b18061011a09d405b86fb0ffe1e2c95b92b99b0a18646c552b7916a46bc6b580d1018601843559127085a360c1ae836f09860f041f08d80a35f1aac8d752b584ee371a959c27d1b394aae1a38294a32f034406780c901861aac6df9127085a36f4018835d0986465c10552a3857e033c06480c304064a1e0168144a2fb033c064917ca30b0afc06780c92309481e1f083c29ad746640c28d2f03064a1c69348c9819e030c35586e303ee481c69048b5a332060c6b58d2704f205e468d80df1192199c32d81ed05ea01841ac8d2304220d1c45a92a29ad705e40388d6b2533037c91a8d529ad7232409b8143030a058c06780611ad6084410791b725321fc49554d6b9192058c6b5827923194ac606780c30d561b8c0fb92071aa1463603091e50f821cb40fb800f000a46328f2c0610dda1c348f251f788aa461a87ad1f703f535ae464818302f2058c061806121ea356406f80750dca203c3828d6aa55f0c9459252ad9abe449c6ae52ab8e1649da954c6bf1ae94a9e35f8d9ca4ef058c06180611ad749dc08f48c9830623241628d6b254b08446d051ab816e46ac0ce48c982f2060c8cc80611a36349c06f827906b24a6c108834725460cbc46452a3a33205e468d81831a4e0d1c0c28d2f253e058c950c0b70dee203c3a48294a53f1aac22684511a5a449c6954d6b82f2060c03082c521ea356406f80750dca203c37b87051ad64a761368da09ad7060c0bc8d5901be06146e2816300c21aac6b58d1101e604842618dbd224e36fc047844d016d35ae0618d6aa53736841628d22a53309cc0da808d0dfa1cac05b81fd0c76461c6ef529796822e328d9c015016e46cc366529581f60ada39dc6ff044e1f0439d51b78d5635a46c68095236d4a466a583071b394a3e2168da68f071ffc3c1528d81f6467a3c8c76f0f21486e90d80b6a5171be405b528181be496c6a7522fa4e2018403b86e5101e1c149178d1b1a060554672522fa45e047c049927781e20512938c163233a497292bcd8d060e36828ecc0950d3d0d469498350a31306fc8ec46f5a47e1bd28b9c0f7023d34fe29f84830aba14d243ac805042a1ccc40448058ce24622150c31b05120d420a1ccad0126050c1504771862a0c941a5469f8d564a32150ccbd05420bdc34f475f904a1ce640b875e8d3f32b48cc8cbd0cce196c92b82ee854332b48cc8cbd0cce196c15082ef05e2060c141833c854332f415f92710d564a2c4d2887513720c5434f834b04220be450986712312200c8fd881724ee1d7c186830f053e0a8439c469f8d5627fc4d28cad23321adc3b987750ef6205c403877d0ebe2014415830d0c961944362855b0ee2157c5098a070d3e) (ReplayFast.packedGroup 6 0x32ac227845319eb33d46ec4cab8e9e366c0da88b51a92022c0b180d10186018435580b70df21bec40887ff0e6e1e2c11686191bb2449c2168dd306ba0dbc2f08769a40e37323a7c8b51a92022c0b180d1019e032406180610d5608f401881af038210b46b98dd9041e00ec227870b016e176c2f086f71ba6203c164463b8dfe07c40c3863b0ed21d3c0678cab0422083c8db4cab88aa058c030808b016e1bdc4078749030e1afc06780c30d5636446d082390f0f08fc148476983e2061c45a86bf1a8118ee0f8818702f6115445a8163011a18ec69b8d411a6634f41088347235d0b2637282c88c77115437f816300c2022c05b86fb0ffe1e2c37c88110f361cdc0f8817b030e034406186ab0c76449c216835d06de220c3b488c90f0e052c67d48c9829633b23c3c0610bc20f0c1f0814b19f11da60308d4f1aba356c381c5e1240d18ee04584550d5618ec35f8d7f24ce32dc6df852f0c322eec114841f08420c0c18486bb0e0518ee355863b1ab11c3630c8bba8dff07c40bd92988c77357c18386190a5e2eea0f8c2c303e222d40b180cf018601843558d191a3e34bc04586ff253e18ec690823d0062070468e820f1a6209ec386870b01c2348a386c0d10192196c33285db0bc234ac1ed83d507f2139a385d1ad03f118ee0f88d3103e2347c13982c31a5e4a7c37f88b51a32022c6558163019e0184355863b1a5a14bc30c8bbb0d761afc18183091a4e48ac68d80df016e1be440887370f3608a420f84210e0718dc1b4836b029e436231dc6ff116a346404580d1018601843559127085210b4695842f005e007c1ae836f0bc234a401e83e107861e1c3c4880f10221dfc366838b002a124407a811b1a050b0e0f881891a3e0b0c1088d22858707c40c4818b1a4e05fc68d82c3068e348a161c1f10312347c37f818b1a4e09e40bf86670cb60bd403082c303f2348c45a8d190116349c0b1835924da34c431d91ae8dff033c06186ab035e06d411e8d20858701840f881890316349c45a8d191a3e05fc68d80df058609e4392880f0e920a5494d42c384f2058c06780c30d5623243928729101e1ffc3a4876906620c1c6908239047e0a3c69141f18cce196c08e81f10e060b0c37f832105ea4a7495091a70e160c8408e88b5031a36ac07b82c504f2033c06180610d5625ec183870d03ee06bc11e92a68e1b058c39687c10e1a049c2b085671a0a067c5b352ad8d56113c22992aca34f07c438182c30dfe0b1408e86670cb60c8417a929d2542018407091a70e164ac46ef470b8e164a82958c08b04f24ac46cd8307145d4ac60b180d1019e030c355823d047200c411f842d232a113c6ec51a780c209e4162929d01c24a8404588b502c6033c06192b112f61afc35591a725224a9611f8238a54322d48ee86bf1a954a7645a82111a7a083c10882c5019e25ec18391b68dff1c0c37f92a5116a1bfc6a081f10e0604740678349256e0b0c94e8dc7116a3504045811d02c611548d7929aa50318646c851af84f6018407092a08dff033c08e81f106924adc381922b250222d4699808b02c6354c0708d631aa6115492c8d131aa10b0e0f8811d116a033c8d78349058635049158d32869305fc0c58d58858746bc38181f1023a033c16182111b4248ac6a942c3819e04740f891af256e0d0c38192bd253a0b0c136929a85930f541ee80788587356494e82c90586499c07b8343023a018437f81f90e5a1f043c792bb1b7e11341a452bb81a2030c3559127085a36f41ae84c308a20f2237fc0d10192196c33285db1b8e17846de83f507b2139c36bc5a1034d0d2665b808b02c6018437f86d7016e038418e92c5069200543b9836906d61fee40b87fb0cb14a76933816300c24a7495d81f6a57b1c0c0f8811d019e48ac19c82bf256209b46a952b180c2058c95892bb8e5a1f043869172a56f37149158d60a35f1c0c08e86670cb60c8417a91aea55f0c94517528f842236aa385c2c504f2058c030817f22e61c2c3f8872b25624a061088d52a3f71c248b951dd9a9205fc69951af858a3456192897a8e0707c408e88b501a2033c06186670cb61aac3328d371a9e48ac0bf82f51afe36243818d0b0a5e3614893842d1b0613b401884c3047a35dc1838b23864e2c8a685c327255d1c0e0f88d4f02fe36248d780cf023a48ac6bf88b51a6e022c0b180c300c21aac3818d77047208fc6bc80e104de47c2682cb39065e2e12381c0cf023a07c46a7922b1afe09d40bf8d89235e35e445a8d370116058c05e80c300c203848f8823f0486090467687031ac91d3e35f8d7e83e3342c8ee81f1031e04746bc91fb23fd07c60c580df116a058c06880c300c21aac94092bd1a0a1c7c39087ff0fe21b4437487090e521bf43a78d1500ea08440f881ef1a7a36ac04580f7016e0054226835d251d345606f816301a201840008003006e048468a821103e236ac05b84c3089a48dc6d34d158972037c06880cf0192018403d83dd1a2a46dc6d58273240a130c2ed83d91b49345606f92ba9a0b4a0406f80611a0a1c14385880f0fe21b943a486fd1a2a01d401a8037007a4adc95dc26d05294ade05e80c319e64aec6d14d1581be22d40b18061042207c469e808b256d34160b180df033a062c45a80611a0a084469e8dab01ee15840904d0582c6037c0ce92bd25020afc19c818f06b6)))) (q (q (ReplayFast.packedGroup 6 0x36349248d771b26036401b845104220f840f8c1f1016d49be1f08244916b1aac04b842d004a22d2389c6ab012a08f40118712a4bf33f413192558486462a45ac6ab012e22d421447138d56025411c823d01aa0704389520f8782341e25c812e975f090436948b588e60352389c0e904cd07c637d923f00f1063645a818d01c234f40c680d901a21aac907817d02fe495491b925f24de07c46e28dd91bbe0c1c38641f1a4de497c0c680d901a2495491b920f02fa1aac9488bbb03e21afc68341f1a4be4a44907817b1a6207c45d784bd0ac237742d08bb483e3058c45a81f123b2479c92f920f02f605f493792070e261ffc3848d3101ee018494cc4b902414a46907817d03e2063407091d924ad49be0f8920f02fe05f48ec8cf8a4cf03846d55255a41e05fc0be817b031a03640f891d90cb61aac33283b509da497c67c9267060e2eec5d7926f0c3249548cb526f9bbe130c69852678cca196c1da84ed0d5637146938dc719ee130c4418d0718e9497e907817f02fa063406c80e1234e49548cb852f1b5549563a786bf245f220c67f5197a32e376a8d3cdc519ee14bc8d352159b3633bc297925ea41f4a640c652079a62371c07b8307027d47ee6ae8ceb029648da8eecd271a5a46be184836a99f333e46c847018e0202da8cbc6bf1bb11da62a283070c3214bc2988309045608b420e8cbb0d7a0c7c3b451879a5e14bc69651859a62113c6965179a492113c6ce51458d5645e26adc6ab1b7a3714893852f1b7d3426924852f1b35341e30c8dbe99f333e46ce4cfb8956149a65bc42f085132ae03081208ed306f40dd863721b11ba60a186bba4aa352a20cccfd1a0214bc1b5c61908410da6182830121b10d2613a92b286070afc101418d83e2063418182231b410c0e0c692b506050c2613a83070022004c09f841904590c0e45a81f123b2479c0c68d8d04ea058c03080b70df61ffc38488b5031a34f40f891d902c601846d683031aa61afc6d581891a4603dc08f82bf0292052c6878cf322fa0984683430382fe0b0e35f8daa848b0184907418d831a22d40f891d923ce058c03082231a5209141a48d591a8232dc6e38d911b8a05ec67d8d27016e03dc37c86e91022186429787110e6e1e6c09f841f08420c2418185510d76004c1b58369195608a2122c24503e247641118d29031a22d48f3816300c21aac6848cfb016e0b0c37d8d331aa20d643ff8307171a1e2c30c876899f7113c67d42c382fe06340f8822323b234a41228d09116a479c0b18061016e1bdc37e880f0fe21d243b586bf23ba366c1838331057e45f41618d729a1322d40f891d923ce058c0308d631b3a4a440bf8ddf230e02dc37b86fd101e1fc43a4876b06624614161c21304820a3a122c1f123b2088c694818d116a479c0b180d10186018435582c3048a352c6b1929102f605fc6988ddf01ee461c05b86f90df620443ff87110f1604fc2978ddb224e10b46ea835d06de130c1e083e11b9d091603088b503e2063411191d91a520b0c8f38163048a342430c8cfb016e1bec3ff878b0ed333ec06880c300c21aac35f86390ed205fc6af9127085a35741ae836f07860f846ad476981a2030c03086ab1bb2449c2168dd306ba0dbc3b44cfb8d564ab422a8cfa848b479c65682451a1335440bf8cf98d7e366a122c34502c602f406186ab060e1af435f824519f21cdc40886f9016e4ab467dc45302fe33d267cc6ab04560a2452942458d562eec227852b0a6202dc37c88110e6e1e6c116822b002606f40dd823f0486091420e90d9085e029c65442c3a3b2479c0b183491ab2350465b8dc71b2237140bd82c31a4e02dc07b86f910221c4439b879b0dd21864297842106d2107c009813f06d60c742a886bb04520c24655c24521b11ba60b182c3016e1bec3ff878b0d5636fc8cb9127057e36f42619240831b063c45a81f123b2479c0b180cf01920184655822306b234a40c6823f04c2098c0df8883040a080c2f982bf19d602dc8f886fb068e1ffc6a091fb0dd133ae90a8dd50896376a374cdc50312349a0c6c8b503e247648f3816300c21ba40c68ceb048633e40a58d4099f30d1c8c5926f23e218fc6a54ceb916a07c48ec814b1a751ba6030803b042601d437487ff0e9a0a4495582411b2106360c781f1116a02f40c6818919f234d46848cea99f307c406780c9037e081410185f30bf60afc0f5803500ae016c0298cf919f60f84917418d819e03240c691451ae546b637b80b6a34f220c6df518b868e0c1c5614caba3ee156c0c788b503e247648f38163019e03240308223031a34a4655821323160d1c8f8823f2552451633381bf040a080c2fd82dd2289462e8c58d6c995702dc37b880f0e92476465592ab037e080c16e8daea31736bc16e917c9a534a8c1378d90995702dc8c986f7101e1d249558d91048235b237fd1e71a7606d438542c38d5611342288dbf224e36f20f8c1f1030e0b0c31dc63b04f609f46bf463b9b1609e46e342c38dfe07c40bd8187058622d40b180cf01860184355863b1b16352c6b18dc71bbe461c04580b70dee203c3918cab1b3a08f411c81af038208fc6ba820f1a0700ec0ed4cab916a352c045816300c2461c05b86f910221cdc05e8307036a089c11f918a8e9f220c680463b8dfe07c40c382c3116a1aac31d8d891b8a35243a78d9b060e) (ReplayFast.packedGroup 6 0x34c2be84b91ade476c2658d99042222d43c3823a916b1bec3ff87290dee203c3728061006206bc0e081f903ee176c162916d1a3a0f7445a4d9980c24a6c0928d229adf025437d87ff0e521bdc407874904fa063403086ab1b4a0844681823f047600b40d781f7057e0b140968d2a9a0709f41484723812a06343558239047a08fc0d781c10e46118438947238dee203c3918da51ade08446814d87812a09f4045816f00c202dc37d87ff0e521e2c0c686ab076a361c6c292291b4e08440fc81fb035e004c15f82c5047a0f2469680cb22e5361e0458061016e1bec3ff878b031a0d8c6b98d7903b6034c2be857909720f041f18d658b2e361a0edc0950dee203c39186ab047208f411f81af0382359401d821303b535ce1b18061016e1bec3ff878b031a35ca692c27d011605bc03080b70df61ffc3c5818d1b2e35dc6cc8d9523b611846928d209b33063403083631ae717841e484b91ab7116c2be4725848a0c840c686670cb61aac6ce8ddb012a1a7c6c5872519d6105c8ed82f51a620b1409d8b2c8e4b367404a869f1b160c8431d816f0116063403080b70dee1bec40787ff0dca1e2c6d682110e4a37548ed84611a6234962be80f7058a32ee25c92408e4b06341b1872507c637743b4c45b0b2e15e2392c095031a018435583c100f212e401b803b0afa34046ba80d324151c0e10885df858a46322eec26f04f235e2164c5971b31093607b82c52481091635582c9049a449c6e982450bbe0e346e285dd23d605946db45dd9bbe177413b8453011601840da85e1251e1c2a1c6c5df011605bc1c645df81b248ba1c6cddf04ee1aac8938dd308a6025c03080b70dee203c3788dab1106115c65b8cfe848b0b246ef86ab049a449c6e98453012e022c6cd869f1b1209ec2f0838d068a37140b78244871b0b249334245812e1a7c6c4838d0d56449c6e9928f04890e3635591271ba60f848708dcc849b0b2493382c91bbe3764227824d1b8a0d146cd8619071a17761118d88871b0b246ef83451b36022c09b86ab1b560844689924314a50d160c680610d56025434f82811442362411e8341067a08fc13d81af03820afc1a18d73041e07dc392880f0e920a3c6d5424d8592377c227808b00c205bc13e80b70df2204438887370f3609348ec87691b3509361648ddf089e022c0b7806104fa02dc37c88110e6e36241268d9b0c320c1c0da822c849b0b246c48ddf089e022c0b780610a5614c46d58211012a09f405b86fb0ffe1ca437b880f0e9232ec355829523260d1411f823b035e070438581f71ae6177c2ee82c1049a4362164c2c9071a1c0c6ad8d2501b2088c8d34d25871a0b243818d5b1ad609dc04b91f702e2022c03086ab016e1bdc40786f10446368469291a6996f090c65b4d5b82e2022c90a86bf23ee09d403080b70dee203c3788dad012e1aac3a78d258486115c65bccb7230d22d601d80788e070b2495d82c9071a22d49098d6b012e1aac069842d06de0d74134912723ee05c40458061016e1bec3ff878b0e06349494e85e11b8d1c0e6b580611ab635fc3818dbaa427025c35580d3085a0dbc1ae8269224e47dc0b8808b00c2484c05b921581b21afc3a752138d7e1bec3ff878b23ee01846ea8dcf07c2159c1e048b5916a0b226e3d2751af922d60c688b49a4b35ac6de8d832562369245ac45711690e361c68d2523b2088c6c84d25871a35ac164809723ee05c404586ab1a4a371c0698269050210b46ad8d7f1b420dbc2f080e1042249bc6dd4dc79a4a371c16451a384e209ec6bc4dc78d56025c11e80311b27115c2164d6b8272371a692c38d0d560b2489391f702e2022c0308d9d1aee364413d8d252552484c6844d259b3a35dc13d82c9012e1aac069842d06de4a42684c709031a0d0415f8d251a42468c6c7438d8592025c8fb8171011601843558d6b01a609a4214842d085e00c400f835d06de4acc8ec8d091b26363401e83e101c2485405b80990dee098c40786f10efe027c1c686d90b8a07aa959c2c91ad6034c13492b32577220c94f52b38d560b248938097085a0dbc8fb81710116018405b86f7101e1b9435f92a780c2362c6ea8dad1b9e084401e83e100f135ae16492a91ad6476495352a9812e063435580d701b2485411e8023238135ae190863b059247dc0b8808b00c202dc37b880f0de21afc6b55187806e027a6b5c09701161aac6ce8239047a08fc01881c1085635d4217843b0076027c68042c98a5e47dc0b8808b1bb60b246b58d97230e36fc14192b72565461e29792a0a2e712e40994d6b859214bc95442c98a5e376c1648d9704ee47dc0b8808b00c235ac95b80b69ad714bc6ed82c91b2e09dc0b8818d00c21bec3ff87090e524a846df8341057e35ac8b98d84859314bc6ed91f702e2022c95b918705914ade0708da6a56736146d392b18422344a954cddb05021afc6df42c980c21aac04a869f047a36140118031035e070413d8d71016e083c01d86f70e16203c2ed82c9245135ae0308d6b0dc54a8635f8ddaa30f0334063852f1bb647dc0b8808b031a0184355869f047a361401681af038209ec6b880b7041e1bec3ff872903ee0afc0968341230e0b146df517385ca45cc8c3529d80c21144909929ca53f038406c8cf2a53b01843c5872907860f846c08da3036a08440fc52918a5e05c40458061242a)) (q (ReplayFast.packedGroup 6 0x3d431c82271a2e4a9c11f824300b234046c0c0e901410c2631d8b2d0586022c03086ab061235fc6c88d6b042202542f08d078e16340e0d7823b047e464a184cb2d0116018431d80b70df61ffc3c582c31a06362c6bb81db061236620edc0d303b5340e09e865b0cc60ed42fc8b2d0116018431d80b70df61ffc39486f7101e1d2416186ab0422340c04a9193052a08fc685823b057e06bc0fb4d03876a367492885e1065e2ee264ac23d192a08e2596c16f02ca2cb46814c95835e08fc6ca42c3827a063435582c31b5a1da46d28d9f08b22c1c6c6861913fd2c1e14087128ed3088c6bc8dad0cc6196c35583b50bc217e464a8bb91536083c3b4821d0c3208846d38b071106098a3b4cd8d050246da161c13d011601846d0816f1b5a09f405b86f90df620443ff87110e6e1e6c38487691b4a367c16191d9235e3632161c4591b4236b40b782c31af11da66d0816f011601846d6827d016e1bec3ff878b0df220443cd818d1b8e47646c68d071b020f8c1c687691b51371e6d68d8708b60c226cfc6ab1b3d36de1088dc69b6312e4269824d1a61366e0458061016e1be4408879b027a00d40038005006e106c6ca8d01085e08fc0544d998d7e36226cac08b00c202dc37d87ff0e5204f4108919503ee0afc68542c3858606342be84df097236626c3cda1058636b2683c08b00c24a8c05b86fb0ffe1e2c37c88110e22087409e818d24ae232c09f80f1002203dc1e08d071a4536066d086bf1b591cd631d91a30e6935be06980c70d5608f411c81af047e448a68ec45b1a3a349c6b2c6bf0e19349e22c8dbc9a3b11646ea4725897201846ca84df0e4a3482386c6ab1ba6366c6ef9127060e1c346ec438d827a022c6ef8d9b071a3764689c36306d53436645856118e9340e0b781711b891e1e33890c6868b0d146cd4705a1ea02da214c6ab012a4a04498433b8892439c8fd424590221e6a115c097085106f603080b70dee203c3728079000a1c2a09ec2450f0e06f411181bd23b204f411586ab1b7a36848938d2924c6340a0dec13d048a06340de85790afe15f425c81370d56349c68e91a321ce165c686912723b649748ff927506764ab48ac918501ee4a1c65582bf0e0a0ce440783430e3a067219dc08b00c202dc37b86fb101e1ffc372871d0e120cec1408d650422344c03a8d21000604826b2cd2301ee32aa19dc18d00e20cf41a1833b033a0d22686c65b0cca360c6ae8da509d205946868db09a3b04f411586ab1b7a347489392629a4f08ac6b54d1d8c76340e09e8245031a06f42be84b90456022c0308dbd23b6349c07b816d197302dc8fc8120827b09140c681bd0afa12e42bc822b0116018409e8d6b0446114c6d08cb9165a09c41f1816514a302dc37b86fb101e1ffc372878b00ee001c1e0413d876a06f4115824501160184331865b1ad617e4229830923461e2c3ff86fb016e059409e834921ce353c2f0821114a132e62cb8dc0965b439c6ac430988a60ed40c6857d097215e40308b2d06ba0d8c658922906120f1a658c6ab1953025c2164b2d88a606342be84b90af201841e083c907c617846b2422b848a08ac3c3c0df01c20d223a7c61916590d268738d5283771c4439b879b037508ae115824508be06342bc86ab012e117c237842885930f8c1f08dca845705bc122818d00c208ac224857d0af212e42bf8349059237448ed8d2d01ee0484382880f0e3a439c6af819d068e369a164c2c904560c1c20b92308e470d1c5c64349876a33aa115c2c904ea05bc122808b031a018405b86f90df620443ff87110e6e1e6c384822b069206ec6e891db08c21e1c696434984560b2413a808b02de018405b86fb0ffe1c24122818d069215f425c80610e461c9607b81208e4737548ed8d30849b05bc045824c869311846ea422b859209d4045816f00c202dc37d87ff0f161be4408879b0e6e1c4418382450ab606341a481bb197206f42be857909720c2411583c086130f8c2cb8dd684571cdc045801306ca08b41138545063e185486d41bd88b609120ddc30704ea05bc04586ab0a6214ac1848619083a08b446e822b085e18dc0d981bd037608fc35e831f013a43646548cb100a602a21a4cddb059209d4045816f00c202dc37d87ff0f161be440887370e220914184818d00c2116c2be857909720f041f185971bb90b260b7824501161aac3918411012e449c22f8429085a10bc018836f05920d2434f823b047e1c948a28d831b4a3724108803d246e475c68147258d56449c2298dcf0e9e4a9c01e86f5013d0d26208924908a63672164c18d08be15f425c80970d5610b41b7835d004a449c190806105921a7c31d80b70dee1bec40787ff0dca1e2c95383491ade360a1a4c06107820f241f085e11b010b2622f80970d5610b41ae841100c24924164878b0ffe1bec1a480b68e4705bc122818d0e4a1c8c2298ceb089e45e48ed80950d3e46148739247058a357c9438da68e471c9413e816f048a022c0c68061016e1bec3ff878b0e121c8c8ec8d971a3a36548ed84610f0e348268ed1d906c6116c164c18d00c215f42bc84b907820f8c16447238e4a09146928d87048a05bc13e808b00c202dc37d87ff0e121c8c45ac18d00c2360c8ed84611a3e1e1e2be80f725311c8e04a827d00c202dc37d87ff0e121bdc40787490642063435587230196) (q (ReplayFast.packedGroup 6 0x34dc6a28d3d042209b409c85f908a6178437f889d24b1076e07a822303b60b0e21480e1016a34f20edc42901ea0c8405a8d3d1a8e34dc0ed844f1ad5076e10880b51a8e023c07a92590691051e03080b700c21bec3ff87090606047a07ac0f5016a10a46a040f5816a06343558703224e076c03691d90d3e051c0b480f508be15e437491990b3634ca0a3c6ab224e025c20880b5031a0b248a28d45028e00bc216845f05850b263558097031a0b2438980b5031a018469e8d1923ce352c0708453016e1bec3ff878b067632c41ae836f1a860f841e084b9098615f46a442c9816a063403091991a7a479c6a580e108a602dc37d87ff0f160cec658802f06ba0dbc6a183e1241d076e3558703224e02d40c680610de202ac05980f508be15f465886e909720d741b79199099e350c69e8d451a6e0b2401e821103b601e2378c5dd0d561c0c8938411016a1c446cf8d451b0603848cc86f08e231c0c3558097031a1c44389c147005e364a388c5dd082202d40308d4b1a7a34dc913845301c2084419d8cb106de350c1f081bd23d2002c0fc433b88be0cea381c7110c761c0c21480b5031a352c1a48d3d1a8e351469b808f089e1c4c0b980f523b63462389c21101c2025405a80610d5602dc37d87ff0e521c4c68c82c51a0607da389c0b5031a476c93447038e061c468ec842906910d161a28d308e1b369c6c686191b591c0e31d8429076a33ac05a8d4b1a8e34dc381816901ea439c6994703811e02d469e80e11ae649a2378c7031a551ba605a818d0cb619940b9816901ea346c2be85790dc71664274469fa54634a46c64429831a46721a4c0b50dd10b0e35f82c2868b1864690433b816a49aa0edc3c1027b46d437240f582e605dc69791991a9102d60c686ab027a02d407080f5253e220c95b81390ed2369422c8b071b1a186454e807307ea306a07ac0b501c2037c1a48d86816b04f40c680f5089202d40ed813904464ad42299247160e45e4108834483b703d409e86ab03b647dc95a833b060e2eec31f8ddf21ce0d646b18419868e2e1219dc0f523ee1aac9318d6b1b8a449c229833a871b090c564436b9a1634120edc0f5027a0634333865b0d5647dc95a81db08a6113c8bc80950d3e0b0c873833b06b24ab489391db05ea36fc1a38d0485871aac67a41db9ad636746ef80950d3e439c6c583591ac608441a38a5e81eb04f416180f50272088c39a81db1b6e0d1603080710cc6196c3558a4b153a18e41108619224a2a6a0edc0f504461cd409c82c3027a022c09b818d00c2198c32d86ab03b62c1c6bb8211153a18e454d85f9076a492490b91e3016e488c8c941db81ea088c39a81390116018422d81db016e05c41a241db831a03d40698341057e0cf41a182c308b2116c11187350df61ffc68481db061301841088d6e81eb0b0c09e808b031a01843558b2d0612476469480b70df2204438887370f361b8c1c680f51ad636f48938dbf085218641b5841f002610bc114823f048633dc07480a681eb34746948b2d01161aac1838bbb119e04fc00780f501ee089c11f8243048248dc38991dd0d7e186438691db1ba10e363718b2d01160184161830923b234a405b86f910221e6c37b880f0de204f4355838d1ad6344c6df80971106115c65b8cf6871b1b8c596808b00c20b0c18491d91a5202dc37d87ff0f161be4408879b0e6e1c4409e818d0d560c1c5dd88cf027e004400780f5044e08fc121824108321c4c35f8639071a0f243dfc4b90af91c4e68b8d011aea015c6c04419827a0c1c467808b0182116c22b838d08321afc0508d1700ae35d2371cb2d01160184161830923b234a405b86fb0ffe1c2409e818d1b3a36446c786e31a3a1c4c2be8d648e4b01b41fa85f307b11c4e6ce813d0e4a3592371c713061247646c88d9d165a022c03082c31a5202dc37c88110f3604f40c687bf1a1634141ac90e70dc51efe8ec808b057e0b7467c8d210afa03dc65d4713861247646c88d9d165a022c03082c31a5202dc37c88110f36116c371c6bf07190c2659682c3027a022c03086ab0c7602dc37b86f90df6203c40887ff0e921c4439b879b0e520c2438986e31b7a35fc6b59127042236fc902836b0bb60d848748dba8dc704f410e8d1d0c762cb404586ab060e2eec09f800f044e090c91b92b9165a022c09e8307027e03c4465818d00c208443719205057e36c409692068e270c24596808b00c218ec05b86fd0fe21efc37c88110f361bdc40786e5058604f40c686ab116a36f46938d7f1b2201bc8938713042236fc05f8c9521d236ec01e836100f2106c1ee83e5085e0f646e0847b0972132c2bf856d1b89325604a86ab0bb6341a45ac309165a022c030863b016e1bec3ff8709192a362c45a8d98992b0c24596808b00c218ec05b86f7101e1d24161813d0422349404a8c951b2a032c06985db1b3636c6355863917760c9414a4d9b858608440458061016e1bdc40786e5228a37546cd90e900f2373c1ee83e507b236c46ee4d25861204f46ce9249082234946b24d95812a02dc37b880f0e921aac382870b057e06bc685823b047e0a3a64ac09505861aac64a4309965a022c030863b016e1bec3ff87290df2204439b87110dee203c37282c3076a0c246ca83071afe35ac10885e12409365632d86630bf204f404586ab1776233c09f8bb9001e) (ReplayFast.packedGroup 6 0x88e05a8cd08377024c93f413980c6019468f407f80fe476409c822300fe06ec05a8cd301d601b403e804b009234440a88cf6844706ec11180eb00fe01b4333830900fa012c15d4223837602d466f90e703b506ee03f806d016a06ec66980ed049a088c040424d816a103466941bb86b201fc8ec806d016a1aac0dd8cd91b4e357c6cb838d068e0c1c02480e5171a376c31c8401171506ee03f83590376088c03691b0844f06fc0f542238096012467341bba3b202d43788cce831b0f34274407f80fe063409c80b5044633120c6c07f1a6e01946a3808f1a82177469e8d3302d2038c6a5844f016e1bdc4078749255602d466280ed041a36cc69a407f80fe36fc0c690e71afe37142978da1016a334c1848d6d041a088c6d08d6d1b2209841208a22831b01fc6df808b1ab205949318da11ab2038c6bf806504da02dc37c88110e6e35ac05a8cd300d203b420681bb0102364400c818c837709b405a8cd300d206d430c82290482090c6b68cf7009a492a0c6c0ed00d21aac2068db30592020207ac069009a020203fc1bb21ce465c07a81bb016a063403f86bf19ba088e0758069012a1aac18482c900f9063605a86670cb6337c6ef852f06d6440c17a40f5837617740b7808b016a0d0c0c68cd91b0a369c6ec8069061201948fb8d71041a0c0407a8cfc831b06ec03f824d044602543558227019602fc0ed830904ce063411d4301849603748ca41db816a076a126c24d068617740b7808b016a337c6ef8069061247dc18080f51a010c066ba80dd04960c0a126c095016a1aac66780eb06120934164c01d0092099c11d424d816a43cc667407f837601fc111c429044501fe0dd807f067633e203fc07f1b1906ee2ee816f0116199c32d86ab06b206ec06180cf049a36146d38ddb1abe01941a380e3254237640c482f51a5a49b41628b1b060e18fc6cb92a523e109360dd80bd019e030c1ac86670cb61aac216818905ea093411c823d044e09741808d4f195e354c6b18d1b1a9a0b1410692af05910c0611f86670cb60bd41b585dd02de022c180834701c649b420b83051a3e018c8f8430580ca47c2181cd8b1aea019410691948603199c32d82f51af232d46d6929b05922d0431c86d906050b261b5852b0a620b24936424d8cce196c17a83590bba1aac182824d1a9e35446b18d1b058a0c02126c36b0a5614c40b7808b068e038c9368417068a018c05b86fd0fe21dac20c86190c2e184c6598d77058a093458d868306d110660b78d8b1b3a0b1496443058d561c3492b9296837702d40dd8cd9060a02549508dd908d6357c0a58cfc860b369c6af8347016a33640348359050a365c1c683070122012407282c3060906ee0dd8419085a1aec35e80b50692331a164c6170c260b2458d46bd812a177405a86bd08d6332a35ec0950d7a11ac0b7808b01c6019422780b70df61ffc3c580b508b615f425c824d1986476c9008cd68d7b025405a8cdf08d7116c2bc80e5009201a423580a28d77156c2ee816f0116089c069857d09721aec6a78d63255a33a403280dd016e093437d8d1b0ffe476c3c592011ab91aee07188c902de022c032814b1a02113c12680b719ca1bec90f87ff06c617843c583c8885b10b41a48222885b10b46b186bf1ac110b621686bf029633fa216c14b1a0110662ee8d791aa64ad46d686bf1b561aec032816f011633cc06d80b70df61ffc3c5822701a615f425c824d1a46476c9014227812a1aac8dc823883770d6414281bb08321bc4034822701220394161422786b206ec131842d0d7a0d642ee82268de302d43558cdf199a331c30c83070e4506ee2ee86670cb61aac3868d791b1a495c95a8dad11b62eec5c686bf064e06ec5a08dab10220bd439391db24a6369236cc023003a02d42008cce8d7b353c92a8cec8803180c0404305970a02d466c80690d6e37642b3855f17062e1c18285a2871b365c92f8da686770c1c2ee816f01161aac131838d0676090c06e8ac9114a2b3c29784171b1202dc0da873a871b02d4876838d197d01fe18380ef21ce02d43328ccf1b5601a429788cf061209846b48ac9048e33cc02480a5110201fc200910522ce343c6d18da9092e2eaa235c46b01011aee05a8349199d089e032816f01161aac131842d060e06d435d86bd0db233a412180dd159e089c20b8aaa8db31bc418386bd0d6e1aac1a3918b171a1b6420a804d16fe100422346f1816a331c92a8cbe8dd31bf405b441986b210641a48263085a0c1c35d86bd0a5e358492a8cfe8d7b2e145648347048633a235dd1d11aa510b68e18cee883302d46668ccf198e43b418384188853012487b4349809201a4925433b84c633cc67f852f15921b64184c04d21ed0c16287807e86072cac09d8b6a86030c1c3a742c9860a0c0435e90d88587116c06a4223816a337c0edc6bf19b9063600e807c8287486c04f41398d7632b207ac049249502d605a822301e902d621482c3012e076c05580b101ea02d40c686ab1a6e34f409c8d3b05020cf41a0823d06860afc0188309085904e605a8d3d1a6e084435582c3224e104407a81430cc6196c09c85f9244e4734514888323790b0e21481db015602c407a80b5031a01843558d371a7a08441a4809514420a0411e823f067a0d040d7916a83b703d416182230852076c355912701ea02d403086630cb6))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c25a4d518d2a13b26a7c69505dd353624284b29a930e7425b4d438d561ae26a0c7130f02187a69ec485096134d615182b88e7f1d3c39f4d3387461762698c5b30c4934be38c87249a3b157c29b47c99a3a1f22696c7a9093534ae140833c9a53200c34d4d278b6e16d40194d1f8a96347a68bc5411a2d3496949834c9a474a0c34d4d21838208da68fc08b01120c740cc815c8f6f34fc3db8d1da4f61a6a68dc45b08f2035268cc299065e0c4a68bc4810a71344e14092609a2301943c7920d0bc6343e908800b03f1342e047844f0f4134261b683ef07a5341e02a80a29a0b0f0c09e80789a0705fc07782c29a03018c26187cb2236049a67fc5b90c4933f6137834724f206ec1984cf9827a01da67bccf520da0f948334cf587c20f8c8344cf38092028a677c10922dd33b60c0812c99d705cc162811e99d303f40bc916e98370db426f8c1a99cb102c04243698b820da266fc5c30cdd33761bc83770cdd336e22c83d499b310340424cd7890a12ba66ac2a30569334e23082c899a306240964ccfa2960d2a666c01921e5332e06781a2999309dc9084cc781a611ea662c5570d71330e08d80ff056933062dc862a997f142c2429166997b0d7c1e04cbb897204ba65bc6450e761cba65ac12f005e0f4a659c371076132be2a686b485d30ba4171866e995b16cc3154cab80a2325646486b8983711841e94baba15e11548564b6b806e01d25a0c55709612c1e35382fe95fb11641e94aab824228a688c801491b7116423d48cb817e02f419e48c981d222d622180a2913b48f438e488180620eba411c1c303d5207e2618126903b12e42ba481b899e04ca40cc2bf2481205e8c180a09027204c096481586da0fc41d84813820a0ada408c5d70761203e07690f2900f0d0c19b47ff86da0ec23fcc0ef03491fde35a877b06990dc61b983710cdd1fd603a91090e191fce0be81a28fe3012c87947ef8e4a1fa63cd85888fc703bc23d47df80ea1f76376875105290bae175866105e51f6e91f8074828f01b40a341438112050a385c0650e151c1603287048fab01bc88b47d380ce47a23e6c26f25551f2e22691fc849b059c12647c382ce32aa3e0c167250d1eee04491868f6302d4876407980c201e203ac06100e901de030807680f7018403d45cd8ce617320fbc06503ed027e044809e84530234114413f811604fa1e2c06707890f0e03383c2883b023c20e43c180ce0f021e4c06707910f1e03383c683fb01940fe41f980ca07e20fdc06503f5049e03181268243018c090412380c6048a092c0630249047e031811e8837023c20d441f811e107a24fc675093d127633a849c893719d424d422d811a08b2210c08f08411a76338869c8d4319c435044998cea12622e7c6730b9d172633985c88b9719cc2e547ab80d647523d2c8070fb91d5e40387568e63201c39847a3900e1f4a391c8170e451d0640b87408e2f205c38b46d18ffe1b423d0c80f23591b2640786c88f33203c3f7477d901e1e623bdc77d0ef51d963be87648e8f1df43a3471b8efa1c6a3cdc7cd0f951e5e3e687ba8f2b1f343d5478b8f9a1e923c2c7cd0f2d1c663e687188f031fdc3f4476f8fee1f7a3b6c7f70f451dae3fb87948ed31fdc3ea4659904619623a7c8230fc51d1641187da8e771dbc3fa47378ede1f0a39ac76f0f091cb63e087f28e531fc43d847218fe21c82366c8110d991c9e40887808d6b207c35a4725903a1ad2391c8150d691c7640986b48e27206c35a46d590321ad232cc7f90cb1005636a80148da31b4400a46cd8d9a0052364c6c900291c46183816f04ea0cc2386c0f700c64722384c4590e491c0e34691648dff025489f4425812e1092054c0910151029604880a4840701b41014427812e109a215c0970855189e3558626841701b4105420780da081a102c06d040908260368208847b025411e4235812a08d211bc095046d08e604a82388dfb025486b423b812a08ea1eac06f07a904b6035812c826701ac099413580d604d2042c0690109028e04880a28143024405040a78122029a098c06b026104be035812e8c531aac314462b8d5618aa312c6ab0c49020603480808283024c0a04145812605121ebc06f07ad0f6603783d887a701bc1e946fb816a48ea37cc37522191bde0768db28de301b485c46d9816a337a35ec0b519b91aee05a8cda8d3f02d466c463f816a335a309c0b519a9177605a8cce8a6302d4666452b816a332a235c0b5199110b605a8cc6885302d46614419816a330220bc0b5197d100605a8cc487b702d4669438d82f60dae035919a86d316fc01943458fee1d1219dc0e124590c16035817b02590c0e2cd90fc860316640d342c980de0f6a0ddc7c10ed904e65928325167102de2b08afc80ff1dbc3d0407d80fe02dc03e8222826f0054944872c816f01fc92d807f016a06ec03f80b5027204dc8ec869f06b201fc03e808f233202d466792351986331c0318173068e472c66080f3233a061466e844d016e1bdc37d880f0ffe1c74384819d023e048415f855d06d504de03f80b5026e06ee03e8cd2826f01fc05a8137027301f466c413780fe4664333865b05ea0d6409b807d837601a403e80bd233904de1b58137197a105c04785dd233204e405a8ccb199e48d46618cc7058a05cc1a380b714621bec92687ff0e12442c126c0f3023d) (ReplayFast.packedGroup 6 0x22ec2a788c7105e0c5c3388091010e0254049813b0d6a1c7438d87b31a2e11bc45c809d08263ad4754815f02ba087c089811114520932124cdd11f42185c41f809b10ee09246b88928849319c40628091012a00a4049854502760a6418b8fad1d723d9c12486b50eca0c3416282031f4d227614c888a90ef21dc7fe488b865e370243bc617107e21dc14c86710a7a3704190835690ef20fc04d861710ee1554445890b12623732445c617012e006404a8029195a18ac33581eb056921de29e82990cfe0c5c3388097012a24444948481027621dc49c8cad0c5624dc2d2863521b121de14c83170c6222723cac79509310cb62a38590865718dc70c409b908a374430b883f111619c42a58317013618d435a876505320cbc186813b10c5026e33f854b0afe0c5c33880970122021c04a8093122e1c94391879b10061a6c277850309f2026c43b8cad122623cc48e8485125a459c09d8905013a3ae204dc2990a9608846e08fad1ef23b9c827832d0656026c0a58db1089a163243bc4ef0122024c6ea892311ee1214498916710ee3ae248bc0970122025431b86311c3224f465689170aae0e8c223493d8afe031c0618093125a15e409d855f1f69222e2a5883f062e19c430b8097012a13fc44588450cfe1a6c40187230c6218d4314893c911713fc2a5888b062e19c449f88c71f2d24fe06280290406025c04a8cad062e19c404990bf10061c8c31885fb127e24c40f98fa69117152c27f83170ce23ac43918803217e222a758c097012a32b4318889e9c473ca478b814b1d31373604b8091005600640498eb91f6610c47d884750759185e30b8dcc915f1ad43b28884915b025c04a86330c5e22b465688ae9b9b387c41f48fd8aa2151447e4d39812202547664ccd9d8e37341838d38918b145425746178c2e21220c6c6910319226e2a985091a792246396927890ef027448546179ba2024404a80931ffa21dc30b889b118a3b1c78c8557112a224409d809d1d69231600c835321ee419c711489b812a03140148203018602e4048889b056623147638353034a388c2aa8fbd013a3b946f682111db9226e66680c50052080c05c8019012a3fcc7fd8211113638da666c0c50052080c04a88c52032025480348c58172333244dc6090101185e43b8dd1018a00a4101823f0172006404a809303d6185c44d88c51d6243cc496813b1e19185e11f8029003207ac30b883a9d6302540498f9f1dae0d4c7b846178c6a025404b8629018a00a410183170172006404981d71f3e3ffc7f990031262185c2e587d90e8e095410890f31c6d373e338832f218d34e604880931a72373243bc0c501863b4c110823f01220d4c43b83071dde3b641598dcf126121de11f8eb71d620acc6e788769c4703140148203012a024c7b28fa51f563ebc71182c51e81406672182132031419e09d8894a00f083c1068e529e8308444454ee58122025477281511e813bbe12382411ddd3ff67d086b89f7b04ec47e4eb78122024c12382411d6d3b6676c8243200d2276110889c9e4b16a42e54ed386820d62763c0951da63b1c0a581511e493b1e7698091012a3a540a48ec69daf024404a8ed702963ef27d0c0c50186025c1a0807c9f2f1b547c8d27b0d41373e04b8019012a00a46e74e19812e025431886351c313dc67fe8f71058a3fca7b1c4150a653cae240849a9e33009c00c811a9e2b16a411084150c3d3ac6048809501263ac47cf82431f413c36711820f1f4934e669c82c51e1a3d8c0aa8ea89a7302440498f8f1e260554759489d812a024c1888d3911393bfe38987690b913b4e048809501263ad47c881551e293b360f282649d770b3c6eb869c904320843614e1f812202541314dc1862e370270cc90b195a2412498c13b1261373e656862b03d619ac15d4dcd8122024c6e68dce9bbf3d240a88efe9b9b373479581511d99377639c87549b9f373c7cb4ddb8122024c7ca8eb902aa3c5a6ebc6e11019231e04b80950c6218d46eb88c69bb3157c29a4dd7995a23126eac91709fe24e236fc6df0935374e34686a89ba3009c061812c9a5b34b436a4d699ad21262691c6711a45373e78c81551d7537360a4814b1d35372e0a88ed29b9309fc0e382049b8f442408f40a580aa0292535ca8b14ee0e0c5354dc58c6218e439188251b4d370631882210e3a48f418541cd839a073c3374dbf837e08126dec5990af51b2603281b10d9136ee22783630bc20f226dbc5e1078d36c607b8cb89b5b023c22687a09b5703740718de69b53184411b4da78d021b0a6d2c1c10469368e869869c85a301ac1684da180b632ca67cccf907810b4603784e485970b2c32882d09b3f186420e4d9d812a0a0406a4d9b8c4e449a6ccc2830405365e07980f71d19365636686e69b27387c30c8e189973018c65c4d9180b600ca6c7c5bb1b1b1a4c3374d8b84d606cc12082289b13132c23083d8876711741d94d8783060a0419b4d858a12143c1d64d83865e42fc86286c49b0307cc8134d7f863a2e026bcc5a70b9535de23f84f1093535d62c5879b105135ce3d488269ae3154c35c4d6f8aa612ba6b6c0fd22dd357618a8d5c87670dd41ea43ab8756007c1d94d6b8cd617626b4c7950e4935962af8d638a7e162a6b0c8031009357e3d387d10b92194c24c453b8ace14ea6aec325061d35660f282ba9aa7)) (q (ReplayFast.packedGroup 6 0x1ae244bc3e100da40e444b8cf49143228443241b980d201bc0dc8f5b083243bc45081b900d201bc701806d1e76225c7a341b9914206e443248978422225a0dcc3dd03720f841f18d851bce0334064857c9bcf36147b08f530b423ccc7048de71e2e3c82704c025002e0ebc6fdc5fb1d61379e220814b1d493616036806b00be009400b889b1bce3d8479f8f111ea616846c288111e6610dc79a80df24ee20b47af803b03621b9c78b83631e4203dc3664de79136009400b85970b363d4479883ad08823c5c751814b1e3d06e60348e09037237ec17985111c0e0f7c6f38e009bf706e40348e09114201a47b883df1c0221946f3c06907ba009400b889b0b360eb46fd84411e2e379a7b8c0691c0e165c0348e0708323fea0dcc0691c120f740dc82f31dca149470341b980d201ac6fb8f150b2e381a0dbc1b9036e196278ac4bf10bd2286034857f11420bcc78a8ff91ee23fec7034ffd8f1a483488c9211001204827fdc3dd019a02ec23d8cc50a4d3dc62bf8f709ff315fc492c2f3019a0324037806b09de140c27b89251fef15e42724f7187ba3c5406680bb1ee211ea7f9c5a90c5a172a7dec6a110f53ece2ab8f389f6319a432e84e89f5f149c7d5c4a90d713dc66628f398042005c08d49198d420fac3c2880a9143246445083dd05e6149c2548f7091433ce41f188a10d42202c3cd85890a7a3dc678a86b89e9f169c2e44dcd84f2177a450cf3907c624646e682f300da0acc4508f439e86083c10990229e873fe4108900a9e730bcc7b88f1505e601bc036903d1e8641b245ec691117924661ee8f1505e6033405d8f3908f63d3c277850309fa13dc48c89251f4b155c69e4f5588763a7a7a7c06d00de3cec7a38f4384222284350880b0f36162429e86b89e730f7478a83e10f3f033405d847b00da3adc79c8f551e8a0384108879f1f423d3a3cfc06d1e72178413d845300d63c3c06680bb08f610bc06580c900be0084011808f06c61e7c30886191e8608dc11f919302da45bc78d4fa188721ae27cfce8f02ce3a2a6e6cdcd07ba3c544354dcd87ba0bcc06680bb00de01b40358f9f10f6140c8408f85205e3f7c1f0816708f6037c83e86a1086e2004845905f210e430c229827b0bc208441b185df1b9a49941e44f9f85e613bc7cdc87b0d42202c3cd854b0b113df6037806d07c200f48158fdb20b609ec06f80750dda1d440cc82949023009400b88109d5338647544f779b9a00341e44dd180de01b46e8902a9d7f3afc7cd81511da13afe0aa81491d7d354e24285571aa53dce33c86c09ee3140c43d4f6586a606aa7a0c32522bd3ca6250851c9e2f0324010916e9e2b033406480690af21af26fccde51bf6379e6f0814b1bf137966f28de702a238826f2c15502923792786c27b1cd93bbe00980051a09104e31a84129bab1a3c17c8dd49dcf3fdc10990209db34afc14842f39db20bca772c86510a213dc42f48bd80de01ac24284e885e70bcc77288bd1dba01b48218837042241ca772c2f3117a3b9476e806b00da3ddc41b82111ef93b9645e84bf05e63b7441b806d00de40fc108906e9dbb01bc03580691d0e387425f8e82917b01ac17988bc923f01ac45ec06f09ca217a449c91f117a07cc449412783fa463c0934ed9819a03242bc486b8176033423d86a3a2561ae2179c60d1db21a8c35384ef00da01ac01280171dba1434432885110b61a042a385890f8a430c362832105e62104303883710d60ec40f9838520513b7635380cd019201b42bd90311db20324066857b0d4e01bc84185e121193b6630088709daf0c9c8a68ecd86963b1e3bd882a9d6f10fc35c4eb190e221441df885e9d5301b40348e47203a084c7fa4e198422083c8024ddb83ca35ac15a4dd580da01ac15182f09ba301bc0348e650422416a6e6c26d1a213706136870a8fa71f4c0fc4db186be0f7c1e0492d84f607e2024c0491259101602784049983007c012802b006242f42594a29a2260f5249fc5f31b7d24f61b78424927309c406e92108f3f1074322872d0f3d04fe297813e926f05b407b81269263018c0ba9278925b0394040428b811e18640da828b196e07e2145c28b045308a439e873b0c890a2e145889191221912491c3a900ae176248ec7130f02186a48bc7810f71244e09782f4922302744b0490b90061f442e447fd8a8a0a6409d87fc920b121447bc6950cdd235e31988d691e7012c04148d98b52172246bc3830b91231e0be8d9c91830e146af478b8f161f5a45fc69509c514ce153811705750e8629f855f0a650e461c883a1006522ee31a831b03ae0a2412d48b980aa02a2459c097012a3302454d07f1cda0f84842489d9c8e40a41f0902a907f406c81686192065092670f809b8c2e026c45488b31ba2031400c80290406223412481f311b217ec46b81eb03ae3dcc45980c501860b141a0900c849322a4048809520363b84121901c8137092404d883f0c2e044406380c30126218c09d88b90d5222742be8fb5117608842b38922917702540498fac9173009c00c8517023616846ed489d812e025432e862a8137092404d8617116211bc0488093121a0274499813b1d7121de2a38675113920be063871b817211ea209c1d70b9d092630b80c3017206941ad421f8c5e3c52089c5131ba504462888dd281373e846e8883f013609244608d71117e) (q (ReplayFast.packedGroup 6 0x17c78688a91cb6114c07186e890d73cec0348e6306be3ccc734806b1c2a01b472380cd019201bc45484530bc20f2425c84c31cd508de03481f51e7637ec7998e6907ba033405d886b0b4211ec03481f50446246c6f88fa1046d21ae03481f51e7637ec7998e69037201ac70a80f307ba38bc0b381210972130c43582f30a4908de79d806903ea399c225808f085e06e46fd8e63008a0d7c0358e1501e601b4723805f046e3c3478b8e5b1c4a03740b6928a9bf701a41118eb71bf508de03680691c8e032c02f8023048a1bcc788841d1caa184411b823f013e037472d4e6b9b7a39aa6fdc1b9021e0f7406680bb004a005c23d83ad113621aa6d4c4bb10bd21ae034806b03ea385479d8f1510be39a426185971cd51e6606680bb088211ec25086b883eb07d4039883683eb06e40fa8f3b07c201b43cc9029067641623ccc1b9007207d403a806904460f7401280171d52175c75b83ae83eb36a40fa86e70de61b943cc81b900723cec1f1806904460f7406680cb017601b403580231bf621ac7ba8f851d56168423d842f086e3e1c04f8f831ef6114c2f082710c8a186411f8611046e3de2435c3dd1e760f8c0348223019a02ec43585a11eaf3adc23d486b80d2088c79d83dd10d6166c1689089049b130c42f41f58dca473c37381b900723cec1f1806d00d6017c4168f571fbe3e1481790e1049a059c079908708960d8c0fa86cc9eaf06e403583dd1e760f8c06680bb1efa11ec43284411f023d5c2ad82f31f353e067b581551d553df60348f778446379a7abc1b9105a1b948e78f3b01e63d5c7f08f5d82ea130c0904f57837203cc37291cf0dce00e479d806d00be1f0c1268167076e130c1dd86cd206207d60fa87a09b533cec1f0806d20521bb43a886e50f324714065806f00d2008c454905908a61784138821105224874322823f1b5241327aac811092204527a3c4a70d713cee79d806f00d218fc06480bb21e2069279dc1b9019201bc0108f3b1e8e033405d83dd08f6110c8114f53841e402279dc0c9004201bc0dc8f3b1e8f45bc75f4f3b8176005c051855520453c4604681b50d993b9606480bb0b4206926fdc0bb002e37de051891b88861ae2250c025002e154c7a944198cd212d20dcc3dd00de01a40dc8ee50832128448d8df71e2218fc6fd8e029e230f743d880cd017611ec3538dfb1e1f149c2928e058aae121425a4df7894210640dc806f00da01ac034805f002e088c7328e471c2a398c228817509860d7c4548e5b0bc20f243c88dad192a37c26d6c08904da0374380491b9dca16748118ee50b3a246a419c26d1065246e0dc86b90f63156c06680c900de01ac03480250042199432d8429196245bc27684c30f62246a419c2731ca51286772806f00da02d425088331e763c3c35c48339dca20cc2ce8d849067128405a8ee507ba20cc6d6806f1ba237ec7974dd1817603240d24dad894202d41ee806f10d63f6a419c3dd1bee00f42508ee5037201bc02f818f01be05ac6d68dd100ea42147be86e508aa09ec41987a09b5b05ac06f80cd017611ec037805f1c0a419c7ae8f4708aa084403a86e51b5a1e847ab80891ea93c3e01080170952046a6fbc419094201bc772907b09de0f9c353879f8ed621ec40486a0894312841f081b908a2106477283dd00de01b4034805f1bee05d4261879f205222a482c85e101c208447bb90028f3f0f7477283e1094211bc3cf8e05816a37ee3538fae8f3f02d43cf4df7816a01ac7c08f0f0d4e11bc7d744a1816a3b941ee80cd0176379c23d441987ba009400b8419075e406425083dd1bf512860dc855b00de01ac77283dd004a005c20c83ad094213b433084ab075e175c15d44199dca3c446fb855500d2106435c4df780d2106480c83dd06fe06e40358e0509861e7c6fb4e0580d210640dc901907ba0dfc3cf806908a201ac6fb906d086e11040ba8e051bc201a40368dfd00be382c6ff8dbb241a24e2836c089011e378421e8e04a0cf01b40378f3b04da3d1a827c221217540fe037806b0cd2197427650199dca40642ce902380de01a431f86b8a03306e4802c8610abe21927d9cf331cca0f9483d4f3387c60f7c7314ee59e660f740128021002e3b942aa8553075a3ecc08d9004a00f19f434d4fb38042005c08d806f00d23ecc70183e51e993ece1f183df1c013b9679981b90ab60b441ee80cd017611ec21f8fb31dca401603780691c0e3d641f08f509f673ccc1ee80cd01763ecc23d483188a2017c0ba84c31062400e070821104da1e8465c86e5000601d2799c0691e663ffe11186b89ff71aec35c4f339e6606e27adc0cd0196009465891a900f93cce2ad80cd019201ac034802500421ae4658916f23da3cae03e8e7b8d9e1772450c3dd1dc906e61ee81b911423cac73d8f3307c20f8c7fd8f5b0b26427a7fdcd851cf53fe60da870a9ee309cc90e4f339cf622840dc8f2b1e663d862c98d849e6702d41ee806f21520f9484e8f330d713d7e8b088049eb7009400b84ad1ea715541d64e7b914206e47958e7b1e4243ba79fd24f03f13cd61068dc09e430334064806f00d6199432d84e90af93a0e03485dc9cf70f7403780691d0e3a0c1ef8e7b1e423cce0128017087e12b41d64f2b9142165c2ce8f2180d21af435c4f1189563ce25d7cbaf0a6138262a08f2a9bcf167435c4d85816a) (ReplayFast.packedGroup 6 0x22449c4d0182ea34020adc31902b535de0328dac827f05c409f4d4b88a636da6a3c17f1b7914ee241853a9a3b14fc68e47cd81c61f323e5c0670f9523162a988c499d70724675424d830a09326a2c18522dd34ee0bd812e9a6f03846d54d0f864e4532676c5471aed22d60818cec9033039c45a47bb81b21eea3d8c08b0d56023c6a391271a8a023469d91d91a6e352c331865b1a1d00960a2802f0d5646740688ca9030601f2011c0230d56032c11e8021019245bc8f3806b00d210a420080f700de18fc01280cd19521a7c2258e8300da14ac13687b10d7a15f425c816d00fa48ac91a8819068136560c28140915b18dc45648c980a2232237ec27f0df936162f087d29aff194c29c4d0f8bc217e44394d0988c2132c6844cf9837e080a45fc8bf071933d628584ae99e71d0412b4a5194a200040068cf899d70b4c103492d837e081a48fccdd19b5246633682f09217442403b48a981d2029a3e9ceef0fa5225e0c5857890af0c646bf48119bbe3eda403c8571b963e723cfc55309611e662a289e08e6f1a5434983d68d930e241c28a688b1f06c413c81f681cb0394679456d809606b2288c1c103d512860c28d6c82b715140ad44938b7a00ca1dec36d15f90ede77382111ea5093622f8578846f16fc2118624844b18cc2e441f58cf6169c485869c837317844964015819a02ec035806907ba3cec00a842903ea08941f183e11f163d5c0fa80151e7606e41ee806b044a0f8c1f08f8b00d210a43cc8eaf046e05547b7423780d601a421490f0844b01ac0348e1b077a08941688da91c3908960358069085243ba0fac06b00d2005479d822503ea08dc7728e0e846f0f7406680bb08f60f84035806908521ae40358ee5087e3db20fac225002a3cec12683e1076e08dc0fa806b1e2e10fc756814b1ed10ede1ee80cd017611ea126c1b9002a01ac034824d02aa378a126c015044a08de034806b08520f7406680bb123611ea112c0150b3a07d6035806908521ae2058c5d700bf0a8c15d4015846e3b940dc8f3b016208dc0fa810f07ba033405d8015044a11ec7029106802f155c25a4015837200544168f3b07c202c411b806d00be165c00b8167049a40ec1db86c9102109362bf81b9002a3cec1f0823709de03cc087845109863d7442f88070e1e144442d873710f615b42c786a0802f01b402f8fe91f9205d422884c320063f4200ac0b1046e07d479d81b907ba00541129107021e032405d80690042005c24284b50aae06948b780a31bc908961268524802b08dc0fa80150d4e21ea00ac0b1046e3cec0dc810f07ba01bc0368699002a3ac42918553096a197c0dbc6690bf1005611b84ef0d4220243b588010372043c44d885b0ce220b40798f3b00da01a402f83eb06be01142498679002a14ac6f34015a18606dc00a91191eba33ac36240b1846e13bc0fa837f0d4e21ec48c823703ea1a9c0dc80b102ce03cc1ee80390942149429384b9092204560908707044a0452250c3dd09423612058c3dd004a005c48f8925046e07d4353837f09de02c43cf83ea816308dc0dc8f3b03ea33d444b810f07ba01b43cc88a9100e165c2618fcd1faa3b5407080b0915307d411b86a709de22a267acee5046d22a645491391f7924962fd83b0923f08dc0fa86a706fe13bc79d81b9021e0f7443d8eb110e212e433d869b1006202c3d3879b1152201c42d8861117b15042408498915313bc43288a18a96164244bc0691eb610b2126c24d05e5163e40185410902163a435c1b11e6920de2cb857a8dcf059c0718cb886770afc6c340b181e60cec37291cf19d61b9c112803907ba017c01080b102a23d547e091a51f1920460aa8ef08d9302ec00b846f01450ede0b380df01e60cec108826d0dca48fc8e791c50f860efc1dd8d0e816302240d880b124ee0edc6ca40b18362083c04480d924ee1b948e791c50d9204841dc80b103f1163e3d38498891f123c33742379e76163c0dc80f3046e20447b0883690af05540a48ec2906f0f7479d83e307c202d484f90e10f323cec0dc803907c60f7403690431e1642b4839808906c60cec37286e70d9208947aa90168b1f3cec2c788118ab6130c48f458f8b1e0bcc43d458f87ba3cec11b83e3016a033405d847b0b1e3adc44b458f837208dc79d83e107c603cc036858f19ea40e419d86e5239e3d746758f5e8b1f3cec11b83e30d42202c3cd83dd019a02ec23d81b9016a043c0648799087e204469e857510be130c78581550b1d204603688111e8620da1dec8a1019a0324037806b1fed08de0dc82371e7612fc1de806f00d6217c272855b0b3621aa1dec4bf07ba01bc035885f09ca3c841de87991e2e215a435c92510c9215e0348de4877b217c1ef810f00da01a46a68e4910b6140443d860110e2178473e423783723cec034886b1c6608dc1de83bb089621c442f8e85117a438442d8e790702215c0aa843b1be908de03481b910d620b4719806d1c9e3cec45482bf058a39cc0b3806d00d2393c07980cd0192017c72f826d01c61ba465c87210972130c76e857b019603242bf8236915320b40b3806901e6017c45491ef01c6397a454c06d00d2393c1368e5e90d73cec6e880690b360b441268e86900f226c42f4237900e06720fac06903ea37ec11b870f22321e444358e2f105a01a40358e1502ce3cec0368e4700de)))) (q (q (ReplayFast.packedGroup 6 0x28c270cd1d11c7638647fa5067a0da419a8fdc3251b8947e634a8e7ca3ef0a941538032a3cf0aa48f351ed85aa19ba8f5c0d107a947a626a84c90cdd475e62b8c06a3a3475c8e851e7855600ca8f1c45b08f5290e193832f148547764df84ff13890a2e13d828aa007019480151db8a9216425a1cb8f065e2d0a629c56118ed27be62989ee98df14cc15d82a50065126624c88bd08fe31ba8ebc213041a391a8eac323062a3852846c695091a0aac3374c5b8d86316c360506f857a0aec15182fe9fbf07941334c5b8c8e0c94593855f16492c8e1928b2296bb41bc5ae4b798d022de25c9c5011725315683c905f068e3f7a4f7cc550ace316a3ecc7d913f2159c4f74dad9b5a42328e8d01d1c32396a528c06714a147365c0832f16692cbe1938325165d47263ab8826a38703fc080866ea2cb19e48b251b9853246de0f99136a36304142744ca3954e07cc65151af8ae204ac27651ad864a1e1a8d4c1e50bb1469e4d689a909e626ba8d1c6790ce6368c24a8dd0a31f463c4f54c5792d614044b34c1593d214044e549df8a02277a5edcbdb0a0213d460a4bdb981a13ec62b4bc9979213ec5ed519b870a1d1a8cbc4810a8242ba8c7c9cd09e627da8c5c4e919a2138a8c3c5a911ad461605f80bd067d45e61b683d6986f105461b4f258cf23c928b9c55b1a1d45b60e9916aa2a70e248a95131a262404a857d0af0e3945ae17f82b4a2cb1a0c3428b64a2c33b1c3615159818215f28abd1570a82150c618515798c2153461f5153870a3002238c3830825118e238846301a9432e30186f8922f245c865515189f227c28a4c4ff13c9408e2a19022a28b1a4433784938b76124a89fcfe900652bfe2b38afea27719fc7b05125872612d2891c05b075e445e01881ea9e4b18b40eb8f249ec316a43168f609cd719e47354f91a4ca3e44413510d896a0dfc2e750878636421a885c62d1e491ede27c87b69a7b142c69e510780b6208a882c7410ee5434e24585bb1f5d1b7e36f86a095f718d43168afa9e4b1a6c8698f24a20713d44f750fd864e0d2a3ebc5671a1d1e163c287d6a1eb143469e4d759aea1b12876c5a70ff543ae33a89e4816f157c05b47d98abe15844f6461d8b5218723a3d10f11b1096612c87470fb13e060f985e4989713f47c04af195e2312a56bcad703ae297a86dc4e709d211842bc508da11a26fa86cc55b1ebd427684e89c48f6f19f43db4eab8a82120415d85d9021e3aaa86bc0d108f5431e24590dc9e773cec35a50c588be08aa85cc48b0cdd42de17c915ca15f1ecc29a509d89e627ba846c4f713bd422e1c084fd229222f2843c2891dad421684286370c5e2bea842cc2f0c622ba2841c01d00620eb26c6c5b11b1937662408dd8a0ff13fc28089c496b719fc33d8b5aa0f7449c271506f96e613f45a54c7f871a43aa610c5470a82323260bc28906952d665ac85011691301e50489cd09fa27aa428c01510a1300e6038c17180641ba603cc0718fe3082839c53f18c1301e62a8c6709f6301a63fc4f50a02304a610cc2109e631fa837cc5909ee303a836c4f90a062702833c9c509f627ba826c0c10ae940ee2a4853f13a53b7676e8446a0471c743d990ca98a3444c061857896332c64317863115ed2c6658c863718a13b3676686c2a033159c7b9500986de10aa761c55f1d853fde5b6832717d13fa634985bd0cdd3f562b3855f18fd3f462a5854519193f26334865f040217e263cc56718f13f06257837f1b453ef61b78fb780b20eba7cbc6711f2d3ebe348866e8b0f1c648ab45838aa2152c6234581864e160c2c385811aff454c1a64583864e42fc6bf88010b064542620c54b18813e762a5855117a131062a88c408fcf1f9c3d285e49f37016c02b84b49f1b0a2486f47e58c72186c3f28da69f1715142a58c5a9f0f44ec3504da38c5a368c46c4f838c6a1c8a7c0c38511b21e563ca87d69dcf3b9c34d4f7d898632e27bdc45704553de631983891ad13d6e22b8f5a9edf016c1d84f6d8c721a043604f698712357a7b0c1d721a93d6e237822a9eaf15343894f558b4e19ec86a4f538d260bc279dc77b054135a633a8d6882c302640b0478b886a1e2c46c4f358cf61a72799c05301512bc63168af08c3716bc31c861a9897312c31a863315e9312e589863718952bc6318862f15e13c8686882589e2f176430483ac916f005445b4c298a9e152c2a88c289e2b014c0514f1183321fda786c32706993c2e07480a29de3443c2e5491d8b5218b448e4eef89f6271a45fc8bf09c93b9e40187b5216d3b960cc8a029dbb115c6544ed58a06271a63ec56718f91f263e4858a9d8715846384eb1864638526bfc3271c290c463b183109a83122c019435186a21a6a323c685064e1b0a30fcd410c8e192430f89170a71350638e8d410f6635fa757c4ff0a02307a756c6690cba138a755c37f09393aa60cc81609d0708342f24c538abe15846294c0389f2140c6014e7d891a19ba63dc56718f5354624681291aa13296652855f193139ae8b0869a8c4316bc31c86209cc715842c54e1d8332385669290be9bf7079c2ec4de3a4f620126efc17901a937463918d609b9716a46dec67921a936a63398da89b6f071c13f823c982f13f427f84f1182d36b627e84f1138136ae27c89de8ebf0cbc442875f0d8536a631685a91a81360e3428d829273) (ReplayFast.packedGroup 6 0x23f62a5854511fa11bc4944ec58aae0e8c92f4ebf873a33d2132c091012a099271cc5150f3d2476339891c9c273c9c76481511f250cf606280c3067914d624185349bdb05447624de99d7e3c72121cded048637a41208dee8487090c1238e389b27364c7095341812e02543154e53890a14242744e3789560ec26f6cded1c6e092c729533f8cc20ad220cc55707461064699533d8c5e15443914bb58a8a152c5da4be38a9615145f14cad812a025c6564dfb875237ea99dc5b703be34ca645c54b0a8a322a8b0c32522c248123ddc31f0a961c8a37ac6f50f754ce607580f4a66f03cc0ba8120a66b140c544533381e6048a998c5e705964cbe37087e0a65b46d43d7413d827a08e2995c4411a0d4ca60b99222a64f169c77f47478c5a1d1a692c67f1a494c9634982f49f031a1c7c05323a17608741305321862a437a8d8d1b123154c7e141917f0406072415a531d83ae3fca98dc4cb0df12f2e18b8bca9abf357c6944881803a220298cc05101514c5e15282b4a62b155c1d184aea3f347e40195313865e19fc6ebd29d1bae2012988c17519714a760f9929c9c2f018470b502584c248da139c27704e609ac8124e1780c6019c70b4e0f82da059470752bfa5f6084c95f530fa42e0dbc03e530d9136154c284930b80b212ba7cac32f05320c2a7b1c4831ec53ae62dc86269d673acc7ca8eb899eb121467a4eb382aa3ae25c5c15502923aca59fcb8b065e2cfa6c2c4531b094c2622c83d89f33155c25b4f318cea153c3914ecf831215f275ecebd02a205247674ebd9d7a05547cc4f1d9e3a3a7a789cf131d253c7e7518f1f02963cc2791cf1b02963cb278ecf2f02963c72789cf1302963c8a75ccecb02923ae27cac1511f294bee01d92faa60f0844395530580560eba981c0f702414c060b48e6aa5ff0dcc1d752bfa57e0a3a97ec5ed0cdd4bee1098074a5f3009420052f7897e141297ac3ed07794bce01b8076968f19fc33e8b46a5e302744bc52eb80364baa977c29906194bb60c48132a5d700bc1d752e9a0560b1483b4ce581da3392973c18921c9071e0e3827f04054b9607d927d02594b8e05f90f2a08b040c82252e188ba0dd416452df844e4b7615182f700ae0ada96dcd1107864b6600680130e154b5e2b08199135d4b560c381329db3038476c80789ac715746b14f9189f23e4236fc47f09ea1b7a969c67b0c721b02968c45f08493c3618e8f0ca59f19b433084e6a59b25c427f896aa5972efc1978b6ea593115c31252c7864207b417652c5891a13a295ec2f722b94aee18c8722a57319c418c85511ba14ade17b8cd4a0f71b1c83d51c180b63bb23b1c7630a6905e60bc809301de47020f8c06103e14ad62f98576a56705d425e9222a56311446d852af812a09fc06a423988960d8c1e041cf847208d40e78624903f05d440f52ad81d2115c21d80a3003e1092955c5b30c4d1e4e3d38792a553038403c52a78bc607f2952cec724094a8e2a48722a543104431248ef802a23ba94fc13b1a7d4a7614c82cca537219494cc56110bd4a5e39c830aa523443c11247c98a8e13fc3e4528fa056130c818528980da01ac335865d05e14a1e2a78d229ccb391c2f08e648b1f0a6419182cc826f06c409b858e8c3b18b430e4f8b8a9e3e2a46cc62d11b14a0607d8d3aa4ff449c03e51ef80c647ba67ec16919f93ff60318ffca4ef059c911472b8e561bac93ac075000a07e27c1c6731f0549be3398722a4db150c36a526b80b244cc08d526980960202933c05907593abe0e985ce9a4b349434e4c658332152c2c54c0d9d5e30342818c64a4c7157c8a652618c4e1bf42fc525f8122025c223525d825213a490384e6a4b304a417851f9a3ce47e292bc2db0cdd21a6434850310a94956335865d05dd494e2ad85a2a4a3062c19e4b5d88ae11ea5a2cb4516b93f56041822298a73f546298c8ca497409c1078e60a49308ac03e4f178b6e3c5a923d0710af142e634a90b8a45f0a8c6c74bcb844209525e4cbc909ea14045e546d38bba1b4c20b509f9ef601f282ac397090e12d2828c6370c622e92825c6510d892f5e31b863117ad39f63488e7ca01741548285001a13e424277ac6670d713bb604b922e9db73b6c8258ef5048e402a76dcedb0482092c7764edb9db6090c8005243864e0c94558523b864a0c3291bc5dd00fa2ebc23550a188b615ea84fd09f0d7e428291ac1f317cd435e0278082a0e302f486b5045830204ba510d0571df2092c80646d394421b4c1218530998f02fc6634c8583e6411261bcc77186e3212820d0411d0a0844838523185660d6a917c36f006548b61b7922988ae1092913c42b0b6a0dbc2ec4f17803a00c478b522381e6048290fc99f09fe266290ec26106b2486e140823c975f1aac4438baea42f32c403e521586f61092909c2f105da061c0974b598cd217625a2cb590a062d12907c8f7218f47e48634c178636305a5bcc6c5229a2de282fce6920be08448175159817a4562296c7390ff614b4186520b85060812903c46107a9415682a86bf20a5481618a83250699480e18a888491ef0a8c47b520192b618e44ae51ff8ce230543188dd09693149c2724b45968a2d2427f8b4aa3fb2a3427e8aa696871a4c8f3866e965f2cbc5a151fb864a2c728e8c03900ed41b631b825a9c7719d48fd4a4386da28a2518ca43255e)) (q (ReplayFast.packedGroup 6 0x8b60fe8e9b045a3a6416c91a0845b115c0818e8d12163a4c016823d1d423a9c224808b024a0194380807f24f21cb43088d31045a14bc75284611d3e1784322422d889200bc00d8421083e0d8c1b0842f1d3e46ec74e41fd8042009c0048ea703fa035c06a845b26bd07f675381031d1a05bc4858e9300ca022c0928ce1045a44b493c92110bc6483466984b926c23a7c2f091dd1a960f2474e83dd00260d9c1b281fd058e0b0486b8e990cb2378440083e30d363a8c3538a1099a74d7c896802f19a63a7c976890b1d2617840818e8d011604940b782bf24434ea4382512d820a040c22a8453089e3a9474f8ea1225a4b82116c009045a1a443498132845b3a9c0818e8d02de242c7498065020e0414092802f005a338c33785b9047a3a540da8307244208b430c8ea10d8e4d7a910c08b024a48849458453089e3a7c8938ea092170ca448545f78bea17dc33753b599c6002409992fd8d224bf29d9c02d0409242e0168202824b242c134802d0406242c753827d02494ec6004812e9fd30fd457e4fc985523f247f453af81e245bc6cb53ad88a617841e152a984224aa29d5ce9327534dc474b53a5807a0d7c22983df0bb60f0c3c886ef1d2e038403b474981be01da374cdc91d2509e6076808484ef17cc74941818aee3a72004c00904ee3782004c0091d2601940b181811d3605f40c3818303163a3c7458e8d1b2e3a9406f808b04f21d2474f93a10dd244643e184b9077a3a5c74e826d04224d2601e91de8dd3060474d818b1d4a060c0be8e8f01be4e84746808b00123a4c032816326921ba29d0c4551d4d4d26004890b9d2609b474b474983023a6c0c18e8d0116062c75281871d160024749816308a2130c8018e9684f30f741ff83f51d3a3a7c01e890b1eb9060674b93a11d1605ec74780df03023a3404581891d4a0024749821100123a4c13c806502c61f3475393490e914e860048e9327424e8e1088e96a743002474981631b9a4e7e0708e96a6f3073411e4cd981c60384747874b1bc11fd613882948393038497d400980120ca40e4400984ee4e840044125a6ee3a6a008c5f304090026745801102c6033c6f087f501be00247518cd9024a4464375807b00ea0f8c01d8e9f127e3a423face8f02fa3a6c0bf93951d4900267538de101be058c9d293a10012000400191ef04e23a5a004c0112742037c0b187f500ea00246e347f580c200440b180df27421fd48ef8e8d04fa060c74d4cd99bc200440678ea3097a12fc7528e9f030a05fc7468e8f01be24fc9d087f500763a42008c01104ef02f466c414788a63a9a008c0cf1bc200446df939c80233a9c9d48ea70be63a7c2298de104ee0044752818b02fe051a13bcde1019e4e7a0a3c1471d1d004674f84c31d4e176c0b182bf024a1c3c3c893a3079201cc006801123de09f413b93791d354ea674581871d3606249af53a78aa612d29d2c45308aa113c74f8ea51d420fcc98d53a389860f1a9d0c2bf0393033c0e48202a73f33e49ce41479bc2051c9cece912737084c74b41479bc2037c74d80cf037e24fc74f8ea704fa114c0a38e8d030a4d7a9ccc1c7011a3a520a3c0f70116058c0678146a72f0afc1015379a6f23a529cac6bf1d4d4e4e75380d3019e1afc093c57d1d49003e0b98063058a049c9089241249e003c0fe41278012002c0935391811a06d44358dc11d22084407a8de0a71f3a9c229844f1d3e3a8475c91268517113c145538d84be09041098a1aa7170d1c93c81bb057e0b743888e8b1d1a47bc078916ea6c7059c0b482e59d160b9474d426b84d609041484d95825a3a2a09ac4b9098604d2170cd9503160a041a08ce31b921a4c17085f50cdd438e9b190e2a713003c0fc538787c6165c751426f82d209bc3d04d9186e236429c2c06d19c64bec03a8e91006a06fc01e803306e23a729c1c17327033a6416e8e8aa6ff0624097537d84e23a9a09ac1351d1507260df81c905751d2e0758cd886530b7474c42938c3209ac0468d8b048248843a5928b06520a4a9bdccf91d2108a613b8228a6f3071c9bbc2d71d313fe60468ff8a6eb361c746537382c605ac0b38ea51d16116c2cb84cf0af54dc610682111d221bdc6f0536f8bc2114c906924f0786004c0dc536d886e40229b5c4371d391c2e3088644835f09b4032870b232606bc0da823f0dfe3a522efc5df1d154da68d08e98a6cf084c7485365830e04cc09684cf00363a8c1f1880f1bc146869b28e8f060a040c746816f23423a6a9b2c165116a3a329b1c01f101d4d8626f935f8d7e3a928eec5e106be114c1e446e38dc613b2603cc0720ff477483f850313c54d7615a915d26b7015c08d535992e64d5e31b89d69d6718cc4b44e239d66388a59fcb3f167a0cbc5c44b3f864e0c945944b2b967e0c9c1928b2aa6ab1344263866ea487490c559832f15854d4e59d832f170d4d462d385e6a69f479c6a7534d82564d2e34a84e6a69311543d04ffd99723ff49a3c01107814d162cf87e2a68706148ce4d159a2a25f292fc325064e2c9a8fdc9570332252a8a1c20505e9408e24b83df137d3e4e19391fa9177055c45d4f278c662b826b9cd73117923c62af88f09e3f153c2a88c2c9e3b18bc8114ec9890a3eba75ac47f09ea126a494d0bf228642ea46ec221012e024404a8093013a3bac75a841502762372403c8071e3d) (q (ReplayFast.packedGroup 6 0xa0474b8e9526e23dc439787911b76477475090e11d39048e0998ea5015a3a7c0938e8b001212e425f8ea30246082c0698836824702b474f81271d1612fc75184b902663a9401080270246059c7478d0301a6351a091c16f1d2602b474f82c31d36048c1408e971d2a3a9c04681b50bc24dc46e04123897206040938e8b02de3a4c14a82bf05863a6c0568e9f097e3a8c0dd81231d2e21ac10881ae824705bc74981231d1a049c7458063024a00b47fc8e950dfe361c11f8343232a3a5a14ac4b905290b0e0938e8b097205bc74982c5052b0a5475341af835e3a4214ac29502de3a4c0568e9f024a1784910818182663a9401080270012023c750845f03010a560998ea50012034c2be416f82de0a541418e9b02463a34085810919c64bf49c9416f82663a9414a827f1d2a02340928e9719b2049c74582831d3605cc06980f1005a00243df816e852b048c746810b005e006c0108027005a338c10182050bda2d0a13bc45f21f5082e01080270012035c1614133805a09dc749829505064e5c13b8e93052a0a0c0938e8b02ea02b474f84c302463a340858109024a03c40168ce3103e1c3c3c8813324820234047800d1d2a3a841e485db1b6e082c31182e70cdd04ce01681330bb6081214ad3951d3509de74b8ea719b2049c7458175015a3a7c261812503fb17849b881b8837b06e40ddc5e11d4d06e668892d9079106be2078de08247048c7534181a2b20352091c2c1015a3a7c22981231d26049c745816d0116018c09292790bc63a5c9b881810372378400291de826702b474f81271d1603c401080270012035c06a845b08ae3a946808ea082470b0409181bb005a06f413f82831d2a3a6c74b8133035d06f609193b2837702b409fc1471d3d048e016812305064ddc101412385823a5c0938e8b0bb63a6c75385ed024602b474f845302da049404580f1248212e49c9802d035e3a5409f8235047e02b474f8453024e3a2c0b6808b00c6049419291f0827f02b474f81271d16022c0b680f1024a490425f8ea309863a940319279037633f409f8330835f02b474f81271d16022c0b680f1024a490425f8ea309863a94031927903760c1c3888cfd027f0d0c1808e8e824702b474f8ea708a6049c745816d0116018c09280f1005e00b400482bf1d2e336410181c725161c040698e95237e1e44183862719523a841b1813f07921efc75240ad84ee37840fe85db02460afc0938e8b024a00bc67182c71d260b1474d8e99015a02ac0ba816702da3a947478e8d08c20d4c084810b1b0e3a5474b81b5042207e48e286e5037a01ea056c2c71d263a5c0928cd9015a07f42ed82771bc208447fc8e95024e3a2c09182c51d360afc0d7829501160d0c9ba429599b206bc14a800b1e7e1d32163c5f303f909de1fd801b010502b613b80ad1d3509de0fe8123057e049c74582c51d26071c9c740ad815a378422481fd0042002407681219b3a4e3a056c0ad03fa17cc9d18e92815b0b1c05680b3089207f42ed81271d160494078802f00f60f741e984b9024244643958276858f00bc22480f10166049c74586e5239e048425c83f507a508b674d8d9d1d2907f6017817188b20b1a091c45900360fd409180831bc1048e74b8cd9005e0fd41ea85db07a604940919119260e09da091c1271d1603c425c812282df4904099c2bf040d049e7538e97024e3a4c74c8105020e00b416e93b5040d049e9b88cd902de049c06981031d1a022c092802f02e23a9422a81331bc2060474f81fd0bb60fec1ea41fd8e963a3c0328cd924f21d447fc8e9505021f3474d418199b2178443586f71d2104ce0b7806502063a3404581252422483493c85e30012060474f85e103721c1400982bf079212e4099418182de040c746808b024a049c0698107020a00bc6718181037b0f743ea4181837a07c42ed803d030105c6017817108a63a7c26f8fe882e3019466c816f024e040c746808b020e0414092802f24f21d442f181711d3607f46f0874b0f9a3a3a0fec16f00ca040c746808b024a484409380d3005e00240fe8e9f0bc24dbc38283e3057e206c75141fd89be0b241e985db07ba06f20b8c0d305023a540da81b903fa3a7a0b7c12701a6040c7468107020a049401780ab02e205940b78ea51d1e3a6c3a582831d4e378474b8e93042207f474f8d8507c63a8c2678ece83fb338c26f91150591049e0138021001208b406a8cd303fa3a7c75380270042002411680d5005e049c22a8ea509be11dc57e412782063a340b2822d03fa3a7c01781270bb60b1e1fa83d4824f242c749806502063a340458125004e0084004822d01aa035c93c872d024e3a84753802f0e1632a20fecea7058e009c0108009045a035406b81fd1d36242c74981031d1a022c09285e108a603bc747816506cd049e00481fd1d36049c0948340824f196474f8ea7089e0b1c0138021001208b406a80d703fa3a6c4858e9302063a34092802f0592176c21081268cb33a9c4858e930bc20b1c0138021001208b406a80d703fa3a6c4858e9302063a34092844b08423a9432c816519a703bc747465981161c1496d82bf26c91086045817106cf1c1415f8340858f242c9d5422d92163a4c9d482c1045a3a54224890b1d26040c746812508b2116c74f8ea71d4a17840b88ff885830b049cf8de085831d2c74780e31d2d) (ReplayFast.packedGroup 6 0x3a5c01a8e9304da0b0c25c86cb1bc20f8c75181bb099e00347524079815a002409686cb1bc23a5c01a8e9304220b0c25c800701ae02ec05c80ad19c61a540908ea509b2133c75183e3037201e4748803d026a070c6c88e9c824309b43658de10422001c228812102d6334a090c00701ae06f201ac0ad00120ca4096400d88a246d400380d70d96378403083c9001a03bc16087a0801f0db41e94007800e3a7c3658de11d2e00d4749821119b206042ed90e91d3a00f400787db0f39003e09180071d3e11640c085db07aa0d74984800f1d423a9c004806f02ee04946ce8e950c320484671841d085e236c0f88ea502d643c474741f189be166c7cf4181801e3a8475380071d3e1164004806f02ee04946ce8e950c3200d474981211d2e09b43658de1042232dc7b84177801e3a8404780071d3e1164090806f1d2e00d4749826d0d9637841088cd9001206047fc81770459060674b80351d2609b466c800f1d42023c3658de100c204840038e9f0422176c87493491d3905de0908e97006a3a4c13686cb1bc2084466c80ad00121c1415f82e6824b3a6c22c800902e605dc0b48e8b1d4a3a3c26f859b0af5048e00381f0801f001c74f8123000e3a7c2ed83f5024a3a6c0038e9f0df2048474b8cd9006a3a4c13684b9001e3a2c26d837508b2338c3ea8135815a002409682d51d3104960038e9f06ea1164090806f0d96378474b80351d26084466c80091b3a3a541fa8fe90766176c1698f7127223a748e2803d0dca4aa41f28ea309a64c6c74581751d4904860038e9f02423a9c2278ea102470fd41d941218012001c74f806f08923a5c01a8e9304da33643658de10422048c0c081211d35048e0038e9f015a002409784df27423a92003c0ad0012001c0598124800f02b40048007057e365409a800702463a6c3658de11d2e00d4749821104da06ec66c87d3001205d40b38ea51d1e3a649c38f64800f00d474981bb0d96378474b821104da07ec8e286e50e5e1e4409a8cd90fa60f8c75180ad001201d4003937307923a3c25c812f1d1605d475281fd88b6351a09ac0ad001204960928cbb03fa112c2288ea1026a3a920fece97006a3a4c1368cd903fa3a9a09ac45b0d96378409a83dd07c24e1c9b5847a826b3a5c01a8e9304da1b2c6f0821119b2361475341259d4e1b2c6f08e97006a3a4c745826d042233640048d8508a607f41f184b909863a8c75285972141048e0b982e4806b04d413f8e951d4e3a5c66c86cb1bc200d41ee81231d223a641fa840907fe3a7c7518e9d274a04920f8c3f51d3d048e01d821300f21bb43a8826a806b04d413f8e951d4e3a5c67180351d3e17cc3848cdb07660de4750862b0c32048c49690b919d63a62091ce950d963784748825f0426090201ac035024643847504123826a09fc74a8ea7006a048c22982831d363a5c66c86cb1bc201840f882931d2107c62eb892d216e183a01ac6cb1bc23a741f08123026a09fc74a8e97006a24b49c68e90806b1b2c6f08e9d07c200f409181351d4e114c13f8e95011a0a0c74d826901a63a5c01a8e8f03e2084c7488e99024a1a9c2d08f0f08f507c666c86cb1bc24e0c0f84123826a3a9c229827f1d2a02341418e9b04d203140368e9719b21b2c6f085db0be217b40ff82751d420b4c74e803d06be0f840918d0485a73ae49b642759d4e3a5404686cb1bc2104430c83630c56048c53983e11d3a09d4748825f048309045154275815a338c0b88e988247176c2298cd90d96378403080ad0012338c1098e911d3205c474e83e1274a0f0c751920d024648440b98e8a82e30ab46c8413580da3a5c66c86cb1bc201840048ce323a63a8404781711d3e04d4225836304263a4474c8ea71b7e462467c82dd05a60b7c13885db0bda3a6c745866f02e6484490683c307921f2c1ee83e307c212e47528ea31d3a4e1c3538f2882e301b4004845901aa00ac2f98170826b01b40048411026a3a9422d92af01aa3a5475386190c52227a09ace97015a0024753827504e20d8c225808f19b21b2c6f08061015a0024908920d06021f2c09a83c8860309c466c86cb1bc2018468586e50bb636fc97d8e9084eb09d40ba8d9485cf0b146ca42e5857e4da474542c9a2c6081209ad38102690b1e1389210858702b49d842c182d63a3a13ac17502ee0b9201ace9704ea0874046936301be0afc0368061015a002410582131d323a449c581bf08920b0401a807705863a7402d82c6806b112403680ad006a00f474e82c79dda4ad4750844b1d3d0b061a382c085870f741f083e527423a7c7518ea50be63622160c0ad00121b943b38711052b45bc746420ba6c60afc74b8cd9015a00249bb820b1d320b7416f82d31d164e149d78dc684173a6c74a80931d1a0c1c44641b98076035c9cd8078835f084466c923f00f5060674581730bbd04962298ea304e233641f181251d2a02340c08e9326e236120c0cea307c646244968e9b05ba3a2c25f81731ff904961388cd9024a37249b88e9282df0fd41d98cdb06f21892099c3e307ca3a7c8748e9c824f16cc2ec412587c636143744123825e04b426484d523d902b60568e9f028e3a9c74b80ad1d3e05bc74985e102663a940c0820b0246049c74581250042009c9b881b902ce340c7474181824605bc74980ad1d3e049c745812505823a9c2f0800f1d36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4240a244c58906159c2624cf9865e4992671c32f22991f6e31987da979718c45e54ce18a863d8a66cc67b26a129ce1f98a728fcf154c3f34cd384ba453a665c55722491b4e8de86d2997703649794cb789764ac2654c40b11e531fe3558bba98e712149864c4b81d24caa610c2a3218d306631691a296f3457c5bc4c118a8e312a604c54721150a2e032828a966f0c5491d4b058d2a46ba386c70d231d2b462a08dd894e711643824a6b9822158460c4a2b81ce341a4efc05722a924fe0b69302887b01541b7843d075d24660c18d9c9217197c48c489f86da46ea446c199137122262a4838909fe357a3c2c785216521ae3ab82cc906f15843df46898d120efc2d381f30bcd207e343929c903749cc803414d9a7e05346b147bf83321efa0e8c20103a11fd632a82cc8fcf145c25847dd8a8a04ec85747db8a9a3da23e9c3cd0d22121427147cd8ce23742364c6c91add1f2e33985a70c66443c46b47c3a52648123dfcd0f1d8e3c323b3c16b26011d2e18f809d0aa2434412d472f8ce619d4604472ba42a19ba390c5b90b7a08f238fc1e520dd1c4631b87ba8e1b1c3427d89de8e1b26fc27a89c08e1736b484e89e28e1302346b347058b421f8a374c0591c6d1b2663f85a28cb316c47d7462389d203ec8c545e385de0bc414182c88bbf0be466a45af85fa166615a857b8cc21aa22b7c66509e3128c35c44df8cda121c24490dd024e129415d445f8b4e06f2210c2a3241d0fee8a582cc878b0a643fd43c38f4a3e021dec2fd02250e962d2862686cf13e4803433b864a4992198c2b305e10ca6316919a85cb0c7c18c8ad08303117c0c04003889e000a16ac2d505ca29f2183ccdd07a50c0600e802d02350b9e05f8cca85cb29ac16a838114e10b8602c8cb285ab1b2453542d381ce029a163c4510b0a12ec1e0932d0a090b0e1fa88da858304046a042958ade11642724293a53a4cbc7c0427f854648bc89f42779a4e46a213ac3191a5e056a135c0511e15097e073824180a2028a090c1211ad60aea116cb23166d08ae31b86331609082e61f8637161507fe0188237047507ee0fd81ff1c5a083c7e141ff8426083471541fb9f7e38a41088fba83f300b400d81ea83ef013404141f18632348a0dec389044906ee1d2801683734b7495b41af85460ad46a781e3025200ca0cec2f706ad06061b78ca882ef115c21d822a82e731cc2b08c88828f051c50489eb09e227da0a3c1472206278a0a3c4ff1b5504fe4e789d509fe277209ac61b0b5e1f9a099c0cf040904967438e890d7e39ca009c06d0025048e242931482430e5c1d484ad18dd047e18f8637013a154479040af864e305a03dc2bb06fe3aba03cc31b1f0501d60f18119057500ee610907318cd00d607480a0801b19d48cb400b8cd6197417640099c4e3ea41078fa2800f038c16340059a2a0c9c197899280070d846cf400180024df474b4001800e000c077800080073a5c3658de104220014749400180021b2c003800b1d423a3c0a38e9f001a3a2c6f080091d26000c37291cf238a11dc37c83b30972176c9c487c28017113c75340039d1e0024749800d1d161b2c6f080071d2e00040a38e9f01ae01d408f83f500063a7487483bd0bb612e498391190f8500260048007017e4dec3658de11d2e001c06b92fb0dda1d4474b8009000e035c75387f50f9a0d0c8c28e9a800b3a5c00086cb1bc200149b3400980020afc0048e93001a3a2c00386cb1bc203bc74787c11d2d002615f80b3001a3a2c00380d70d9637840028e9101de3a3c74b821300f247941058d970ea23a9c0038e9701de3a3c0a38e9f08aa1f3475282e11d35001600380bf127e04fa000c00b00023a4c00293770d9637848bf939c800b02bc0008e9300120034745800701ae1b2c6f0806123be000c01d91ef1d220afc0904001a752001c06b8e97006a0d0c3ee93a9000e035c3658de100ea02bc0008004806b4ea4005800d1d16001c01a807b000902be003800d1d1601ee0b38cd2800b3a5c9d4800d1d16001c06b80c10d96378403087a12422477c80186e5249e001425c807b03f20f741df85db07b23a7a01ac00d1d16001c06b86cb1bc2023404580af1d2a3a3419d918c80173a5c01a86cb1bc2002c109821102463a440df8e928017001c06b86cb1bc200347458e9b02e6002c6e68e92801700d43658de1001600ec7488121837e001c05f8202801700347458e9b02e61b2c6f08061000e035c00591de823f1b2c6f0803d0241002e01a8e9b001a3a2c00380bf011a00040058e95023e3a440e0812302421b948e2812519f23a4a092c2c503ed048e00380bf0d96378410882031d25048600380d70d9601d46f0411f806a00347458e9b0d963784109811f1d260b14444411fa73200d601a8e9a815b166413b4079823e442497d4035806a00260458e8d015a00248b74035857e00347458173000e035c3658de100c248448f9800d1d1602b4004870d0529004e0df8d90801b0b0c0068e9f09a63a8c74b80351d2609b43658de10422001c06b8079002604cc39085db0e5501e63658de11d2e00d474981af0e3e004e161800d1d3e137c75284d31d463a5c00380d701de3a3c0b58585033a3a641a183471d360b648c2400d9d2e00d4749826d0d96378410882c3097201e437291b5238a00340dd81f900260f12006c0790dca) (ReplayFast.packedGroup 6 0x1054241813b062214e2607c54b1d15206e27c881a8f6f04ec3db4917922e087a5fcc485116d2fde2a2855117ed2f262a8854b17f12d0e25a81950912121c0f181dd00652b4e18e831916f929468f5836a93bf0c0415d4015802a3a42491c0151791246600a8e9a9217005474748f5802a3732478c01513bd23be00a8e28918f00546b344df802a137a45cc015123109de00a8276835f00540d742c1802a0b02249c015092522de00a914482430054090427f802a09fa449c0151b2105c600a8170911f00548e04889802a2d0a43dc0151a4d05e600a817890e300547764865802a3082210c0150841218600a91f688c70054231485f802a31ba42dc01523cd0e4600a839090a30054463484b802a3672423c0151a35210600a8d029063005486e40d5802a0352019c015006520b600a90bc9037157440d47db863a0c7c56947c9a52e200a3e0c6351e4d1e5616c92d4844b15341c480bb0c9a193c3ca82248f7f1f6c69445478c6a18b4572450f8b72498224dc67f1d150e4e1d4892309690da605488b900a6049a1b3cc0f22a63092168c06d0cdd04460cc89c480db00541b4402387261d6a010c0fb025d0056010802305fa008c1b3806d002a04444774015802a0b42179ce490bc239da168c02305e62194478806d804637541b3802305a201b428d8ea30046044c94d406d8046044c302806d112640ba1b3c85106ce2194011856105e50d9e011851b06cd0b4624d84ef00460bcc2ad82d12535126e010802305fa13bc1b3c0230d52198415b83670aa63ce2066c27b1c6d03262a9852280d718cc936402390a221ec011847510ca19f427c84b906ce14f4287402390f6008c23a806b019a032442f857905a213bc24d406b88ea4012011c021004601b403582f712164a2447b885f10f601ac01082f700da0bac19084751f2221920cac1950575143e94c913c8937211c6c18840835306a415d436780461ae21a7c6790aa23a2a0d5c11b057506a6336879e83371dec60b406f85ea19b4274402190a21834010885100de01b443d82ff100a200486181a922be156c0cd885f0d2a0b4481f850f0bf221944308d2d10e106a64258325108d066e43d88051002430c8af856710c1065633684b48197083472740ab815601da05dc633111101a631985a72521008642884750042216c428884b004601bc035886500d2142c24282d11f6223dc2ad87bf108101a6447887b10ca217c1b3880b0f3613e433e884b0332032c6324021911e21ec428884b00da01ac05d802106420bac193884080432194064806d00d601a4010819b10be13d480381951006203439c87a70ef60c742a7884722de0d2c75a81491c4a34bc7d387c11ecd066e28788b6832b13d4803880d0ef60d3418a8846817702ec035806d05d60c84944890b004623dc7c8885e8197212c037806d00d601a40d48f6b1fb63f14717831d10620d4205dc0cb11ea13fc2bf884b019202ec037806d00d601a441681ab10823dac7ed8fc51c5e19fc85f82c50f92203422881750ef6400c1a740cb91ea13fc425819b032a210485f880310021e9c86187530196211c18a8dba819721042a3885107ba212c06580c900de01a424d8657067e343c3238563064e44dc730827b14a241da47ac4ff0afe124444780cb019201ac25c88410a423e1419b88f500de01b497482c5097e40ba47ac06b1d4a3dfc25f9078916f4364168488f9baa212c06580c90c1a0cfc45b8601064e005403688f51b02223a752c06f00da01ac75248b78c1a22da752d2e91f113a8e28d82f29d43151495d4e9f8a96348a6efc28119f92ac618f8ab09baf0c8c6eb4be18c3241725e4c0931bbd013602681f689e72f245f084f317b93a76044808f1d810f1e22983c69d371a542748fb10cca19b4747404d837e180c0264e998ce619d46354e97811a02240478eea9d2b1454749c553096d3a4685e84b49d1f42e48fc400d863200321bdc37b245d1fde193831d0fed013602692e3040938862228d069c1f0efc6f44e0d9c1e38840b38e0c9d1b170411986269d1719c494244bd897a24fa616c18319dd2ff65fe8c2d070a312271bc0d91b0936566ca90fe9c5b0c7c5634e29a3ce495a713d15d0671385683389cc9bc3037c06c8ed09bbb377462686371629377631a863315ed1e4e27991350f260f9a46bc5a711ad376698a86691a6530262af8c089a5b1a042af86c487f70fec1a6415f8132057a667c323199e46e23a3cd2f1bba46e2085c145233a4664085802f01a20f5427645858ce61d1a13ac7390f6a0c3432b90c8801b120409d800d1a5a161413a475d86461d726e8cb3d0c662cca2c3c36d240d056e2c3815a9b9b479c01985c11209371e00c93049b830c946d54dbb864642fc70a88030e7205249774d4b8f7a1e5c3b288291a9536b62b8934c9b570d3494988049b3f04a40864d978a8a2e126cad2071f6136262a7813b09021d8e3b192ee9b0f13ac90a84e89acf03148f38d66902b016c2eb88149aff0c9c6bf4d678d2a471c9a74b6b81b22daa6b1c4851add15de2f585769abf063c9294b378a963c42328c3250e3a489491e8651166d352e8258b369a8f152c5cf4d4183323c32697c32325dd34560cc92049a2319ac2f14d0b940618b45034d0581ba050a680c66b0bf11f0e3e186a0911b22345034cfd8cc2199c33693788213)) (q (ReplayFast.packedGroup 6 0x163c17f8bb5221e34bc29e8555093636be31789d69a5f1ae419c8b3f1b5d330e8378eb519852ed62c789b50cfe1a6c406877b1dca443c59f834c880b154c6b891ed080a36d256bc21120ad163e2c7847508de47dc56b8f29217e200c39c862d093634bc3e88d29230e265a2c7c62d15ae47dc33f910b1e52126c5da90bf101a1dec40087530cfe0c8c8ea858f069608348fd520f83ae2b1256bd1f70cfe1a6c40187d11fe618b47948f970a8a2b5a8fbc62d0cfe1a6417f920f217e442c40181d30e7241bc15a93230cce47dc1338241219a2ed4910d1a10935483e316867f0d320bfc34d88030fa23fcc0e9906f056a199c1338051198635c45f191f9a3423a2a8fbc0bf19fa0982202c405044547be2a58f96a3db35c43328223096a23144795173a2e61b227b2cf650235479e3178ad4a3cb198486e4e9f9d3e26ca8efc973209e2682826c691090a142482651d38c621eea8e3c19913a934ce6998ec5238d2b3e8288acea38f3d9c20c42778a6609dc2ec866b00e921963328864837719b40dd4d958b6236523a3c3150e8d089627f82249baf19ec6eb44c58d06131284ecdad2139471635590cc9d3b022c74e4e998ce23a62149c6870525470603091de826f019409b41358c7204d28dfc2a326b92196334886484df038c13751bb81c24afa6c2c27b1b0930463168c1089bf32b426f42779a7209da772cee5136946c602c8cc29c5b0c6471651af863e0c6456751a986360c544b151a1863a46828d1c3191635468618c8992a3370c645c35197863a0c7c56a5195863a0c7c56e518f863a0c645bf4b8d863a0c645c651558d2219ac8aa8860999719b41578ccaa31b1a441e684850a16462a8c0c66f06e212949335163967e18d4921515f9c7223124d7c4fb135d4566002834aa2ab0f3c2fc510d83a60acc886515180fa0606893818109d9453e2a2896ea297151474551498cda332e66581bb854a358c0dd8860a28b152c4ea51418a8a154461e4eb18a9615446224e39873e0e3c6b1882d1c7134be697814f1d6144de2579137096d44fe1e68691090a188c6a65137890e358a89ac319063e285a184c30906b544b618f8b0ca24b0c6418f8acaa21f0c6418e8b88a07f45445014f8f8a96280a7bcc54f13c91f7608b84871061120e24185670fb91f4e28587d282c31a6c401871702c2099a78ec551207d3c4e2a78551184f15146134c2f8a9e15446174ec38aa229f26f6c319115d31e62858d4c97173b0c63c4b75800a41e21f7c4e707de13b25adcf13171637b47c7464f8c9e348a5aac54f1e39193e327867f0cf62d6c5aa8f7916e92d8633d8b6098f70cbc525417382e6157c63d504b863a412a566c31f06322b320d5c031005e007c0f581aaa2131a441e6850b090a188c69e5103862e259287dc02f0916462a86ec66d2361061e0c5818709c943662a5855116a143462a789828b031acc2c050c98aa2152c53d491192222602634c2b5056e07e49ad49df854a277a57dcafb15f218c463450c78a9e15445a64fa98a9e3ea285ec551150142de0cc82a0a167154453f4b618cfa19fc5b045438a8615246444f719ee20982611c1f70445039e073826297ff0ea41cb803295c32ffc570862f15c92ffe318863717fd151e2a38ae30c62308a857c397054a358a84ec5710d91422e0748f14a0e71b4c1ac505d8aa215145a7504d913631cc1e78622a0970c7c56d503f8a8a30e2803c327200b140c70e5003851243f27fec31f063a28627fcca310d850c4614c8310954b2a945298275153924a611089289f8712cc00a8fbf8aa614927ddd1c302353ec62468f7e88ef0e5c23b4faf818202827d4c55114ed3d9e2da8f6688ef16c41d484769f4715142a88c3a9f3f358c25a4dad890a14246d64f898da601f25f6cf7317d93e166e486269f03062c86d4f7f8d2a49727b9c19914093dc678a82629ed71a542428ece9ed320c42da84209ecf16dc6b14d958b6a365206ac47308ca03527b2d141238538de71b89f09ec713e44f94c4f8c6618b46274f3fa292280a79cc63325453ca618e8f2786320c7c5614f218062007c0f54f1d8aa230aa788c48509d931e663c8c869e174a041754eff839e18a2776d2df1d4f3a9c1784eeb817a4132768ce390966142c2b94ecf8cde1adc2584d0d82763c7263ecc7d1a1911de416888888cf119c23b80d48e430a043904ec793de3dca760c05905753ad602882669d5f0adc712935c9d4f0a8c16c9295025d3a4627d89529ac704647484c7398e6358a752d30b0961304e33c853f18253a8e63985091ac70ebc6b14e2985da38a417848f58d5623d274dd35d0602246609489188e9718dc3a54e91822e00ca747c2890ee138de27a89e49c530cd40974e2581f60bc240dc1991035378e18e8f309bab122c45b4bf58a9e15445fa427586320cbc931855f027609d44124dcd9a5227326ddc17d23020692364c4850aa61b226cec37f1b2314246b146c9913614243644d2992fe26546b083190e7234a44424d8195a235940a48e089acf0c7c7c14d2d8aae350a694c13b1385349e31981f08ec3378c3b04d1b8c661f32681c321031e0d62609c55f227929ae535855f0ace304a457c13b0a8a22ba602c54f0a8a30125becf9316623e4c1978b7c862308841884c6f839a08ea612c6731dfd308666e87d4922f04ec24189168623) (q (ReplayFast.packedGroup 6 0x7740f19059a436325413150479396259c4e68989863e26225aec43916b9408621f83aa9e4f4c248408fe88fbf33dc13687df006e3c9a80fc057038619bc47885b503d52f862eb9116954b036c8d54a3f954a28fa38fcbe104221c7a5f0d04717c24182782c6b91cb710e42154e4f9e0a393a428c85104c6246c7b847df81c208443ef4d89a0b641641f08e5a9933407c1f0902098db2d846914bc798da2f1c6c48c98a22f445c1d8513b8632120a89cc02f003e046a868c1f121830c7c4b1503d99ee0844782d03907c240f20d2c0bf019e0692780c31912c53ba67748f010c323c123a6c0e104da0a3c3a6923f249e49d2753c2a30d260bb419a82a30d263a9a857c5ef060f33748898306a10317bc66e507d911e0dbc0f083b0a0ab00e401b8000a09f396474486191d09404636983569f83016402d82bc9e4f00f47814f2589de0f941f18cf70426404230bc2f70c2d3bbe47981f721ae0652776cc830ace324a76aca0909ee27da42fc2f70c2e217a75ac8f303ee0af274fc8f303ee435c74ac2bb0cda12ca734d2b705460cd47764e679ac60ada72aca83082a2a7a6b4cd6920f9378e06992389bb719cc1944dd9856a0adc02b81ac9b3b17d417849b9856626e26b4ce6907c24202329cddb03ca46c415e45c98cea1c4c3b483850b92194c6b4449d871212723c9c3bf0f2510666ce84188a87150c6d1cc3b0a7e310a6cecec50746155c82a8edd00a6005499d8034984f1acc99e8c268f1718b43c54d5f8aa215145764b9d8aa215145ce4bcf8aa215145e74d4982762f92644c5451911342e2a28a969113363c24988889833140c8ed913921812ea62a28b66942b18c450a4b91863a468a4f4c51d205d26e60f0801480f701ec5a1449d8fa21e9c2e48653093926be27a87be931318c47cb49858cd60a9c15285d9072a0e9c01948d98c5e2b123ebd055032a0ea442f44fb972213ec5d4471f9cce39b430c8e548bff0124133458f8f3e126e3328d70892b09ac133425b9d2a38e40ee81a882af096c4c7825b02ae12544f48c1509fe11d45034495892a19fc12d89b90d3a20048619173137219fc34e880d0ef6223478644958cfe096c4dc869d1002430c4fa87d713fd101618e8d9c84b7055c12d84050936262c4c185010929126e12d8157080a260c4be831d1831101612d897d02ae13bc202849b02462604317831d069d126e202825b02ae261427d84958c1225fa202c25b12fa262c18e86790c5a3a2c2a2898684b7101412d867f02ae163c34e88031002203439c90c30ef6125424d904f000a305c4a4449b98ae191c31c85ff12e912560ab825b0b1e19fc34e88030fa21c7c4c4831b0c62126c24a854111b227ea4c4c9732352306238fc25b080a163c33f869d10061ce44b5904f1331101612d867f02ae13bc33884050b1e0c7434e88030e3e048c3ee89ed09351f76318862f12d11c7e33f869d10060c7427786710e3e4cf44c48ec51bb24c541d187dd1f311c7e33f869d10060c74277867122e20e7438f8631093614f42578d490202121c4f68ec51062376238fc67f0d3a200c18e867112da4cf427c8969219a25c22c7c25b0cfe25947938631229626c2202c25b0cfe055c277858f0d3a200c3e88739080a121438f875b06fe23648ef471f863a19fc5788d0b0935101612d867f02ae3ca44d7815704b6163c794867f1d6a13bc38f863109361014685c69d100619c44f6d33d136715144e9471f92e618b48a7849a8b1f096c4b289b52276252a12dc69904b60bfc38f425b84b6055c4d989ed1a1611bc2c74d0b863a19fc34e88031bc61e6474549ed84b619fc4d689b50c5a153c8fc49b39e7e18b44d9831d1f16126a4d9c9ad09fe26ca12dc15709de1a646858da31a16154c33f815709de096c34e8801101a430c3bd8d0f1abe3c324d7c9af1dde27c24d7c62d1d1615144e184fb13d91016867916684b7342c33f89b5080a055c4d789a90b5218b4685867f0d32096a685c6991a16079469c8277072e0ea4430916a9a1719fc0ab84ef1d3e3ad42428f25063a3f0424d862d1daa342a7e0c53d1f823e3a792c67f0d3a200c3388cbf0b1e0c74745933d22893ad681f862d063a3a2c2a5854513f13a7e4d989b50a9618b49104daf85fe376a6d1c1e51a7206a413b90af22d5096e12d90d5052e45b26cec3271a4927460f2839d04ed26264e884fb1379163e3168dae880b36746d1425b8d3a200c33885a91b461fec1bf858e82af055c4c78157137219fc34d88030e722694901813b13fd055e338840512fa251c3508803101a1d043bd898912c20c6c318828905423c947cb898b21a24cf40ab898104b6074c6994989880a25f434c82ff063a262438f898a93131a8440187d10c5a23647cb91ef06fe14f486891ed131136d643082b4998707dc479906e9253198429390dc914325443df894e8b1f11f446244058cfe1a6c406877b10061a6417f86710b1e1c7c20288a1063a4cf44948cc305124562661c46f12d12286202869905fe163c38f867f0d360c74406877b10161e6c661900312e206644504cc38cfe1a6c406877b23f63c32202c69905fe163c38f867f080a3ca44b289ad0c624a1a202c69905fe163c38f84050cfe3c9c4b286311d3d1c7e69c81e50e3e376c15a90af198534be1cb8860976b331c1044929929224a44a2458f8d32) (ReplayFast.packedGroup 6 0x154c2ab84a725d6448c440887119fe312c838914b22de201a0cac28b033a054c15982fd0c1e185c17b8195096a2d0c3328cc51a8611f40e985ef141e19cc72c8a131322269c50085a922ca1ff22f7caf10ce219e434d8803037e1f344f69140837f46bc8859124832b06740a982b305fa0bdc14585530a4a3304259865f0cd216dc35b917d037e06522dbcfe90bf1054e0a9819d05fa0bdc6e644f1848e377a0a9c28b033a0bf417b815309e233bc69085530b6e098435c85dd038e493429545b799de154c6a186b9246e11bc80444f182a60a2c27884ab0576199c71444f182a6067414586bb09e200740188e4f10bd13c60a9828b0a66067430b8bff0d761ae40ce82fd0c1e0a2c35d8cc502a60bdc2a984ad0576198433592f5093741c42fc8195a0b62b920a9c19d05fa0a2c0a984ef093633ba0a9c28b033a054c00e803110be0bf417b81950a4a12a42378d4309e2099c35c842b0482460c03e44f1851606740a9801d0062217c0ca84a91a860bf4292846f0d7210ac91b419582a6091c00e86bb032a325413342478b6e17620cac153003a0a2c35d819d0062217c15282fd09e2183c2de801d0d76331405483431ade19bc2b985f10bde1f7a0a9c19d0c2e0bf41458e1502a613bc6b78cee82a7067417e828b0c2e38540a98267048e14942a9846f1a86065412f921c848f12cc46484ae82a7067417e828b0c2e377c3078e150a660d0c0a9852509661d6c35d8119055e02a485784930cde15cc2f887de82a7067417e828b0c2e377c2a98d43032a046423780a902a635c42358613082e08ec298824715ee0e0c58a41538cf2154c6a18af1015235c4012840108d6105c11d8531048e357c0a98d229bbf176433585b51bbd399e5348a1b14ea154472fc31f0f9938a67a3828a9acf15446b34e158cda121c6efcd630575307e4168fc2833b3ad4145819d0d5635c470a47f9838e4aaa26fc4df1b1906761458ddf033a0ad42a98ef4833b1fe40ce809b0516377c714805b183e11bc891449b893635ba714cddf0516154c8f6419d9bbe1fe40ce846f0bae448a0cec28b257a045c1518ddf0aa6067435c85fb0cb6396c714419d9bbe1fe41458e5f1ade197c734819c9cbf0a2c6ef85170ff24b7c753860e9cb745ec1ab4e5993ee159c5004e4f895a1ae26efcddf056a0a2c3338e149bbf377c145852519de1aec70accc520e2416c1ad4ddf8ff2181c0fc860105160b4c1ab81a5223e34ec3f1917b24563312677ccef1c2935a63ad8ec51059307e0f083971a011fe63fc8c1e9a433a444af4d0190c2399a3fcc1dd06b60d5c3fc81a1243611bc7b847f982fa1fe2677d0671da9334e2ab8446985b3ecc6b4428b851603ae0fb8085256e02fc05e80eb1da50a2e1458c2d1a02334a616c28b185a277c1ad835906420bf4291870d256e2b940658d4317c2087467782bb052e254c4af89490cfa1a6c18c87c899df232413386fe985b0a2c6168cef1a030bf45aecd430d5603bc8788b4716ba34c43074cef985a0a2c669c6ab210130b6145835b05fa0acc1ac82f717c2070461681e50dfd30b65f0870d0a46334c689880697c33ae4955860e968f2d7467f45af92be25246e789468b2b189c314809700d90b4e17e835a8517165414580491d6a23cc04282fd057602f407585230e1a33bc403428b85162f842ca89df256e08ec5a385af0e1a1aec61680cb0e1a1aec4a28edb12360b4a616c203019e416a5a3ce8505152b966cc83588f2b25d40f9896081973d0c72f80cb1c810a2e5a38595256e277c1ac8d9906b61e5417e85230e1a1aec35c8be1047630b42ec828b0cd616d415d8f0511923b6c50d8ae51e86413a616cc4b087e49ac15d8c2d100d0a2e2fd93090a461c3435d86b9256e0d0c2ec8e4f0cd616d415d88c91db60a2c4b081f312892d1e1ad835905fa148c38686bb17c234047f48b47003e0abc6168c95100d34061ad82fd0c1e165495b89df06b2366469086611a0134861ad82fd0b2a4adc6e68be113be08ec30785db06b236643ca85230e1a1aec35c8343057606ac464828b143f01641d84329a26a28fc5138329143d2f862ca826717c2307c17e85230e1a1aec35c905b21e2396260fc26106ae377c15a4be18b2a277c90e459583ee16525a3cafd08b20f642fd81aa8b2b2f848a78353055a0bdc74491171cb61c3435d83430d7203bc82d90f10a7a1654067907122fa2d74690891b087e456498487df139a29ac5a3913d215a42c48298619183d1f7e72787d90fbe3a1a8acce5b0e1a0d0c2fd8125035637347f487df1c9d453e5f08e89222e396c38686bb210342041ab4e5b85fa396a88bce8917c207740f191170e1a1aec35c914ba1e220640d2823d04c5445e7448be105fa1aa41ab865b210305f482dd0f10ff13a265f08e858b42147a4c4c991131e26244b04e5b8c0e1aa43308c689cb3110c8384e1b929a27244e68995262625fa5f0c35924620d6c17e85230e1a46243ca905b225e4af41a18be1003e016c02981e90c1e37342ed828b8d761ae457e8e5b1c9e1f7c7198e5f1c3639647448e8502ce0a2a5f0d23106b60bf4291870d06b2462482d8be10d760d0c35c8c950a7a411c88b85fb2612420288bc35b05fa148c38686bb192a48c415683592312416c5f0834303562bf4840ce4f0fbe38cc830cdf502aa381a82dc3590d76)))) (q (q (ReplayFast.packedGroup 6 0xd640a982fd055a0b148978af10566226c1d582f70d7214f46e683170486283c4f58a1313ba454c04e8ee8836b16c41b54195836a08a209ac4b705fa04d41cb418184e6257a09ac009078e07940f480a90bae174c0f0818105660ab40e9861705fa0bdc0a984b9090a00546a686b70a7a13bc9aa8359032a3b243378321225e19dc26684d51ef60df441880f1208e3a5c10d83eb00e626241f48c9909e22c645088a1313ba280420a813489e32014735878710021154138875326220b2a1f4c98904221e541f481f30ce21d2c4ec43eb8ae209ce900878684373a5c278821b1ca239347218e111c56391422682730dcd086e70b821b07d328440f98988843720cc74b88051cd61e1c40484550e661dac10d83eb07d234dc2f091dd0f1e483439692110c8a05d46c944f18ae213c46f58dfd02aa38aa2b8caaf16322ab472a87e489e320143c388090ed60fa42f08a9b18262a8a1e3c2fd078e0e5e2938c070d760e5a213c1f91e66469440343c782a60bf4307869103020024156861705ee0f1c9759123110217bc44943c782a6121417b800905fa0d648bf860f0d22060415982ad096a1adc76485eb20e20f1c00d919f21ca3c421e3c485096a183c35b8ec90bd61a447bd842709de0d6419085db097232549198e9d033a2d6c6f48df909e2084470980df139a019473587870ece11441e3827b0db513c65378a75182629b20cecde91bf20f8475e8001033a052c78d442789663b3c02d92fe8303060435583978ab21ae21b5ce7d1baa00ca162c6ab0c1e1a4467f85b925921caa0d5c3b31a6106063558153090a002415681810b6619bc0f281e901520bdc09b82b305fa12e42eb86b92592353429e84ef26aa13540d5411581e604520d5c92d0fc60d645f08d13035627144e18c131399073e50d8e670c6e29a20d5c1ab16b637a40e7821107c20a5675e8f44839f38346f28dff000237f47058e011c06114c8ee87911aed06ae4a2894f12be18dc18f8f96833b3cb41f08f2e830300240a982ad026e0bf430741378d5616e4764400982a604dc004819d238a433469986650cb6198c33389df0bb20aec1d3811b01f6060403e921b204906760048137033a054c0d5850924d617643318de6833b002409b861705ee054c2fd81cf0bb2067493582bb0cc243a486e419d8bf6427436481211ae20e5c1b592070cb6394a004c13708de04dc004819d03570aec3338de6833b002409b85a1026e002414a82f7033a277c15783591bc648740d58427246e379a14ac6ab1bcd002617b815300120aec33090dd054e199c0ce83ab13be04dc30b82fd0c1e17cc1e7915500ba0a540cfc19f20b50a561ac919f259e15c4968834119fe02fc90e80a68487315c4bc4009833a0eac17e82f702a6183c34880090cca184c23585dd0c460b5410685f30a5500260a982fd0c1e1a4409b819d0756277c17b86b90a7a13c41a9928d1b320b1414a80cb1b0e33fc90d921d1b9a472c5788317001225e498c824280130f940048a010276269a18bcc570a021f3418b899889e343c41ac42c5833a0b5409b86b90a7a054c17e860f0d22277c1a9928d052a361c67f921d15e244d43e68aa9153e28b45418aaf013a10543c5419d826e11bc09b815305ee0bf4826860e826f0bf40ce81371a66149c60386bb0d720bf4699852705ee054c2fd81cf087e17620e7c6690cd619742da8d9505762944311413785fa067430b81370576332c2938c0705ee0a940ca80cb0cce1ae41628359034a073a162cc070a4e13c209bc13700b20b1408d849b805e0ec2162c137033a126c1a9911f261e331209bc2f70b52069417e81370a4e301c4ef819501961aec0ce86b9039f373435d8e990c1e14f448d84730872099c5a381cf058916a61ac82fd026e149c60382f713be065435d819d0d7213c606586bb1d32183c6e6853d123611cc1338b47110e0b1676d8328826f0abc0ce861705ee054c299811909360d4c0d2911f071a13c46628ce90802184c90b846b0bba10a41ed852b0f6203dc1ae8047041a0b1409b449b833a0d649468359198a49c473d419d85fa067430b85a90a4e126c090c1210fad126e0ce82bb05fa16a429386671e8e0bf40ce82bb05ee0a940ca866b0cc2199c0a9860f0be2017424d80e9058517c615d861722a916a617b8153033a0aec33082a70cda16a41ac8305259e05fc86d45a98cc219b48cf8f81259d13c610182090062485c5fc419d833a12de88f87e28517257c2818956833b0bdc1ac84b705fa0a2c29381190a66054c2428359055e185c0ce428b86b24a3417e82f702a60d0c1458c0713be49ac0ca80cb09e20144054823f0be216a416a45f19cf240e4834901304da46ea278c2fd180e49ac9468153068613c42d4cd950bb113c6065860f05aa176c73c903920d244c43a6428b86b20bdc14584b7a3060902145c1190a66054c2428359055e185c17e819d8da622dc30786b9095a13c20a9c28b033a0bf40a98e9f1f7e3bba0cacae5034a080a0a9c19d0c2e0bf41458153056616a40ca84ef19de154c3cf84b70cca121c02d85b7998a0eba2d4c1e10bae07a460f4195833a054c15982fd05ee0a2c0ca85a91a8616dc35c86bb0a4a11bc2f7d00900fa46f48c18f148b6f0a2c0ce82fd0c2e054c0ca805b0c1e07e47909123044e124c662865b0b6d16a602d860f0d6e) (ReplayFast.packedGroup 6 0x245e76e8051006919ee45a867b1e3d22d63388d230d3630bc2a78c271005123e1b8848e915b0c945e748ab8c9a0f9a450c54f158d221e5b4929f16bd21de1918b6e90d72efc6328b888c9f193c7c186331589217e4b78e0912d521462a58970827304e43e648418c661ad2419cdd11f2a2e243198b7e902f497c9a948118c6618d457747fd8c6618d44b447e5845630e23efc4ef09ca1c323ebc6330c6a2b523e0c31f063a2b7a3cfc673264d1e667198fd31fe23f2c7f68fe71a6e0f846c24795979a1fdc5a5478b862a1ad43b293228a873d542a1476b89561d9a395c3b30c4904e62a28139064e0cbc6cb434f869e1c7a232c4651f391b8e535872a872f0ecc37183968ecf44e450f475b89de335c67744d582321352395cf4b1fca05247dc437d8eb61cac1be475ba11e39bc1f190908e9b0ea4697472b87ca0f7c73843eb8a460faa38fc71f065e0c9c5bf471f963e0c94599435586720d521f4ce2f07d23f62124c9bb062a269a0ffc5bf03fe0922371c5bf0c491b6e34286c310d6209a116c22d065e2c8c5c146778b4e1732315c62b0c6618d457445af8f822fec31b8ae28b5316a42d78c6a8c572be431b8c2a8c2f153c2a28c608be34734192832716410cae19588ad115517be31a8633158a2adc577827515d916be1c08385189916a61c183851861167e458822111bd15c631a935689e319cc87544d5905a457a25bc669268220b2232c32721b1109e504819913750fae386907887d30f847ed4111822226a2194c86103fe0ca21f3c6731de10e5e1ea83b301a63bfa1aac00506a90e367b989b686fb39cc1f0909486ab15cc3ec909686a7284c4fb8a01134e283c4ee891712f10ca6335824910c10c162a78798834315cc0d042d39e160d52124c4230c5506866299088833f198420483f521b903ae33380d583ee23cc15d400981d60022054ccdd09d10026004819f0cce0adc05480d506b60d5c8de81a108de090206ac00901aa067e0548009033e0d6a0a9c5091b220db463940a98012088c05440d58cce0adc9229010815302a418280090d720b4c239912a81530c14004815301524adc95e81b901aa079470f8cc50c1e1a541cb835281ab054c05481b9257a4adc18280090d2a0a8c12480d51bb212dc7dd4249890a045c0e1901f1d8a07aa06ac2a318d102a6182800906b60d5c239846510a20c14124832900120d6c05483b308e60d5c0be86b908ca336c11b80d50506212c190818f0a7a0fa41be83e70b3e0e3489a8f9714822a345538a5510ee28b21f3ca3f084e1a84405879b0b2232845e0931316e10df65a283eb0b3e0f9c1be43eba35e3034278438d8c6228545128a2304ea285a1a0cc93178a37b45bb40a982a600241ab835b049205f4190818f06521ae429e83b507d20f3c2fd931f071a0af415b8dcd068219ac43080bf0502078c5a38d9b0152475c5a284d507cf0fac8fe40a98152167c1f384278ae22dea1f3d1af0cf23e5c34d8afb1012202c3b5879b07ce0cb41c28c9c81533a64054438d82a600241ad83e90a4e0e3421380570d22439c87f8fba89ab13542b8859f8e3e20fa2b8d1af09e332945e344d58d0a14042818c0d1ec2318a213c35b056a439c967432987d200240a9835b21ce0ca421344cd8bae183a25bc5271b29109e49482b687d7140499a43e9998a0c121e3c2b119b90e5e1518fbb1bb236721beca45146629bc13a8a6c86a70a8c2938e9a86530e345a443178d22124c2fc4305801212dc1ad42959386157c4e2421b82ca059c2009199085106d6893918b005e41ea0c3c5010f320c5a0c0c4ab24d504d618f809d20d902a61948a3f131225444ab887712910026054800905660bf417b8153030207a40f285d7026a1994355865b0d6e061c1a9807d224e06d401792171f5e3b720dac30523161b8c787418786b2205c839413582a6185c00482ad03020acc0548d530bae07940f081e905fa0bdc86681b51e1e24b435c8135223e06941a9853d180e246c239843921ce248c5ae823d030e41044c4821b1022402c1978619190a268a0c3ca3f0b5e18e44ad4135830202a417e81530c2e002415681e903c206d41598d53219a301c2eb83591e1e246c09a802f19b6061c8ce880683030bf417b81530c1e1a440c086650d560094200829506a601f422b9127196200bc18290e709d90a562ee8359085a0594367418185fa183c0c080a9219a069417b80090d723314603852702a61a4430b8473108243e45a384e708fa373414a81dd03c6452a14acf8b03a6262410d82951412283c60889ea852b19fc34d88030fa23fcc5018c1313f5086e5038a13182627fa0c0c2fd06b202a48668cc5180e149c35c860f00120acc48d8473168e04d4016801b20b207e209ac145100d02a609a80a906a6167c35c86ab213d02a60a9861700120ab410d81e903c207940549073036a0bdc09a835922fe0acc17e85d706fa41cc1ac832108d2379c8778181116a467c0178cdb033a386a0c0c4e507aa00bc0a288071c3606045ad8df904220f9414a437d8dfe2f82162c6ab0b720daa139c9591142257a121c3e51bf1086e0048153026a0d6415682fd058a090c10d813500123ccc8398de684370bf40a98009055a0b1409a83590436090e0ee847924363dc210dc15305fa002415682c506b20acc7908427085600247999073026a)) (q (ReplayFast.packedGroup 6 0x87475c8af283df19e48928f1d1d162bc418881ef157e18dc5a941ef865e07ba0fad135054e0024357853d1f523b0c67a837f0daa07d4859403b85ca08a401d8f1c869f305c6af403b80760ce417f8a87201908a61148f290f9908a68b18f290ffa2014406877b02ae0c441a781ef900a20043a988030e721e1c7af84550cf2184498982991f2a0b3410e81ef1d7208a431b8c48869f374460b8abe86232e8431b8aca85cb0b94357853d1f5243247618d9106fe07d4859910920990b9679482a78cf22014745880302723e0c3198a1c846b28dc9898acc819b1efc06641bf959e414446c40cd819a055c0dec1271e2e06fa066c1570ff2049c2d98369067200344868137073a0bfc15d90d70e56060401d87871df241e47309027009641dc1f180cc80773ca4921871f0c6e0d3a006c00d007637741728235134d003601d800d0f7e0ce417f8b2f0c120faa006c00d0cd61d342ec4139944e18dc53e404ba496403201dc00d037a00ec025821f052e04e415383111e3e3ea48638f552626075c45043118cf23a2c7168311146d0a9e8928b551c6e3e5a09cc0090cf21ac4357862b08ea051c34d880326b218cc31a864f08fe2bcc9898ab68097012c10f803a809700340de803b001219b4152915f0cf2012c09c86b3224a44d45668f55140e434209cc67906a5012e2f7903f0cf217bc34d89a11716200c7358d830f6a21ac965403b837a0034153866b0cc2055c01d862520de012c865850e8077055c79481bd0cf2003433086671ae204e401d85ef06a7150c74541bd801a1efc15382a50672055c17f8127121a0e44291870d16e900360068483037a006c01682bb22d600243df83530c061a5c1038a0f093a257c7b2846b0a56075c526449d9a8611d42ac41bda2d6002430181bc86a749f487b87f1017e3b4a0dec483001a0aec080916b0f7e043c789867906a61a5c33c86ab0cde16940de87cd1c5a28dc8928311a26a2b340fa8f5526260e2490741bd8c561a7436f880306221f4458081bd15d5120e299800c86a71a744018af11d1638b4892849d12650d062a88d46846b285411a867306822d942418b6c868322bc500423586822ddc6498eed0c920cbc09d8762801b00348b5821f8c0600220dfd2ab1a6208d4069893c8273143c2758cfe80970ce498c811b06020bfc025820702722cbc80690271cc2083c4af4139840e0bfc19c8f29027240348138e61041e28844a24139a2c604e2006c2bb15c600342ac8521028e046c0258ffa801b003457182bb0d2e046424781bf1312087c1a941bf95e2150c0df867912d5123e6a184a305a31aac168400d95c60aec087869715ca123c3df85730672055c58c8b2f18a6370c0064ae5823245ac43d8009073a1762571ca2f22d5123e355848e95830a24824448f8b66123a532ca190c622992558c371147d2a8e0e5887b018a08123ccd1fb0f312a263ee895c8a8743246208543150f075c6af4a7f974e10545de406d84ca01b24f6c9ed12f1237647e8f9711b929e61a4826294df11d43074a6d940210544ee4a69a57a41ba529c3b30c5105060a0919909cd26264c4895e94a32a0c04e8a2c841b0edc725820d1cb9293e18e8b3684ab0c6c12a9105182d293658b81f3158128fe0e18cde838f09840e38886844b089451e4a2f88ea002205dca2f149e19fc5248a4d0176291a51dc67f05323aea51bc319156128960f98bb8888702fc1408f710886098a50dc20d059928562a88545187d0c8e191899e92670c7c18c8ac4910f417c15680ca9037075c1f347cf942e29348e98a528f7f1824004465385fe194a3dbc207125a4c5a3a7cf4f0e9e1f3a112ca371476089451a447f8ce21efc34d8a7914fe200c23f90ec80d30e24034475d80ea0ad40ee8d008abb06643ae432389f2266a01dcb61221e1edc01d855d06460a645c489331a4915767c78b3d0aba2dba191d10f0646206c27c8bdf1762375c640481b8d3620043a982cd03e638745f8432397d6326c6eb8bbe80773e3c5b0803b06462cf42aecb6910362d7a191c55d09f20c8a2aec55d0d3521ae4438b288abb20043a98a150aba0c8e5ef832317611576405879b10061ed42ae8d3f10d60c8c6a44a15991e2edc8dc8be4807700ec5f547b79532293c54887b715412436656874d024d0c4631a8637186506fe4bc890d0622075c0df421f843e281e81f81d713db25c427c896c9313255c27c895292d743446914969993e06645f9490d85ca3c7448649298a8a153c543431185ca0c445164877954229ec3df8a888e9f1d4c40f4311953e151454f8aaf152a290452a831115051d1e09d87468b07421431b8631117a30f210fcaf1207e087c7aa8f62843f281c7f987cf0e9e267c4b889d5043e27e20dfcaf10a860d4c5788b61037e31b22a1c5830a8631023d4c11917f11b56299918c807721dc5df400d801a0c743d48b8e801b00ec36a86b5001a1c923d4c03b12d1123e24785d8801b1ea43cb876512d62624006892913d900364c489ed001a04ec9018b7293db31dc6768c8c93133164630929f18cd25ae5d68bb319da2f0a2d4c66b10c20e9c2ec43678b520d9a499cb8903322efa486cc4d194e2f145bb8c93162a0c4464148dd9286237c458890d11ba24ca422c845199a2122000cebd1e4600024b4cbe917ba24a60068bee858300cc16080fb09cd) (q (ReplayFast.packedGroup 6 0x2bca0afca2f02ae1aac35c8d710a7a18cc03681d3045219e434e88030fa2173c1c4885680db053c01d806d13ad053e0a7803b00da003478e815e82c3412c3e6415fa21e1f320a7c6370d3201b4006803b12e641bc08786af0d6220144d088030e2e27ec09d815f04cd01b6036800d234104fe33e89ae80db01b41e689b30f9901b61e6862d13b60b9435786ab027e053c15183cd001a19e4402880d0ef60fac03a8533057601b40878905135627540cc8d1506460582172c62d079a276c0f7813f85ca30a43e6814f05ca30a41e6800d027d0fae1f587d6827f2014406877b0cf20a8c09f89ab07d60aec08791c702c10fae31a8ac51a2a2042172c3cd029e273c15182bb021e201440187a705ca140423a89bc85cb38244e941ef8aa6350a0f6c5510451053e00691a107d610d4209814f100a1f34401873903da20144018739007607bc991899683db07b458f8261043a0b945a74435801a2f3c00684131666053c0ab803b100a1f34401873916fe20cc989821d1d722f52209cd1b07d714f40068d4302ad053e1e683eb146a19fc0068a590d3a20343bd88030e721f34786814f110a291a1f5c3cd146a19fc0068a590d3a00ec09c88030e724c8c52343cd8aa2346a14bc383181509de1d18d6884670a8c8f24231805e3ec20e8c5bd03a108960f282768047121c011415b8632056a0e3c3150ca1067e1ee84f28177121445f400d879a002400680bb08ea099c074826104d6028c15d801d19fa069490e40bb801a387c133826100124adc6a182330176385411881479192102425940bb8012099c23a8d43100a200486192b70cf200ec34c84091192103430182bb052e067c0a381c710ee02ec112847f19f22a121e6d2b70076275c006803b04c2087440289a12572200c39c86b11f2a262a114c8ab1d15003695b800c827f1a6409f409b8712173a006c699013600320f7c6b1045207ba09cc1b702710ede9ac85711d650e6e27d84f517250e4609485e286a70efc784434f96b235ba188cbd723ce2b72172c13b1ab90aa60699168841b0efc1db820d1c7d0a9e33486631a21074615481d08463099c13082311a0e28ac05e8ed2847704ec18742358dea2daa116c22d16fa0efc59541f58aa210d201dc69903ea0a8c01d8d390cd617643a686090012194a0fac03b03ea099c22085d90cc6246a0ffd01720863fbc743820f23f507d601d8495057506f647984ab095a3fea0c3c26704c2090405f823c807717ec304803b256e3ca40ff81f5024e06f460a8c570c621f340c38c04837b1a640fa85d9037a07fc01d8235047611bc2938d95062223cc66a82dd019508ee35088030f4e1a640fa8235024e1764331865d0cd231bc0ff85230622043c48d8edb10bd08d601d92b703fe3ca40fa81270d321a8440187a70cf222d411d8ae1210a0e04534810f1c122bb43188c3c83eb08d401d92b703fe1a640fa8395074e0c4408d81011efe11bc29341f58d3207d211dc583210a22f4576862f161108d601d92b71e52033434c90d706fe07fc291870d0d7608d4188810f060208ec86681a70d42200486188030f4e15cc7c587cd093e27bc7638fef20a6185444642358d324adc0fad26b20dd06f630481ff00764adc0de81271e5207d460a8c570c6224a43e641f583fe00ec95b81bd024e3ca42ec85b50d42200c0fa823512523e5a11ad2b70ce2299417289170aaa47ec3e187ce83eb19e47948fa91512348a0dec1ff00764adc0de823503ea11bc83f41f592523ca433c8d2306fe299435786a110061e9c794867103ea0c944a888bd153a2a6c6e28a22846b4adc7948fa9072106f60de84371a6106f60de81ff8bf6182401d82a303fe0aec08c8117024e34cc95b86990bb221ec11a832b1b223ca443488dc83ff00ec1ce90d71a664adc1518699054e1a4c2d881ff05461aac26f41ffa01248dc0ff42a7854e2014406877b00764adc7948d3306a60d3c3e64353854e033401d92b71a6606fc402880d0ef60d4c74787dd12ed0a9e40288012186033401d92b71e5234cc153839195121f32153d0b3217a18e41538da6869f2f3c153834e86a726ac31b8964862300ec172d2b70d3241ba153c8ad173908d6151865d10f62a8c061833d122507fe8c0906e819b4384698403b8f7e1a6401d800d02ae049c1cd837f0b663ca469988051006203439c87a70ef603340ff8235054e14045988b1d1d1e2ad2153c805101a1dec11a88030f4e22f459c8abb1d1e2c9211acb3515723a3c59041ff8d3200ec0068d331e52055c2d9812706fe0e6c40288030e721e9c06681ff0b5208d415385010c4e08747ca8eab17290a9e79481570b6608d4402880d0ef6200c3d38739117a0a9c313821d1f2a2b2460b8b84854f22f41978327170908d6402880d0ef6200c39c81570c4e08747ca8b8120062b1a066c1571462189c10e81f51f2a033418741f59492291452585011179033609d8a38807732b404d8156801b0034066803a83db18cc31a8ab6836f18cc31a8a1c807700ec33c81f5001220144008753054e28dc8608235065e0a6434883cd1ebe28ec166855b023a07b40db84ec854f07bc40288030e7219e41148e8b173a417433c8e8b0a7a201440187390fa20cbc4428f9526263d7c294821d0a9e357c7b0841306fe33d478f8eb918bd08a657886330c6a2b1455b8f952626) (ReplayFast.packedGroup 6 0x16bc0d3870b0ae629ac0ff45af801243342b7cad3041f271c4df89c9090626f20e6d00f1cea083c81b41a980121ae40e684ad094e2df419c81a8839b002417f81cd091f1a9c74a41cd8b5e002417f8cc5023209842b782af0a661a9424781cd030d06a600482bb03520424329c1a70ae61b8a2d7c00905fe1a9c00489670c9216bc32981a70e1615cc5358fef202e47ec0eb8ee48ca743345fa80090fb61cbc4e389bf139201a44de45af801233142d78bf71ae229ac3298a711466295c8fd86730fed126e00d849a8cc319cc33a8a8a8cbb0d24133465392ce25fc84389a88c9f0ce43274651905a12ca327c00506f91926004860705fd18ae6ac81e51ad517be4a689531c1e256a2aec97f138a26a42ae89948bcb3bf46f883e11df5178e894835a8b7340ac22890308b3f025445188ed11be22c42cf83251581167e2cf89428b6b43cc026917505d90e468ae805703c20e4421045a99a56098a2c8ca8d14ce29545568a2d1c762aba1a9ca75155a2a545288d2106a51636573858385121d2a2c0c1e519a9008634782a322ba00840f08cd48ae30664196454f85461a3c25bc13322ba045c25b8cd4854f197415342fb8a320bea2a1ca6314b61e4c52e45298002201c1ef8de88a43216c019890b004a0e621c8c6690cc616d434a885b072200ca073c0e71ee1143e0e18422893b1a5424e439985560e62091c509024513ee3408d74874f016c019419b833611aa1cac395074e216a27ac31d14cd13ce08b87a887431a4c1d0449f8c06396a199c49f00120a8c34a82ed0666119a26fc6731e711326192855f01f204ec6a54133854604cc8ae802103ba335215cc6810d062a4a099c2a302660ae40fc84b7a42645ec6df82ef019e04ba251c59125ae1622099c301004300849058e252425008617782ed0266008224fc33502560baa174c4c905d112761559258890719cc2a6806888ff04a447a446587061e1446b443596820ebc25942978b8a2ff41c4829688470734130441382762e5a01ac03519a50fae2a89144879b15144aa43a5863e3c021d0cf5301f6484a1ccc48d1b3d06be34a82a3056a07748ae91391bb206bc1a0d17b05e1002e19e85ed001509ce90d8db705d908ee2b98173211106de211803283372ebc2ee415f8c6a206a07cc13b15a101ee07c819b02ae1aac13990cd0682176c45985b919fe3ae411b8e8d082208743018d29033603e440288030fa2057c35886b3063a466c28188c110ae155c0dd8d6300f5057e402880d0ef6200486188030e7219e40cd81570c22057c62d823b064e343c87e90bb069a05ac22a80e304e2191439d81b711a62344380423b8cf2201440090c318b6202c3cd88030e7208ec28183988477205c5b3823b164d057e40288012186200c3da819b02ae0e840af8b87170a001493143a196722cec58d813b1a390d0607c846d074109ce139846d01f109ce0cd815701f20e8475c821d08de0e9418e819b02ae16e42ed819b02ae184440288031002202c40690c30f361dec13990fd02be0c9c687864704e20d3422a816b0c8a038c39d8341114a229c380434180f20a2410b427384e63e0c1a043a583363ca40cd8be3100a1f34401880b0c6a1ce43cd83411f2a2b0a1d0c5c50d32183a1ccc1b70d7e31921a0cabd156a2acc55d85030abe3192185c399219e2312172d2a1074109ce2a58ba8842f152c685419b81f2064e236800882bf201440187391f2a087431340f98326055c2e2815f00da074c1f586790e3e2014401873901f2435432a83a5043a463c1858341045103e6402880d0ef6200c39c85c507d6064c0ab871f0f0e3d7c22a861102be1ac407c85db1d7208744198dab069605ac07182710c8a1cec0db890111fe1c0207cc6b1100a2024399806d07d6064c0cd871f0f0e3d7c22a823f03a603e42b281b714b223844718b3317aa07cc321821523ea085a0dbc1991b5503e640288010ea620243b7873300da17141f581930e3e1e1c7af845503a6057c4808a7b16a2310c5e890b503e6190c69291b7051a3364165819101f23df20c9c06d03a6064c3588f550d6600241f58673100a200c30183cc8327171403681d302be064c114853d1a8610d20c9c343033608fc2e2806d03a60fac0af86af0c5a06dc54086791212241c6228b57043e1a746278809101607cc2d387330ede1e6c2f28215042e190432180e123e215940c9858c836f002430182730b8a057c1f5819b100a253c03681dd03c612dc49688030fa200240e98413056606dc4c082e509de12cc4ec837f0ced0b96402806d08ca304c61d427384e60b942e2806d125a00241f5815f08260acc4c089cf100a01b427f89d908cb202c3cd86af03e6422c20485911dc6055479e427385ca19e42e2869907d629dc27f827285cb17141f5815f14f606de5a88c4326262e7a0cdc5c500da074c1f5815f036e0b948cb87fd045243642328f9d100a1604406819b15dd10d603681d31b963ac2172c5c5043e0fac0af82e5076e01b40e987cd1eaa368a172c06d03a61ac47aa82e4836f432450e81b71cbd0fae1f591a100da074c31981ec834b0d5c1ad8e1f02fa0694233441386ae36ec1ad43eb8012180c319806d03a63d5495c89a282bf01b4517815f0e3e11d40ab86ab1ae21a641d5860f1bce33fc914837506721bdc1be8dcc879b4aec5d142e5863e))))) (q (q (q (ReplayFast.packedGroup 6 0x227403b80f12056114c05e9031203a09c40768e4700c203a4770808901de3f1406b86e5017e1e840b28fa681e309bc81780bd2062165c2658eea817b03a477080ef1f8a083c0778fc502d603a4770808901da391c22a80d7203a09c4137902f013e018449c923f08120a3c44e863b017235f402b80bd1eea0b8c25c84c709a21b9c0e180f1078e00ca171cd7d1fd24c241bb82b1222902f606080bd09a632d2147ccbb1c8d09be04f9029203a09c40768e4700c203a47708037011203bc7e280d707ca1d24372826f206211540b587a084df03b40748ee101de3f1404f90291c8e00dc1f28749017e052c7d3422d87ea1f5205fc6e5203a09c40768e4700c203a4770808901de3f1406b80bf0f42059c0a0d1991ee902fe05e80bf0172114c227902b205a13ac2319120813f407413880ed1c8e01840748ee1006e02240778fc501ae35f40a0902b08a6027c81783e30e921b94376826f0f421d44813816b02ca059c8188fa71eea08b47fa824b03223864147422d820602e466890450d2a0b8c1168892813f05048158453203a09c40768e4700c203a4770808901de3f1406b83fd062e11cc94586f30c7600dc2eb83a71e4208fc04f8155085e3cdc25583528c77022472380371c324702239c0ef1f8a05ac81885971dd50c5e0778fc5062e05ac0b3903107db133c7ba4317828240ac229901d04e203b472380e91dc200dc04480d723820ff407680e91dc203bc7e280b91c32175c02d83a7005e0c5c30781551e6e11cc286926a874f1ba4107c1551e6d050680e827101da391c0748ee1006e02240778fc501ae030405c8d7d07da0db497a911d0972050468484d3098e40c47ba845502d647043738e1901e2070c1d34141a5ea0fb4060836d223a407413880ed1c8e03a47708037011203bc7e28d7d0282306c7ba820f089e111e870902c841f059c25c836d01ae02e48e086e71c3203c410783a6828303bc7e280e91dc202f40a581411f4d0976333865b05f2177c2da822283bf1adc355842f047e1a246db869103be175c12e921b088e18ec20891270dee1bec904861325f2177420b86d908a601045968d048d23198c2ec844104cd1a260f282608437086c216460b8c160022302c60f1fbe0904683862a88ff350c92486b8877b35cc93142739b6e0a8c95e82f7256e0704139921b0d2a0b4a084c32502110bee242847f269504ce17c868f00120ef430282fb02650ef61de80088d07156c2268baa8cef269c8b089ba8cd719c4304880515c24a0a330c3b70f990d4e2eb83aa821b19a4335810c8407023466441db81960d4a0bbc6090a49033e00f80310106033c330852b0cc6196c3558411224e1bec0bb86d30db217e41ed85e116561afc1ac90e70d79033e3558d9904060f6c03e8457019e3dec36c846f0af2076a330c07d0ca7002419c44138c0e3074209866309c24be2327c685059a47248a64649a54a0cea30ec1e50075186e17c80d48bdf0cbc40f45af8c5e186a2b7d0ef248d09b683a902720ee398482b803d04da0f841088ed88abb415403b454380120bfa294c1e51b4913c6533832514a9138637b91770bb11376033808f08964842037c69500dd125689084e4891f2c340cc8ada89130c6c7c6445180b60d5602a8266868f325c5b681f3153d0cde27c8ee6860308845e5873f0c390b9633a8f5685ab0ce403e42b992f208844d3425592a213fc4ab422d89b213840e1420f89ba135c0e141719b8e4bac440817083f7200c3da82e4839b1a542be41a9a39e46d42618451268e3d72098cb53064e2f4a084c28904a9035600482ff0c020024084866701aa0ce403e841107b608b437d410980120bfc3538109001200a41038131018602e40d481a30aa6356c2d141a98012042401482070262331441741318172030c0d180c5066e009c09880190236211209ccfe71fda0f84719410980120bfc3538109055a002417f8649027206a466292eb11021a9444941a9875643343858354827304241598009027233142598cc11d2612241eb81a7028a06a4845852883532df419c86528273042415981f7001204e438581fb034e2df456983390ab904e608481f70012192486681fb0add0426084800905fe04e447990d7091d04e600482ff0d4e04240d48e9518964c2410780090c9204e45a08489028a069c2b98339000a1f642f7900f1cea084c832413998964c2497588810272051410381a7067200143ec81cd0bdd06a60848e4f00124c2432781a8841f35c408441399dd6478a084c279027206a4324820f0a3e1c2c00481a713be0aec10382b926120424443891b0bdd083e00482ff0d4e06a43248009219a083a15cc51f041f0eac0fdd3090c9d04e6324800911e61d9c89c830107ae081c09c81a70e16147c35c88c901961e6209cc00905fe1a9c00482ff035219243b3820f219a4c64180820722720f5c47982af0d4a11a435c93450a7a440433785a5057207ec7fe82d50272150c1938c25147907ee06581fb234e3c941a38327122237ba15cc4951ffa0b5409c8661057248946128a990ace2a4224ac0cb234e13c479483b721be1c74144874512ea25b44b0868912e5083e24a81ff9236099a0d4c1a903fe002419c8b7d15a6083c0d3870b0a3e15767a48fe302921572107c00915a61924866820e83ff06a44ef820711e6002417f86490d4e) (ReplayFast.packedGroup 6 0x117426584d3124640c47ba826901e605d465c84552065021672384b9010a40a401f80411e6e40ac44e855d0dca46d48e78cbd016616e491183ec815b010479b80ad017705447d340ad811200fc0208f3701763dd407980ad206205d40bc826901fe40ac2dc84c301ba32e207fc4110df20b0c14840e19eba130c3878791197902ee0818d3a810b0f1c01fc22d00823cdc1a98411007e038481880bb1f4e166c126403f807e0fdc042403f81fe40ac817840d02b23dd41ef803e82b340bc0208f37006e05ec040801b009e04bc8148d4d204500fe815835f00823cdc24b818f007e35ec25f841f02b236c4059811482b3125c01f87890f1a1c9c394838b0a0a15242198159228d107e959911b196d038672380d901c10b0e275843b01ba3b82148c3f307ee038681680411e6e391c01c803708ae0384148847b07ba01dc37291b507fe00dc8179029196e0b0c81542919afa3e820e4c3e5027b125c4df40e19c8e02942bf902f00823cdc01c902907ca125c03b86e50dd646d43948cb70a0a40ac25c813c814b391c20f8ff5006e11bc80e8e192066038413881c90dda1d4490c82911dc208fc052441f87fe00dc6be85d708d21ae421f847b0aa60eaa204c0411e6e12e426993371ee90f1e2018457086e08f43828fc4875b02240208f37006e03cc0ba8cb904d2248c1a9c1551f890a56204870484df00dc46d91e3251d09060728ee0847b010479b8155045b4ab477041bb82923e9a0c4c1551dc1037606e901c81ff438481440bb8082054479b409f80923b82020c09f20560d4c137804101fe02ec2a98d91095e121c7f440bb81763dd41a9902904de40bc2b68e4707ca062207fc09f2056116405d8f7506a640a4137902f008215fc3758729047a03fc1e984b91b2215b472383e50a0e02ec7ba8041013e40ac1e984db1afa1f54158810188de01b207fc09f20560d4c137804106ee35bc89c40bb813e40ac6be80bb005e03fc08081a988b208b205dc353205209bc817803701760f741f28294817705147d380bb1f8a09bc01b814b1dc2024402891e10482046c01181bb0eb902ee02080bb0b3640c205dc1451f4e09bc8178037097a446437580bb0313010401b8d7d19763b848668240817b00f43a4409f86a640a4137902f008215fc1ef80bd0922154c257810103123dd425f92f70f5e473c0d4893f013e40c20c4c041017a154c1a9826f095e04046c8849120520d7c81783df25023f14163863a817b02f42378040817b00dc1208ee1076a010405e8f75075a16e42cd8fc5029612847d340bd84de40bc1a9902907be01042b68e4719761b948da8cb72062166c0c480bd1f890eb601b82411dc209bc817835320520f7c020857f097e32f43c687910e521bbc2838cbb00da1bdc7234353875a40ac1a98446875b01041478555095a0db41f8926686a700dc05d8037051e3884770826f205e010423984bb0b2640c2137c0411afa379a11ec475008106b68bb8e4682c740cc138901c827b11d437c4041808200dc09e843b048104f601b80bb1dc202241a99029047a0f740308cbb01b21b9491f91b508120fd4817902b196e40c480e903304e2114c9088db102c60c5a020c23d04de00dc1d687ab1c8e40b411e83dd07ea40ac0208ee1027a12e425d903108b606242ba404180a201040d683ada05a0d4c814823d07ba3dd420483f5081a40bc8158e47097e00f411c878d0f224464377893f0e923e9c6748fc486a70ffc11e431788b62072125d1130af108f618b80410496147c25c823d205200dc9348e47007a35f41a9902b078e1b948da8cbd047211248168fa108f50d4e28f926908b2253405f82b11c310c5e18b8fc5006e49a411e8d7d113a1a8c46d4317806e49a418b823d00820d4c44e86012272336a1a9c00902210c5e12580410a4d092e8178041180e374c81780410e1508f611e8041062d035e06b860e847b08f4020810101f6092c1a9902f09d21a3460343538496010424d85271afa1a342e891c28497010407d8f75047a40ac02c824b0a3e40ba125c037097e27041f1824a847b01640208d7d0ffe0db41d6842f06a63e9c212802d01fe03ec7ba823d0b6239f48e1868b180627a211ec36d07660f5c1ea9207035640b425c80d3089240c449f852f0e0e091420f823d107d109678c8059084a1ffa1a9c04106a510961b6886110620ad21a9c0fd062f016408d4295a4d2391a05dc7f11c8d010601b8317098e40a4212902d06c2010446d91e3206202ec654889d052902ee818902b092240bc1ef84bb058e270405d8fc48083131c212902d06a60f748148361092212e467a88c91dc20104218838b0efe1cd48da86ef047232ec81583f71c8d109618b803708ae11ec212826e86a715cc1a94425862e00dc22b847b098e13bc212921509d600bc257902b09a212e425f84bb1eea18ee9bf903089a32324770902b07ba40a42068e47206632ec22986e5236a36c2263c4ad051d092e0408e46846b3fd4723901d1c32092c11a447387c604f21fcc3e3097e04f609e8cba878f01dc1d3c0e120390d4e3ec9030862f155c14742e3881a0212147cd7d0d7109be204902e841f46647d340f18816021601b8084817b05540a580bd1e6d035e2eb8e18817f0fe426884c7184102f66b68fa6813f35147d34037a06603b472380e91dc200dc06b809f01e2)) (q (ReplayFast.packedGroup 6 0x182400180df0192350a06fcd430c1217ec00185b325920f642a992ab1a6248b42c980df050216cc29485d881bf48b430386090e1a027a066d2f113b900fe14483508007182406681e51a6217ec2d98f850d5632b42108f3303d2181c00483970bae000c19c808305fe00fc61680df16fa0382001c3391e66020c583800301be0014070cad71cc1037e19c8a3104da398483a90771df2415c1f082511ccd03362d980cd0bb1037619286790f0e1a74406861d0ef617ec23780dd01be18c47478a8081bf2bd431c8af281bb18bc31b897681b706742a340d986321c4a05ec51504b6046426a803103ba36d205dc48103f5008601092b70bbe02ec6568d39017902ee05d8021024214cc08c887b0bb20e740de402181b20be42fe802081b3079405d87bf01b2036c15981e103d220b42eb8651274e05da06dc60903ee088c6b885250341036665680bd867a167a05dc4ef0c0e1824677858f0c0e1824677855311e602ec1598ffe8177181c277860919de154c47985fb069e284498480b39a861ae480484130c7e1a7c1df8c36815b088c6b840aba75a1784953878e814b3374271409f86fa049480083e121521afc85540998b6e3dba042ce651cd901fe3db801680ef07dc32e40458c1a0022021c5a702bd01062aa806c8073009c0168918806f030c0c2810d0065005e00183f50071000e1718e4700720214816808f00823cdc0219029000612e400b9031089a00dc1f2902f09a63dd4079817502c6037a01bc0172062000c0208f3705c6391c01c80370812446437583a723a100de00180432052010479b902f1a9a04f200bc003008640a41718e470072010479b84cb09ae40bc25981c88007000c7e28017006e0c0c8184017807201141e9837707b2010c81482e31c8e000c7e2804107ca40bc2d08a73002e02b201bc039008a0f4c00f82e31c8e000c7e28d7d006e32ec77088190d7100de4e08085205a113401b804320520d84372877d013100de01c804507a6007c0219029010a40b401b842f0862028c770404588b200e2021c039013e0b8c01c80370086029446d4043806e00e49958ee125ea11640018fc5008210bc0228f75017a010c40a82e30469011601b803926563b8422c8085205a40cc227804500fe40c2022c2e31c8e03640208f37075a02ea021cfa511361f8a01cc0390086000c7e2817b0082204a021c0031f8a00dc01c817b0346010495e4039a0563dd401c8043097e0372021d02b010a40b41b1844b1eea01dc05583c900861c1c12280db0839010e042902d20563dd403b80ab04720f741b1844b0072010479b80f300ce023c01b9333127e4ca415f8fa7204e03d47fa8043008a10743ce86d10366344c80d4045810a0112055c0411e6e0214816836308961e243c6824522321074999893f26520afc7d39027008b344c41f40399eea40ac042902d00823cdc7238039016601140558238808b02cc02280411e6e391c03b8f7501e60214816902b06c6112c04783dd206601fc81881751eba1c1c38782450f2210741e4863d01bf0e9c65c407f80063f1401b8d7d1d6e01fa059cf75205612e426184bf206202cc817404580823cdc7238f7501e60214816902b0896000c7e28045205102ce00181fd1f8901de0208f371eea03cc042902d2056112c0018fc5085e01dc81484311dc203947238045913a0384818817f0b360c5c0228cbd01571e343c891190dde02ac91140779eea10bc8158c4b1dc201dc0d6407f8b36478a03bc085205a01dc1fc902e80ef03640208f3701e60214816844b00063f14047803707fa16848f1826f206205d40b18cb88007000c0b58085205a010479b80b3205201140b1807f01e20f7420583f31c8e40ac06f8077247e1372078c0411e6e06ec07880e3203903c60a0816300823cdc042902d000611340b5808f01e632e425c84c320562bf401781448133159c20d407f82c6021481680b32052000c226816b011e40bc03f8e4701320214816808f016640a4001844d02d6058c03f8e4700823cdc24b836107ba0fdc163902a81bb03c481740db8c7240ca05ec4d325e9027e25c92f4800702148168003089e40ca04cc041013e3cda001c0032065012603080488007010479b81890006312c8144049a3221d22001c00300c63dd40208f370292083a001c085205a023c04c902f0006409c0b4827d00fe391c0208f37017a01240c440bd810a40b40478099205e000c813816904fa01fc72380bd01b60d2477040bd810a40b4047816904fa01fc723836100823cdc24b804524221e0c1c5842f0862090203fc06107ca037c8c880bc800702648179031006e062c22d884b203602cc81480031c8e01841f280df017a48fc819820302ca059c0a08fa6800740cc0599031031600dc22d884b010a40b480d86192052010479b901d0dee3fd46c581550e7a3b8403f8003085e0392059c0411e6e312c0c44099813240c405992c300823cdc06e809f11390376818845b0166165c01b847b087e0a3a04cd03101324b0204fc155013d0266961902b010a40b402080991e6d02ce961902b010a40b40208f3707ba165c2b980998972133c11c80991ee902b6300851c80930f740244099a23649da042c085047a3f12042c03f010a3b8422b843b0529021601f8ce5015a12e404c8089007e010479b80371c8e03640a88fa7010a) (q (ReplayFast.packedGroup 6 0x8c0928703024104964af894700460064004894b129a050c4ac87030c02254c4ad8327024a255c8fd854b0ac213dc27d4023803200244a5861b05f204f4300895d12b6251c343814312b218b40a28673064e18e41e6882080330064306895e803300641e681450286256434c807b05ee20143e6880b0c661e6c4a78cbf08ea254c4c4895723f6398a00cc60d12be0f3400c814312b201ec1518805100619e40a2814312b220ec7458f830c6625144a780230eb9051618c89488287000c3038143051618244a6414392be1a84405879b12ae18240048141a3f635944aa413d827a34b44a7413d8c0e2564339860112b618344a687030c66235c3d1813d24da255209ec2fd12960c544a44125824a1544237894e824b0c74237894f0f9618344a641218c020be42a7411f872216c4210411b8a2a096a01cc01b0071042e33e833680d319cc0344109880e17fa054c48b015103fe9a1810a81e71d6c60340dd80b641f2064c50b227d02e630389c68167328c5b940a7925a1bc413040a38f86267a049c3a30aae20b47cf406f982e0c6c679877280c3271c0eb8966809f0be434782a321ae088c7e08cb2807b14cc8c540198032146401e806112f218d40274061807a146400c89d1141e18cc23689dc807b006428c850b13ee01844e88a0f0ce600f450040618032146428a8fd10a1627dc504856109de25e418f8609141e19cc3f7404f8c12283a01ed13b134d0086217814e8033182400c84ef0d42200c010850b134227c43da929f13f500862368021003213bc28586a110161e6c40187b50fa201b40e98ff313ea276c26f814d13fd008600c84ef0cf234b4609903b133a349c4e9401988da14543048a0313aa18cc4ea92b9133d000e23780030c120064030803b009e450404987bf03ca00845ed80f31f2e03740df402188de000c030803b0c1200642e9804f004200f404987bf03ca22a40f4815722820ed40378d51182a046c7cb832b084200946734093801207948ca404f809e11bc030803b0bae00f41da80190bf61b2c3048021000600240f288a91e52029c33580a301263c640ce40a78d5e19ea051c003004211bc304801900c200ec2e9800902ae0a8c0f288a903c207a401e83b500de028c6a8890b0236051467340a388de000c0308609001200ec0f2804f1e5219ac338803d0cf21a8405188031a460efc99e863115d5013e053806f004213bc2d1853d0d6e11bc030803b2116174c0e980190c0e1824001800903ca0cf40ab8f290842013c0cf839b01ba1f32053c06f004213bc2d1806100761824001835903ca3ca407f40a3800601842fd846f1d1618bc5d180dd17a9018603086070bf60064304846f0006002450989bb063a455c50889eb0c5e18e4340867505ca20843c0832514fe16ba030c607009311bc4ee403d807a18242fd83b30032181c365806f08de008400184792612032466d85d3003e028c7c48de707663e2402490b90a8624b41ad801702ae264450881f312bd012689c92cf055a4664711403d8032181c365860900de11bc01080030afe02cc7ad80a70076175c845803d1cfe3a0473b8df3018a10c428089ce807b37840308feb214a429c851906b21323c1c0b5845504e20f9401e8089009101860628c2d19ee01843ef83e523320acc75e8f4c80c3023c6f0806121363c248548fed215600f4218816b0d0609c48e0814305122a92053c9eb139a2774053895f070239fc83582132132175c80a40b38d9618fc6f340ad801241ba00cc0b3003217643318d70803307a40018f5b0d9600640488f891ae1006600c86cb015a02cc2a989b8803302cc03780210aa602e42fd86070c12006412385d910f6045c00a40b380de00842a985fb0c1202e498486070d9611bc2eb803b01662842062c9c3139610544de40b98aa614242d140a794da284a00cc0c50052081401580c707a602e400c80810076250449388a3041a23e2037c06f018e02e42378003218a164c35c866300fa13840c586d3021222a2037c6090012164c234846f00de062c23f406f908e181c234847908de164c30485fb0c0a029c00190c5023e01bc141847e823f17ec8718f890d7101be303846f0b26182442384690afa11e42fd8605014e165c00190c5023e0734365806f0da61ae2037c07d050a01bc26c8c6e823f11bc234833908fd042623f884b1ee1008623780208207088408440ff8aa614f48ff8c5681e70c443e6402181e60084304933901fe3e2487840ff80063d6a079d08b0041013e304804f17ea19aa010c6070041032666d90e9019103c683c907707c6398206fc6811d9903261bc85d88043182400485a108f20b9c0d1817d02f611bc01d86cb0c1217ec00186050f82032417f82a300423c5c8ab82050b22032c17a86950e1900866d68020819300ec06482a324aa0bac6a785d9040a008484140c9841238644af4003a38a000a02ac6810ced000e06481e90005013e0788a748007037c06486070c1217ec00185b325920f6401d85d91f0a013c02a83a90e1a148c0ed40df8192079c2d983550bb1032630480830c12181c06480df001217ec0e785b325924aac00183d906d23724079803b03a6259c338821d023e26f2079ca1118022b9c5e6809d05123bcc77b85e11dbd03c66008ae7179a02741448cf10b19037e30385fb0c1211e430240c98c0e) (ReplayFast.packedGroup 6 0x5de6e4862882d31aac24288f70b7e170470f8d6282cb1aac24288f70b7e0a8c09b80750d2a4af40b280270252354417d850b07aa294c0688dc91a560bd20b2c485054601d434a8e1f05a1058e62882d082bf299c0cc8aa682b3100c094869502bd05360a681290d2a05640afc3f125890566201814c829f299c5278aa6829b006c013802d029e05643b58181029a0acc6114159829e08c434a8129258a0acc0fb8150829f00bc0a78117143d054624682ab093a088c2fb414f8036020c2468129055600bc34a814f118e127411186590591053e00d8083091a04a4155802f004e00b434a8d632266053c96282c1046211846c68cb103be48da0a7c2f9000633ea026c04d044505361ca85d5121505268f48d4e828304140a292eb11020522082c485231613a40828140829304b45214141891a00bc00d81411a9905162428d4d09d2161c27340a184c202820a1c5d71b4104b600d801f23d604b2000c0010486201a0a0cecf0ba210d209fc07b167d02de05b88510d42200c3e88c8b07d63e2c34c8217263a2e2c20c803b0c1204640f0852504ed02de33886a1100602dc09f831f1f2e18c463e413f95fe2c0a05bc5610abe02dc8e98c74815709ec055413d83ca0ad2093c40f11e634d2092c4850c45048e17c860d0a1a0352090c965033225c2088c68d055e0dc41708cc51f6d043618d86350e8222ec93740ff81fe180404940ff9346044407f8681021a13bc062899f133a157c36087e910510446062899f022214fc4ce41118222265c4d18639134a048c04986071342169c11b860d007e1a0408680c5133e04843e387c50fa2430c362832119b61a9c365801906ae264c0d381991f9e38bc7ed821307c21732090c123021a13bc0628589133d04464d180c5133e024c088803f0c0e2684232899b021a024c2868999018a267c289803f18122672086c0c5133e024c0868993234206648ad897b024235fa091c0c5133e04862af899c8223183404940c5818a4684086c04501250316049860d007e000c4d0810d132e024c2a887cb018904360048093219a1994355865b04f2088c353861b05f2042e0da82d4818b18044d140bb8aa638e489b40938126266c4d380bb0006267c05c89a51a621044085899c8177024c4d380bb133e0c8c4d38c13133902ee06289a50176200c3da8093133626742b38ce108de265a062c6ab1342024c4cd89a70d7243342a98997027e2662049c0bb1006024c4cb80c51342269c3388003133e1c4430e8962817720144d34093818a26844d38093134a02e4001899e812703144d085b30d56024c4cc89a7100a267405d90cd133d024e06289a1134e21241d18123090a155c4cf80b9134a16cc0938393255608dc0e08092818b269c40288030fa2212403d82a3018a265c03686331ace074c4b18ff31af207740f189a5058a268a062c9a700f60a8c40288030fa2212406283a52342002417b92b7037232fc0d781d303ba3fcc16289a4818b269c402880b0f36200c3da87a7018a2664798862d134a1aac866899f243e36044ce40c5934e01ec33c80c51d1603fe2a2899c818b32fc2428695054621243168635134a258c355813700ea24141688117025203fc08640b99ac2044409080b901890486090862d0c3a26844028801101a430c3bd8d15136a00244fd86030abe3db45054121824235843e88ff303a601ec33892b70a96468439141219ac2044409089730ce215fc42887230f7e3ca2090cd610ce215fc30e8f8f25762682088c67123a503164b789631ac214fc2bf8111018a4b32088c53f1f0d031634c86710afe140c4f6803f197e1f7495d40b98abe19c46b091d312dd01860ee8266807f01844e380030172273400489a9007e25fc0888404807f006400489a90172273406289cb00c2271c2d980030d56215430e803b0842044418e896719de19e401f40b981720186090813d139a04940308315132901862d380c513961aac35c853d00c20f9c31989bd219a33144e289bf138613244ca406183a604f44e683430b8a19cc06289cb0d56006403086b90bbe01dc29e897f1f2618044ca833913920c543c58ccf0c66171c10989bd04ce1114737413d8b8a2014400880d21861dec00c8699018a214c4278995062a37043b88f41235a0a1c146845502d61c0439d86450bb6183a07ccdb924fd031607c80c50c72049630089c8820718c408140c5824a00244d48995064a0c5409e89c70c5a19cc3088077149e27144e185450276247497c90cd018904f60048019024a01844b389c713520a241808994824b181c07c4121801226a207cc9cd0ce2002400c89a9063a201433c8803101a4cf43bd89bd01f21dc44ca40f9801226a418e828912ce18744e3862d08de303c4e240238cbe121430d86a88033008c3008019125225440a2814312b2257c40287cd100618cc31687b5129e25748e2894912ae03e44aa4023803224a44a88145028625644ad802312be1f34241862d129e257435590cd12ae095460989548047256c306894d0012252c0a18959003225441c28929028a1f2c2c2894f12ba1aac866894912ae13244aa40198286256400c894d00462014406877b1002430c40180091296051441c8835024225248d68f411b821dc422a8191032e09c423791931ace253a090c699100a202c3cd895705160502011c14312be)))) (q (q (ReplayFast.packedGroup 6 0x49c48740f581de03d4089886d063a049c6a1855310b9044e073808b011e0224474812b0c66345c1c481130f7103d601290cd10b103be045808f011a03d43f687eb0eca1e5c098800301de151468b812b063a187c6d4862f08de240a095c02501ce35c447240ef81ce022c04680ee81eb21f409580f50263022c047892f0a8a345c29d8537122a24842ad80370d9103d6047808d01e904ae43e808f011a1e5c001812b01eb188407a412b804a039c475892f12760c742a286730e4a18cc866890881db039c42680e71a3e03b438a4127811e0224319838905ca044e3b681f4821b19cc42040f7811602346ae40f58c0221ca076c08b011a48f407680ef91ce357446640ed8f66022c0478d1c804b00943d840e7808a21f2060c0ff01822812064c0c90c1e457407380c9142203b423a865b034e1ae4254857302e608ec7f08f6317d903b623a915d0192284424f82d3064205cc7af40e7854612da072c027005e1d740fc40c98a9e1a3c8ad860d024e088c66a80c905460524174834081931c0c1518dd9054d030617c8a11100a20343bd8801218621cc0608315235a1dc47a08dc108aa09c4071856510de02e444840c185ee26da054c6350152075c18f82170f9902a603d831f0c6a08fc2e282290152152c15180c100124af417b92df1b7a3e2c29e807b1eaa193434e88030fa2173c1bf8cf507423222054c07b063e18d411492b70151030618f8635045202a64028803101a1dec10b8be3021a0a82010c02103a602a431980c1063e07b2060c0a90c6600840e9855104520c744b240a981522c3456d848f1832271c0608d15159503063ba927b1e6a180c58840a98c6e10bc052cc4102c101861f58ddd00c202945f98aa912d22c5414482a1220a04d2052c3eb0f8219cc392879b014a2c2c5878adf033235942778d4d13d9029633980a509e2053a052c3eb0f8219cc389876908e2010c50880a50c062f32052c7c10ce61ad43bd8427054101866ee87c1150601846268bd915ee19cc79d4097800611bc02bc0c1008e025c7de80a9034e015a04bc0571b22069a02bc03705fe03040238057012e3ef405280a9806e0b546b840a5806e029204bc057006e3644052406197b206646234057818202a402380371aaa015c7de8d9100c2271c5e480e500f618cc3ca4061808e3ef46c8809708ae11ec07683e900c20dd46b140579fba02a47658d570182011c01b80c91fb6054c46d918501da099c7eb8e2f00ae227c7ec8431026201ec35c8c0117b212a41f28c5481933f740548ecb0182011c01b88f3076a03242568fd907d210c4072c9c700f63002064cd570d71030601b80471136029417f81a720e2331c19f80051fad02a6135803705fe226c023803701ca069c62580a51b9a0fa407488da814b109c03d8ee48123039c1ad404787fe142c01b823f1b2231e406480470562387c052809105fe08943db875d079602a419c826d027e2cba054cdb325ca1252052ccf518f2011c159923101de178a048c2b30225011e67a8c791192099a01bc4850d2a00dc1518179008e024465f850b014a0e3c05486631d9e10ac03e80f50d2a45ec198805b0d2a030207ac05b0d2a0634060c129030a0b642da40a9808e00dc15181790122029434a84850386142c558818d0252016c1c791130fa604ac6b88578814b142c34a84851b2233d463c86b700ae070c05480a5147d02a62858485031a1f4c6c781290256092a048c179012205a43074091808e078c0548cc5006e02a434a82a3090a363c0bc8ea30182011c0e1809101ea2fe4889871a81eb03dc131409181223c5413f9121222a3542060c0a9054617b448240a9808e00dc24286b7015207dc11180f501820acc25a40f5808e121435b81f7044603d415982d7261e12d207ac0a90cc61a542fc40c18cc61a5406080f5044617e416b82dd22a102a61e78e1f090a011c35b8f9b0cc60a8c3ae81dd05661482023c04702b24adc2858cbf054600dc24280a9095e3a941c78cd502ee058c132814c82ef1a540c38261201208bc03e925105b20fba0b1c03702f20a8c34a848502ee2412054c04702b232fc01b8695090a1adc0c040a581524b9c05241598a1605e415180370d2a121469e816318f23dac35b839f02b209945fc817681ef1a54094921b05e9011e15182bb054601d41518047120a03dc132817902d2358c2de860e81ef0a8c023890502f205a42dd860e808f05f42ff81891b2200dc15f84b908d6184c214804700c6063c1ae91cb0f62100449b80f70e0e1b340d881b30a564764298418f831e1b1c03e845b112d063e21482230d2a121427686bd224e05d4795418b80fa0b5c2fc418984ca05e41518695090a12ac274934b06da118490383af029a485c1308281112e062c231414d890a0534444418582fe0dbc83d41818846061a0bfc223233e01f20bec2a300ea04a4132817902d20a8c01b869519aa183c16e919f09262fe403e91270bf105e61518d59054605e448281e504ca3d9a0bcc6630d6e37ec75f8fd50d6e3afc3318dfb054605e403e81df010635647c4825f0bba05ee10d86ce82f3077c01b81e5244d02061119175010105de2e18a3f084505a6286915a82cb025c0db4163871e31e201bc6ab0d2a1214151807511ee04dc2e085bf02d2226c95e816502c604a41cc8037049a05dc17a8d2b0c51) (ReplayFast.packedGroup 6 0x16c424d8037014214ca028c73705460024355822301f20bd415480cc805f007c1b687370546002401780510252041c00786f90cde0aa403e4051a1ae0db439b808109b623dc26986ab030900be00f802f0bd645e2017c01f005a04a42bb866306da1cdc1518009018e00bc889402d803e0db401685bd19b500b601690d706da1cdc151805100ba020426d84d3030a19ba040c00f01a204ba02ec029003a0db439b82a301020f5410082f105ea033402e88ee810300b4014801d06da1cdc151800908ba0aa403e82f505de004c10082f907ae0054482803b076101760168029003a0db439b82a307aa0f4c1008bf905e20ec417c801510ca00ea028c01d06da0a8c02883d507a604dc492405188ba1892021d0cd0a4900be449802b80b2177c837401f808600bc1bc801f054600ac018837500a201f4485837711124c22028c04306f20ddc00f802f005600c4151800901060144040890b11120aa41ec4051805e0a8c16d82d919ba10a48d2840101b21772024c3d5242e0142021c04908b22bf466d8279019a010c028c2a3222a136c2f993248087023c22c8009067a012466d827915fa0334151805100ba010c0c18097017e028401691a4817f00242d4409788b2023c02188b900120cf402e804919b60be40e8803301fa41ba021c04908b209e40668043011e1164004833d009201443f9805d19b609e457e80cd0e6e0a8c00084f30bd63eea02ec04908b209e4066805d0d71010e151804280bb0024024808f054611640288afd19b60b5c04b87f304f2033417c805d109616a488a80bf090a032c15980008197032c60380410029032e0658edb12890176151801d05ae002419e832104f20be4073805d04ce043c27986ff01d215542938c0701963b6c8fd8a231432056c50b40e980da0052073c2790566039c8388de70001039e17c8e050aaa149c000409780364692028cafd00a2116413c80cd0546025c8d240a186d616c40f5405188b2002419e8cdb04f22bf406682a301ce03a402882b306d61c8405040e985f2002457e80e7067a0e64019805320dd039e22c8279019a00746fb40cda42e0b642ee8429019a100406cc16d0d9d033692d817a811f09e422c80e9011e1b4c90b4097891a06a2047c08f19b62bf4151800911964c9426d81a8811f17cc66d40498092336c57e82790446054415185f51d9246fa024c73719b62bf413c82230092002419e815105463d4c26d808f11e20ad2047c0091c4d01261518d4f00920bb2045c517004635ba042c9b1033227e203ac075105901e60d5808480df0bf4300807e80ab31ec51c404989b617da021c459017e3c9a01ac6850ebd005602489eb0cea010c01a86ab0c22005411f80ff011626ec1928249003221e400190cd1402185c50789dd0276043431981c70eca4c842b4856b061a0c3c143828d053e1c22024c04303de00d2021c01501fe022c4dd832500aa27dc0248a0901fe022c4dd804313d50156504808b137601bc07f4035802a03fc04589bb064a00d44f5804913ee0154504806f884e192202ac08b01fe26ec1928015006a27ac02489f71426000c5078a010ce618b489d4049806e025c19c82ff034e109c7eb4035942600d4504867501fe022c4dd83250092283c3168a4e8093022c2fd8427142218e402a40358cea03fc0458249140212046868048802b00d4507801513d6022c4dd80ff00062824021c4c9140100d600a89eb011626ec00c80ff12f23a3c3b980790a82280200ac08b1376006407f89791d1e1dcc00a8a0f0ce618d47508a00802b010c2ab8979011626ec07f801910fe34cc1d181d303d2078400a8103006a045c0b28a128087022c4dd801901fe25e4144832513ba18dc0218a0f019a01bc10e82b92556284a046c675195d022e045821f1421022e3df8a0f0ce602344ee800901fe00642ed86810b4e023c95b899103e6022c13380a7069214ac35c85ef0eaa1f441e2845f08fa0ffc0a389ea81171efc046808a811f1efc507808d13ba18cc0e98d790ed202344ee87bf141e18cc33980ff0aa20362046c0091402023465f80e71322023c95b40e781fe09d42378a08811f002415182f70d2a127c757408d940203fc09d8545063227dc72c85350f7a1d94442899105ee4adc95e830923964be47da90cd0ae5022e507804392f200640eb89dd0ce6154418f85831376002430180431421021e17f8016804b0094401808a804b009434c80930e7203dc043808b900a0092043c84d0f7e200c3da87390fa2009404392b70119021e01280870116023603d88c301ce2352045c08b011a0bdc95e827323963eb2043c0090116023c04388cd1a3a11d44cf4087804a021c03d80e71185021e6a1853d03a60024043808b011e023417b92bd093e0ccc1698321061e0c4c35886550cae172c29c892a81cf022c0468d1881131a4c8e1837b00650096073884d0112009441e408990720c740458089011a0a2407680ef04ae1abc0ae87190ef20a82076c19910ce03b40eb800310d903be1a28777054103b6144831d0112023412983450eee03b4057884281db03b40e985df10f903b643e868f063a022404682f90546181c300887301da18d42d382590b9503b6044808d11320a241298743068a1cc43bb8215258e0d2a012c0ed10ce000c07780f51256039c473831d004a350c866855311f6)) (q (ReplayFast.packedGroup 6 0x4c4c5f88eb9043a1f2434e401180ba0c9c15f807b02ae19fc34e87871ebe200440687530ef60044887834a802309c422a83270c223c340b580e30c8a1cec396800f00220194165405d857e1a642ed8a6f00f619fc34e880d0ef6350433f869d101a1dec400875310121dbc19387870c823d7c49a831d1e1a0d2c0c8800723e62a840f991b70596195414e8f5d0bcd016e071816b00150166088861a80a341e40788e6107ca43a483a404f8cca1aac08540498ce618d42444041801200040ab403983e6021a017c1e50c12181c3df802f04ca261400082ff027900be30480010c0e1efc17f80030bf618245da802f0212182430385fb005e005c06b803b0006181c2fd80b30f7e290453384f502be35fc2af8346805f181c3df8dae805b140c27e8c60805318340004027800201ea012c6090001007e0128aaa800f0094003401b804a46ca009c0250dcd00460128930801f0094380400b804a464a000c03f002600042ce801b0d71000600882f90012330c013801105f2000415980e88003004417c800920de004c0058e93004e007c007801b00220be423486b90ade4d1484580290fbe46640004029801600a47a881551e05009e2378012803f004c237801105f2004c007801b003e009c05684690d724d14845802d1c6237cc0aa8e02805b0f947f68f5902aa3c2200fc01b0026004417c801f004f0acc23780030d7235c40208366803f0f7c1f0801300220be4056846f1c0e422c6fa801b002611a435c934502aa00a200dc00b001e03ac31f861300360f7c35d401b8d6e1994009801105f2002c00785970b4210b400d8523096a0acc08080148037196c3328b051aa213b48b7817f0802220c0a584168027004417c800b0012004c33286b7003e14942938037096a069c15988f3003610b200fc00b00220be400986b701e609e435d401380220be4004800b0026007c15981a7005a00a401384271f321a847c588011016430c3cd802f0946278c01c862b0d7217ec21c80c11a62223405b92d28073002421386a110161e6c25188030f4e3b941c28498805f002400882f90026069c005801f056600b40148427001e0a8c01c802f0c1e00ac86981dd03c6387c019402f8026003c01c80110012002c17c801f056600b40fb8f690186031c19e8579013d00b66778d4d180d009e009800f0016004400f81f70012331c84581a7056600a48fd80270bf636fc81e9060804f004c005800f0022007c0fb82f90012069c01484270d42200c3e890712116074c1518ee50c1e00ac7f98fc903c6387c131888d058a34ac850809e803f004417c801f180e004c005800f0012069c014801b00ee009a014c00b001e09e409c40278012069c09c8427003607fc036401f8026004417c800b001e002474a81a711e6007c6778139084e3314036401f8d2a121427492e709c5004e00882f90016003c15185250a4e00dc48280131f560aea00dc427007600b2009c5250a4e13bc0fb82b31e1e00240d3907107d63ccc0e980090ba6183c030919d026e19c401086a101b6463c94140118016003c0048011185a004c36b83e880270044111800b001e45740098cab0bc9004e005800f002230b4277822319aa002400991fb003616040908d89049e0a241288607137614947cb88fd023d006e009915d0016003c0088c2d04460a8c35c84a91e32147c2938c690c0206ba009c00b001e00447bb8c2c802307dc66a400b803617ec00d869321ae004400782a30012004c00f82231a6a016407d82e1094a19bc0058888803f003c008801b00260a8c34982dd00520dc400f82a3001e004400d80130d260b740148e4f0575007e50f82ba80271a4c00982dd00521a4c1518371004d004e02d869321ae0a8c1118371028603947e480130065006e004801f0036175c30380030076109c0174043a20e0aea013c05b0131007e058801b8c1e0be402787030a9d004600882f9003e009c00d860e805f00240d390d7085a1ae4256843f24d5009e00f801105f2003c15180090d26009c8378043264a08042fd8265005e099c21e807c805f0dc4017404385f20024837869305460b5c004833d0bf617e433185bd06e600be6b182e0804f009c00f90d7001200bc2fd8766805f016434982a3022e129401782f5067a066c444402f8d260a8c10086fd0bda21c4812866e805b109c015c12101523b92013c05f003f004417c801f0d26133200fc01105f2133402d90d70546175c00f849b075632cc06e84411f11007e2eb800f004e077400f888f086e4baa013c05b044e07ac2de85f8803f00442eb801300b60acc00782a303ba007c97588930926062a00fc2a300ea003c00f82d7004e00a633185f8804f0be401b80431681007e17c80371682149403e90cc8027016c0148e1f03d50046151800900221a4c7a982ef067a0ad4100869321ae088c151801302860a8c23b80e480230a8c00882ef0d1e133499f40118022183c266801b80760052008c2a30d1e0bc48bd85de801f00bc016801f21ae0db439b82a3001201440078011067a224c76080328023007c1b6800905461cdc016802f0022009c0244011801e0db486b80510e6e0a8c004830700b600aa007c36d0e6e0a8c004801b001e034c154801105e9006e1b687370546002400d802781a60aa41e8914280370db486b8051211a006c01382a307aa) (q (ReplayFast.packedGroup 6 0xacc036404d801a283402880b9001a280a015ce1f00ed00863048038801b0084034802b009a19a4336806d001a077402b8626801b003440288030fa201a403681d31fe649ec011804f0ce22e34035400d801a01ea026c07b009e18cc015806900421714402803710061f44151806d03a6172c6bc85a500b245740648693009a0e8202cc0210056013c319880510061f4401c800d00d201b40e985cf06fe23140d385cb0b5616b42d28d7907ba0a8c40087ad218600dc15f82b3221a12cc76886b7004613bc337869305be0e344f981731f9a406405584c4809b01343374057812a01d2027c07b00d2008402780611355013e1a180690056171434c802100ae013c02c83251d1a017c01c85151c3e02ea02cc04f0d5600ac6b880690056171434c80210686015c5cd880510161e6c4cf856109f23192027c343100a200486188030fa201a401585c50d32008402b8051009e30d4622833b1749013e7f981d300d900ae03d800d0056013c319880524f619c4011885724d9013e0158039009e11d44f1404f801a00ac4d68069100a20343bd8d15173100ae402806f00b201a4006802b100a200c3e881d3009e26aa037c02b100a200c3e881d3009e014403489d480b3202c3cd8078805701a4036400d80d200340108e1f00d24af417b923104be0d5c8de8076804301bc010807b0b8a4adc0dc81f90a2216544bb802100f6201440187d11fe6074c95b40218b8a00ac2bf80a90072008402c846d158901e627f857080b300ac2bf8039100a20343bd8d1508da0162037c0510151016602c80a915b2201456a84df100500ae02880590b8a02a456c899f00563702034c46d00710176301803880b31a6404991a9220501560f581c50c4d014623a8038809f18cc04d404b81462faa020c04b003100e600080388077267c6718b6e807300e401d81e90082002434c803f0ff2175c2fd80030356203c17f81a7002e36241f491fb071a084403c403980f600e2024c55f0045002e071800a80730024008c011131500ce03385e6805f000406a4027870a00fa011c0270c1a008a013c0270029008e0138023002900b63398633021a437c61291110dc2195450d4023805a27ec011803f00de0c144f08ddb13fe1aac01784fd13f243344e980690c0227f2017c06f0046278400c8305007e00244d88ddb13fe00044c38327009225bc35585c90c66274c30090cd0672029c4fe81a7010a07cc7e34023805e0024000802d0c0200cc09180d50d4a008c02780391a9a0abc48f812480731a9400080d5024601648838b41020a051415d8dc706da04b443040338c0200bc0048001007e00b43818eb50066022c28b846f1102448c19c820700a2386451840338012069c2b980850fb23f82017c863000200b401781dd0072358c0678fab000200b401781dd0072358c06782b3006600fc016806f0d521ae4345853d13f6274c3e589fc807300b4017803303c607744168039096212cc35b80550d4a05c202ac57b056d00e641687e70012000401f81230a1a34047138573019e1ae425389fb13a600143ec8383212500ce0f181dd105a00cc8a48b4102460ada019c0011ac6033c662402f805e0ad43338cc5056a0a9415e81870b3212a46a1402f8a660024000812301aa1a94011918b009e3314019802f1d2900ce08c82af116e143c66e8a28805f14cc440836d08a200ca016c02f004e01bc303800316162a7c6468fd10c1200fc000800916da3fdc5f48685210e02bc41b81990aca314c3b987750ef21dec3ab879b00720154630802d0659015601386070bf6354c69982b3068e01fa01cc7410e2e2c2c1448c3f04160274388808d026a3aa432581d5022a0b3a013c039000211b4013403980f600e402a8b69176e0044989807c80ab1824044403980f6009c040867114962254511805514722a6414c803b03d207840018a97042e3e444458a8f153a1aac2d983290c120dac7c28038804f017403681d3010e0fac0018f1d1eaa009c3018fa2810f017403787cc80bb020402e80870002022602087f90071021e040860900b90206043800108ea0202043c0810c3a01bc03d8b69176e2a6400893130012323c04487611f2a021c3e68f1d06163de2044cdcf16d1021e10e86151d723242040c61d047e19e4037808100f62da45db8a991f1e321c0088299065e4c4c0048f9118e2011c62e84ff03e242fc6c186dd100620042b187390ea63e541668615032902060408343100a20343bd8699010a481404940819362000417b81a480730024000803f00de000c2fd803914be2a5c8038a3880731874402880d0ef600e459c8abb216e2d9a01cc03b03a61874037808100720a241939005160500e634c803917cd020e2f485e70d7e1fd2040c805101a1dec43a90fd246901f610f8c8e80df020c18e831914962e1403e8bbd026601bc3008a25164901f618c8083176e0c745c288cf01020c7c358867900f64af495b81b903a601f40ee90d51eaa2eec63f85a5177202243124083863a020430e8319170a182c5de4081863e0c64564407d900a200c3e881d31fe62edc30e8ac880c301f417b800100c209cc53c8223219a069203ece1f0d5601de17b80010d720d5c221833508cd018617b82730121017e3ec8f5e80bb1f94115863515d9004615f807b0022443c5c48299057e055c33f8a61167e) (ReplayFast.packedGroup 6 0x4300020034023804100120064026804b01fe003c02440018082002c0008047001a001c006898d01fe01ac01a813b00450006000800d000a0184340800300d220ac18e877b069a11bc02c4005808e0034008898b001a009c00285a70022000c340800d0d86209441380550fa21e9406f8e830b99003e001800e80170004009800d000a011c005805f04f2003400c8015004e39bc022803919b6418c0188211040e40d200ac011001a262a009c013001a017433a8047141626344ec80070d0a18cc2a680ff062a2082005c00b0755000600580008027002c4f34011800607cc19386470db6209c32a83c2801f169c14940078006001c0208a0b001e281402e80430016279c00a80270079003e00586850086194c13c805d07b61ae4866853d052e006402589d900d600b2005c0250051001e00180411319000e0218047001a000c00380b500e201140178653004a001401c90210d71001e2ed8639000e003400540038bb618e4003800d0006002e0b7898e800700640218279008e00340038639131e0034003898b0086002c0e9800d0006011400381d712c2176c7468207005e009411990fb0576000450f802705e5002e0058043001a176c4968003008a09e40178653004a43ec0238f6f05e6015c01c400b801a001c31c804304f2000c02280470bb611ac720800b1c7e1bc41038017003e008400e81cb1c7a32cc313802516c5002e71a85e11c7d001e0038043008e00bc00c82bf000a00940278681009a03fc2d38027006e1d3a003c643000e00641938681210e02bc0f982890eea1cc43ab87a5236e0b2c14d829d00c605d485a821901060754021803b007e0042003c007062a03fa003c0470c72001c00c80ff008600bc0f98045064e176c14c881f0c9e1d542ad87391f2a08740058b13072e3ab4313400b857e010c329827907b6098c99180531929001e00c85a7064e1a040f9800700c6019c9984007800e07cc193800f059600a433985a700160a740f983270c82190c34084b90036179c3f0877b0696004c1a6401b8972047402283b509ca156c6bf80131dad003e33985a7000e002c14e829b03e60c9c15f86390c82190c34085db0eaa1d6437087570fa21dbc415877526a2343c1a5834d051a05ac00787090f2200a425c8033007e006c0ec802b0b9900ce028840d07fe0d7c2e682131c921bc472b400b8d021fec3aa91b6800f169c0018045064e1904321868108fa195c00581f3236e193c1fd87590eae156c0b5876f0eea4d441a583b500ce0d94260800709c64834028802e8017195c193868100160b3c3ac805b0ede0194019400b808611f4001804500c60474005855b09ce00ba005cd7f1dae059c005405b8dc21d5c41587750d8a0d3402d834a802f33ac00b40038006005a02fc00d0ca5015e02b802700bd015602a8b9080d701548d0406980aa3fe2030c0551461017e02a8b3e80bb0154595400580aa001202cc05523f5015e02a85f080071a94001404f80aa26b2026c0551369012e02a89b6809301544be404580061a9c00b40118036013c008402f805e005a014c017008600ba000c0570002011c4f2400d8052000a000c019008a278c01180030c1a18044f38055000609e400082f90ca617c41ed89ad063a003402490cd0e8e2e62024c00300020be48668b4c808b000c014898300aa26b40cc831d009235fa00bc0030052000c00b860d0ca5005e0018009008609e400c8045002e0164300892c808b006413c80e10013000c022800300520012000c00900aa0004002400980aa002201cc04b009a39c401c9094809b00840268e7280974244737804b211d0026000833900120006001915b0a360002004c0090032000c300892d002e038430681f68013000c004851b0b3100260018601001101063008002801300040048005001209e400083390f6e010202cce61201a084c82b40478c0e000a021c60d00050036319800d0f3d00f61de8022806f0a6435686b103e6207c32787550a5a008a012c0030c1a143402280250c021a3401b812507660b542428703055e33740d44037807a180401b403da1ea1adc2868d4d0c0e1a340128485008e0fc4883803c806f14347d28d4d0c0e1a340a08025804a121401b869500860464001825d1046177a021c695006e121415180011a7a31e435b804280ab0114001405187ba0f0201fc3b9007d013e1dd803e809b0f8401f404b87c600fa01dc073007d00e61f2803e80570e1c01f402187be00fa00fc3bf007d005627e803e8023018c00f400d870600fa001c015002201343558003005601440348003002218740068c41001a2014405879b1dca008401b903f1716162c0254021801a3b940118f3f00b1000e026806900da004401c80030372182428880548007000c03480390c120edc02f4003809a01a400680031a8614f4892866080230084006801100d6018401c800d1c3e01bc027846d008e310481f8b8b1e6a202c3cd880121860174006869916f200ec681858a80df0134037857f0d561ae40c9855880df0034501806b003201bc98980c480df00344c5406b801a0174505406180d20edc0068051100a200c62087cd225a25cc33887ba80bf003405240599aca012a026c0210099015e2a28022809f00e408d80bd08da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37286 : (runProg 6 (evenMask 217) (s37286,get4 s37286 0) p37286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h14 h28 h63 h64 h76 h84 h90 h93 h94 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37286 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,Z7508,(R u1 Z4 1)⟩,⟨Z958,(R (R (R Z4881 u12 12) u76 76) u109 109),Z958,Z958⟩,⟨(R u104 Z1857 104),Z5661,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6740,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4121 u84 84),(R Z7750 u28 28),(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),(R Z5144 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5802,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6865,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4527,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1450,Z5279,Z1450,Z1450⟩,⟨Z2256,(R Z6100 u119 119),Z2256,Z2256⟩,⟨Z3390,Z7010,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4802 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R Z5511 u93 93),Z1723,Z1723⟩,⟨Z2455,Z6420,Z2455,Z2455⟩,⟨Z3633,(R Z7249 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R Z7581 u88 88),(R u65 Z25 65)⟩,⟨Z1032,(R Z5064 u84 84),Z1032,Z1032⟩,⟨Z1897,Z5691,Z1897,Z1897⟩,⟨(R Z2745 u61 61),Z6764,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4182 u84 84),(R Z7814 u119 119),(R Z294 u78 78)⟩,⟨(R u57 Z1254 57),(R Z5172 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2164,Z5843,Z2164,Z2164⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6895,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4607,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,(R Z5421 u93 93),Z1553,Z1553⟩,⟨(R Z2291 u76 76),Z6188,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3472,Z7065,Z3472,Z3472⟩⟩,⟨⟨Z804,(R (R (R Z4820 u12 12) u76 76) u93 93),Z804,Z804⟩,⟨Z1754,(R Z5536 u93 93),Z1754,Z1754⟩,⟨(R u104 Z2498 104),(R Z6500 u88 88),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3670,(R Z7309 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3990 u12 12) u76 76),Z7619,(R u1 Z42 1)⟩,⟨Z1077,(R Z5100 u84 84),Z1077,Z1077⟩,⟨(R u104 Z1963 104),Z5732,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2842 63),Z6802,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4344,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1352,Z5220,Z1352,Z1352⟩,⟨Z2200,Z5960,Z2200,Z2200⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6926,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4704,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5439,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2354 62),Z6260,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3528,(R Z7107 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4840 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5568 u93 93),Z1787,Z1787⟩,⟨(R u121 Z2551 121),Z6588,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3756,Z7402,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4018 u12 12) u76 76) u109 109),(R (R (R Z7696 u28 28) u88 88) u119 119),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5121 u84 84),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u71 Z2021 71),(R Z5766 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R Z6839 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4425,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,Z5247,Z1378,Z1378⟩,⟨Z2234,Z6029,Z2234,Z2234⟩,⟨Z3339,(R Z6961 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4769 u12 12) u76 76),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u1 Z1666 1),Z5476,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2407 63),Z6340,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3593,Z7167,Z3593,Z3593⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1822,Z5623,Z1822,Z1822⟩,⟨Z2632,Z6713,Z2632,Z2632⟩,⟨Z3792,(R Z7450 u28 28),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R Z7515 u88 88),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),(R (R Z4887 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 (R u104 Z1861 104) 116),Z5666,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6745,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4131 u84 84),(R Z7763 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R Z5150 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2119 121),(R Z5818 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),(R Z6880 u119 119),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4539,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,(R Z5288 u109 109),Z1464,Z1464⟩,⟨Z2269,Z6116,Z2269,Z2269⟩,⟨Z3425,Z7018,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4806 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,(R Z5515 u93 93),Z1729,Z1729⟩,⟨(R (R Z2475 u40 40) u64 64),Z6440,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3644,Z7258,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R Z7589 u28 28),(R u65 Z29 65)⟩,⟨Z1046,(R Z5068 u84 84),Z1046,Z1046⟩,⟨(R Z1921 u109 109),Z5710,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R Z2769 u118 118) u119 119),Z6779,(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4200 u93 93),Z7827,(R Z298 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5181 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2175,Z5878,Z2175,Z2175⟩,⟨(R (R Z3120 u122 122) u128 128),Z6901,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z535,(R Z4624 u109 109),Z535,Z535⟩,⟨(R u63 Z1563 63),(R Z5425 u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2299,Z6204,Z2299,Z2299⟩,⟨Z3501,(R Z7072 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4826 u12 12) u76 76),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1758,(R Z5542 u93 93),Z1758,Z1758⟩,⟨(R u57 Z2512 57),(R Z6520 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,Z7324,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z7634 u88 88),(R u65 Z62 65)⟩,⟨Z1086,(R (R Z5105 u84 84) u93 93),Z1086,Z1086⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨(R u57 Z2936 57),Z6810,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4371 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1361,(R (R Z5227 u93 93) u109 109),Z1361,Z1361⟩,⟨Z2219,Z5976,Z2219,Z2219⟩,⟨Z3317,(R Z6935 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z653 14),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1627 u28 28),Z5447,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u62 Z2362 62),Z6284,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3545,Z7141,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4844 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z5588,Z1791,Z1791⟩,⟨(R Z2581 u52 52),Z6604,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3760,Z7415,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4024 u12 12) u76 76),(R Z7708 u88 88),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R Z5127 u84 84),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5775,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2961 121),(R Z6844 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4447,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1386,Z5258,Z1386,Z1386⟩,⟨Z2239,Z6044,Z2239,Z2239⟩,⟨Z3353,Z6974,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4773 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1677 1),(R Z5482 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2415 63),(R Z6360 u88 88),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3609,Z7180,Z3609,Z3609⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z4864 u12 12) u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5630 u109 109),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R Z2638 u52 52),Z6717,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3806,Z7465,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,Z7539,(R u1 Z16 1)⟩,⟨Z976,(R (R Z4896 u12 12) u76 76),Z976,Z976⟩,⟨Z1871,(R Z5672 u109 109),Z1871,Z1871⟩,⟨Z2719,Z6751,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4148 u84 84),Z7772,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u56 56),(R Z5159 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2136,(R Z5824 u109 109),Z2136,Z2136⟩,⟨(R u121 Z3058 121),Z6887,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u14 Z447 14),Z4564,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1472 u61 61),Z5298,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2274,Z6136,Z2274,Z2274⟩,⟨Z3443,Z7050,Z3443,Z3443⟩⟩,⟨⟨(R u14 Z761 14),(R (R Z4811 u12 12) u76 76),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1741,(R Z5522 u93 93),Z1741,Z1741⟩,⟨(R (R Z2480 u40 40) u64 64),Z6460,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3651,Z7295,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3939,(R Z7594 u28 28),(R u65 Z33 65)⟩,⟨Z1053,(R Z5089 u84 84),Z1053,Z1053⟩,⟨Z1931,Z5715,Z1931,Z1931⟩,⟨(R u62 Z2781 62),Z6786,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4248,(R Z7850 u119 119),(R u7 Z314 7)⟩,⟨(R u90 Z1322 90),(R Z5208 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2185 u122 122),Z5898,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 Z3192 62),Z6918,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4636 u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1574,Z5431,Z1574,Z1574⟩,⟨Z2313,(R Z6232 u119 119),Z2313,Z2313⟩,⟨Z3510,Z7078,Z3510,Z3510⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,(R Z5553 u93 93),Z1762,Z1762⟩,⟨(R u121 Z2535 121),(R Z6544 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3729,(R Z7354 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4002 u12 12) u76 76),Z7656,(R u65 Z66 65)⟩,⟨Z1092,(R (R Z5110 u84 84) u93 93),Z1092,Z1092⟩,⟨(R u7 Z1995 7),Z5748,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z6815,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4393 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1366 u28 28),(R Z5233 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2223,(R Z5992 u28 28),Z2223,Z2223⟩,⟨Z3321,Z6939,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5457,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6304,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3550,Z7148,Z3550,Z3550⟩⟩,⟨⟨Z859,(R (R Z4850 u12 12) u76 76),Z859,Z859⟩,⟨Z1808,Z5601,Z1808,Z1808⟩,⟨(R u116 Z2589 116),Z6632,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3776,(R Z7436 u88 88),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4030 u12 12) u76 76),(R Z7719 u88 88),Z141⟩,⟨(R u7 Z1139 7),(R Z5132 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2071 104),(R Z5790 u109 109),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6849,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R Z4482 u109 109),Z387,Z387⟩,⟨Z1391,Z5262,Z1391,Z1391⟩,⟨Z2243,(R Z6057 u88 88),Z2243,Z2243⟩,⟨Z3372,(R Z6984 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4777 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5490,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2434,Z6380,Z2434,Z2434⟩,⟨Z3614,Z7203,Z3614,Z3614⟩⟩,⟨⟨Z922,(R (R Z4870 u12 12) u76 76),Z922,Z922⟩,⟨(R u116 Z1847 116),Z5638,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2648 116),(R Z6721 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3823,(R Z7485 u119 119),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R Z7567 u88 88),(R u65 Z20 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5060 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1888,(R Z5680 u109 109),Z1888,Z1888⟩,⟨Z2735,Z6758,Z2735,Z2735⟩⟩,⟨⟨Z247,(R Z4167 u84 84),Z7797,Z247⟩,⟨(R u57 Z1248 57),(R (R Z5166 u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,(R Z5833 u109 109),Z2157,Z2157⟩,⟨Z3071,(R Z6891 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z486 90),Z4582,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5308,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2282,Z6172,Z2282,Z2282⟩,⟨Z3456,Z7059,Z3456,Z3456⟩⟩,⟨⟨(R u14 Z774 14),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1749,(R Z5532 u93 93),Z1749,Z1749⟩,⟨Z2487,Z6480,Z2487,Z2487⟩,⟨Z3661,Z7299,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7608,(R u1 Z37 1)⟩,⟨(R Z1073 u93 93),(R (R Z5094 u84 84) u109 109),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u104 Z1952 104),(R Z5726 u109 109),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u63 Z2836 63),(R Z6795 u88 88),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4328,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5212,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2189,Z5930,Z2189,Z2189⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R Z6922 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u14 Z605 14),Z4660,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5435 u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2320 u61 61),Z6245,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3521,Z7099,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4834 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1768,(R (R Z5561 u93 93) u109 109),Z1768,Z1768⟩,⟨(R u121 Z2544 121),(R (R Z6568 u28 28) u119 119),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3738,Z7367,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4007 u12 12) u76 76),(R (R Z7689 u28 28) u88 88),(R u65 Z70 65)⟩,⟨Z1101,(R Z5116 u84 84),Z1101,Z1101⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5759,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6825,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4404 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,Z5240,Z1373,Z1373⟩,⟨Z2228,Z6008,Z2228,Z2228⟩,⟨Z3326,Z6950,Z3326,Z3326⟩⟩,⟨⟨(R u14 Z669 14),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5466,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R (R Z2396 u78 78) u109 109),Z6316,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3577,Z7154,Z3577,Z3577⟩⟩,⟨⟨Z880,(R (R Z4854 u12 12) u76 76),Z880,Z880⟩,⟨Z1816,Z5606,Z1816,Z1816⟩,⟨(R (R Z2611 u118 118) u122 122),Z6664,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3783,(R Z7445 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4041 u12 12) u76 76),(R Z7737 u28 28),Z164⟩,⟨(R u7 Z1146 7),(R Z5139 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5796,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6859,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z401 1),Z4508,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u90 Z1424 90),Z5271,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2248,Z6072,Z2248,Z2248⟩,⟨Z3384,(R Z6992 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4782 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),Z5501,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6408 u88 88),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3618,(R Z7228 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z940,(R (R (R Z4876 u12 12) u76 76) u109 109),Z940,Z940⟩,⟨(R u116 Z1852 116),Z5656,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2665 u119 119),Z6732,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3833,Z7497,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R Z7511 u119 119),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R (R Z4883 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1858 116),Z5663,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6741,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4122 u84 84),(R Z7751 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R Z5146 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5805,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6866,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4531,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1455,(R Z5285 u109 109),Z1455,Z1455⟩,⟨Z2259,Z6104,Z2259,Z2259⟩,⟨Z3413,Z7012,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4803 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R Z5512 u93 93),Z1724,Z1724⟩,⟨Z2458,Z6424,Z2458,Z2458⟩,⟨Z3635,(R Z7251 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R Z7584 u88 88),(R u65 Z26 65)⟩,⟨Z1038,(R (R Z5065 u84 84) u109 109),Z1038,Z1038⟩,⟨Z1903,Z5694,Z1903,Z1903⟩,⟨Z2764,Z6767,Z2764,Z2764⟩⟩,⟨⟨(R Z295 u78 78),(R Z4184 u84 84),Z7819,(R Z295 u78 78)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5173 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2169,Z5845,Z2169,Z2169⟩,⟨(R u116 Z3105 116),Z6897,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z517 u12 12),Z4608,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1554,(R Z5422 u93 93),Z1554,Z1554⟩,⟨(R Z2292 u76 76),(R Z6192 u88 88),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3488,Z7069,Z3488,Z3488⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z4821 u12 12) u76 76) u93 93),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1755,(R Z5537 u93 93),Z1755,Z1755⟩,⟨(R Z2503 u128 128),(R Z6504 u88 88),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3675,Z7312,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3991 u12 12) u76 76),Z7627,(R u1 Z43 1)⟩,⟨Z1079,(R (R Z5102 u84 84) u93 93),Z1079,Z1079⟩,⟨(R u104 Z1965 104),Z5733,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u63 Z2843 63),Z6806,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4347,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1355,(R Z5222 u93 93),Z1355,Z1355⟩,⟨Z2207,Z5964,Z2207,Z2207⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6928,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u93 93) u109 109),Z4716,(R (R (R Z649 u78 78) u93 93) u109 109),(R (R (R Z649 u78 78) u93 93) u109 109)⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨(R u62 Z2356 62),Z6264,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3530,Z7110,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5570 u93 93),Z1788,Z1788⟩,⟨Z2556,Z6589,Z2556,Z2556⟩,⟨Z3757,(R Z7412 u88 88),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4020 u12 12) u76 76) u109 109),(R Z7697 u88 88),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5122 u84 84),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u104 Z2058 104),Z5768,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2958 121),(R Z6840 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4427,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,Z5252,Z1379,Z1379⟩,⟨Z2236,Z6032,Z2236,Z2236⟩,⟨Z3341,Z6967,Z3341,Z3341⟩⟩,⟨⟨Z705,(R (R (R Z4770 u12 12) u76 76) u93 93),Z705,Z705⟩,⟨(R u1 Z1672 1),Z5477,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2409 63),(R Z6348 u119 119),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3595,Z7173,Z3595,Z3595⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4861 u12 12) u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1827,(R Z5625 u109 109),Z1827,Z1827⟩,⟨(R Z2634 u52 52),Z6714,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3801,Z7457,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3863,(R Z7518 u88 88),(R u1 Z13 1)⟩,⟨Z969,(R (R Z4889 u12 12) u76 76),Z969,Z969⟩,⟨(R u104 Z1862 104),Z5667,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u116 Z2706 116),(R Z6747 u119 119),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4132 u84 84),(R (R Z7765 u28 28) u119 119),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1194,(R Z5151 u84 84),Z1194,Z1194⟩,⟨(R u121 Z2123 121),(R Z5819 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),Z6884,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4540,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u61 61),(R Z5290 u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2270,Z6120,Z2270,Z2270⟩,⟨Z3427,Z7031,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4807 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R Z5516 u93 93),Z1734,Z1734⟩,⟨(R Z2477 u64 64),(R Z6448 u119 119),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3645,Z7268,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R Z7590 u28 28),(R u65 Z30 65)⟩,⟨Z1047,(R Z5069 u84 84),Z1047,Z1047⟩,⟨(R Z1922 u109 109),Z5711,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R Z2771 u119 119),Z6780,(R Z2771 u119 119),(R Z2771 u119 119)⟩⟩,⟨⟨(R u7 Z304 7),Z4212,(R Z7829 u119 119),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R Z5183 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z5886,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6907 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z538,(R Z4627 u109 109),Z538,Z538⟩,⟨Z1564,(R Z5426 u93 93),Z1564,Z1564⟩,⟨Z2304,Z6208,Z2304,Z2304⟩,⟨Z3503,Z7073,Z3503,Z3503⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4827 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1759,(R (R Z5543 u93 93) u109 109),Z1759,Z1759⟩,⟨(R u57 Z2515 57),(R Z6524 u88 88),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3713,(R Z7332 u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3998 u12 12) u76 76),(R Z7639 u88 88),(R u65 Z63 65)⟩,⟨Z1088,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z5739,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2937 57),Z6811,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4390 u93 93) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1362 u28 28),(R Z5229 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2220,Z5980,Z2220,Z2220⟩,⟨Z3318,(R Z6936 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u14 Z654 14),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5452,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6292 u119 119),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3546,Z7142,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4845 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1793,Z5589,Z1793,Z1793⟩,⟨(R Z2582 u52 52),Z6616,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3762,Z7419,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4026 u12 12) u76 76),(R Z7712 u88 88),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5128 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2067 104),Z5777,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2962 121),(R Z6845 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4455,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1388,Z5259,Z1388,Z1388⟩,⟨Z2240,Z6048,Z2240,Z2240⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4774 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1678 1),(R Z5483 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2417 63),(R Z6364 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3610,(R Z7192 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4866 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5632,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u116 Z2642 116),Z6718,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3808,Z7468,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,Z7542,(R u1 Z17 1)⟩,⟨Z982,(R (R Z4899 u12 12) u76 76),Z982,Z982⟩,⟨Z1876,Z5673,Z1876,Z1876⟩,⟨Z2722,Z6752,Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4154 u84 84),Z7773,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5160 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2145,(R Z5826 u109 109),Z2145,Z2145⟩,⟨(R u121 Z3059 121),Z6888,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z458 14),Z4568,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R Z1473 u61 61),Z5299,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2276,Z6148,Z2276,Z2276⟩,⟨Z3445,Z7055,Z3445,Z3445⟩⟩,⟨⟨(R u14 Z762 14),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1743,(R Z5523 u93 93),Z1743,Z1743⟩,⟨(R u104 Z2482 104),Z6464,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3653,(R Z7296 u88 88),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3947,(R (R Z7596 u28 28) u119 119),(R u65 Z34 65)⟩,⟨Z1056,(R Z5090 u84 84),Z1056,Z1056⟩,⟨Z1943,Z5719,Z1943,Z1943⟩,⟨(R u62 Z2789 62),Z6789,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4316 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1328 90),Z5209,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2186 u122 122),Z5906,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 Z3193 62),Z6919,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4644 u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1584,Z5432,Z1584,Z1584⟩,⟨(R Z2316 u61 61),Z6236,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3512,Z7079,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4831 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R Z5557 u93 93),Z1764,Z1764⟩,⟨(R u121 Z2538 121),(R Z6548 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3733,(R Z7356 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4003 u12 12) u76 76),Z7682,(R u65 Z67 65)⟩,⟨Z1097,(R (R Z5111 u84 84) u93 93),Z1097,Z1097⟩,⟨(R u7 Z1996 7),(R Z5753 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z6818 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4395 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,Z5235,Z1369,Z1369⟩,⟨Z2224,Z5996,Z2224,Z2224⟩,⟨Z3322,Z6942,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z660 14),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1638,Z5458,Z1638,Z1638⟩,⟨(R u126 Z2386 126),(R Z6308 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3572,Z7149,Z3572,Z3572⟩⟩,⟨⟨Z864,(R (R (R Z4851 u12 12) u76 76) u109 109),Z864,Z864⟩,⟨Z1813,Z5602,Z1813,Z1813⟩,⟨(R u116 Z2590 116),Z6644,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3778,(R Z7440 u88 88),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4031 u12 12) u76 76),(R Z7727 u88 88),Z160⟩,⟨(R u7 Z1141 7),(R Z5134 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5791 u109 109),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6852,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4492,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,Z5263,Z1392,Z1392⟩,⟨Z2244,(R Z6060 u88 88),Z2244,Z2244⟩,⟨Z3373,(R Z6985 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4778 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5492,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6392,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3615,(R Z7205 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z926,(R (R Z4871 u12 12) u76 76),Z926,Z926⟩,⟨(R u104 Z1849 104),Z5641,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u116 Z2649 116),Z6724,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3824,Z7489,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R Z7568 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5061 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1893,(R Z5683 u109 109),Z1893,Z1893⟩,⟨(R Z2740 u61 61),Z6760,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4168 u84 84),Z7799,(R u14 Z261 14)⟩,⟨(R u57 Z1250 57),(R (R Z5167 u84 84) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2159,Z5838,Z2159,Z2159⟩,⟨(R (R Z3092 u52 52) u64 64),Z6892,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4590 u109 109),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u62 Z1515 62),(R Z5418 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2285,Z6176,Z2285,Z2285⟩,⟨Z3458,Z7060,Z3458,Z3458⟩⟩,⟨⟨Z778,(R (R (R Z4817 u12 12) u76 76) u93 93),Z778,Z778⟩,⟨Z1750,(R Z5533 u93 93),Z1750,Z1750⟩,⟨(R u104 Z2489 104),Z6484,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3663,Z7300,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3980 u12 12) u76 76) u84 84),Z7609,(R u1 Z38 1)⟩,⟨(R Z1074 u93 93),(R Z5095 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u104 Z1954 104),(R Z5727 u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2837,(R Z6796 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z319 71),Z4332,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5214 u109 109),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2194,Z5942,Z2194,Z2194⟩,⟨(R u63 Z3228 63),Z6923,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u14 Z609 14),Z4679,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5436,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2321 u61 61),Z6248,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,Z7100,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4836 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1770,(R (R Z5562 u93 93) u109 109),Z1770,Z1770⟩,⟨(R u121 Z2547 121),Z6572,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,Z7398,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4010 u12 12) u76 76),(R (R Z7690 u28 28) u88 88),(R u65 Z71 65)⟩,⟨Z1102,(R Z5117 u84 84),Z1102,Z1102⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5761 u109 109),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2954 121),(R (R Z6829 u28 28) u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4405 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1374,Z5241,Z1374,Z1374⟩,⟨Z2230,Z6016,Z2230,Z2230⟩,⟨Z3328,Z6955,Z3328,Z3328⟩⟩,⟨⟨(R u14 Z675 14),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z5468,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨Z2401,Z6320,Z2401,Z2401⟩,⟨Z3579,Z7155,Z3579,Z3579⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4855 u12 12) u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1817,Z5608,Z1817,Z1817⟩,⟨Z2613,(R Z6672 u119 119),Z2613,Z2613⟩,⟨Z3784,(R Z7446 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4042 u12 12) u76 76),(R Z7741 u28 28),(R Z166 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5141 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2078 104),Z5797,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z3020 57),Z6860,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4523 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1427,Z5273,Z1427,Z1427⟩,⟨Z2250,Z6076,Z2250,Z2250⟩,⟨Z3385,(R Z6993 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),Z5504,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u127 127),(R Z6409 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3619,(R (R Z7238 u28 28) u88 88),Z3619,Z3619⟩⟩,⟨⟨Z942,(R (R (R Z4877 u12 12) u76 76) u109 109),Z942,Z942⟩,⟨(R u116 Z1854 116),Z5657,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6733,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3835,(R Z7501 u88 88),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R (R Z7512 u28 28) u88 88),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R Z4884 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1859,(R Z5664 u109 109),Z1859,Z1859⟩,⟨(R u116 Z2700 116),Z6742,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4123 u84 84),(R (R Z7753 u28 28) u119 119),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z5148 u84 84),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u121 Z2112 121),Z5812,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6870,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4532,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,(R Z5286 u109 109),Z1459,Z1459⟩,⟨(R Z2264 u12 12),Z6108,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3422,(R Z7015 u119 119),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4804 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R (R Z5513 u93 93) u109 109),Z1726,Z1726⟩,⟨Z2461,Z6428,Z2461,Z2461⟩,⟨Z3641,(R Z7253 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R (R Z7587 u88 88) u119 119),(R u65 Z27 65)⟩,⟨Z1041,(R Z5066 u84 84),Z1041,Z1041⟩,⟨(R Z1919 u109 109),Z5696,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2766 u118 118) u119 119),(R Z6769 u28 28),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩⟩,⟨⟨Z296,(R Z4197 u93 93),Z7820,Z296⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5174 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2171,Z5848,Z2171,Z2171⟩,⟨(R u116 Z3106 116),Z6898,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z518 u12 12),Z4614,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u63 Z1557 63),(R (R Z5423 u93 93) u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2293 u76 76),(R Z6196 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3498,Z7070,Z3498,Z3498⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R (R Z4822 u12 12) u76 76) u93 93),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1756,(R Z5538 u93 93),Z1756,Z1756⟩,⟨Z2507,(R Z6508 u88 88),Z2507,Z2507⟩,⟨Z3677,Z7320,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3992 u12 12) u76 76),(R Z7629 u119 119),(R u1 Z44 1)⟩,⟨Z1080,(R (R Z5103 u84 84) u93 93),Z1080,Z1080⟩,⟨Z1968,Z5734,Z1968,Z1968⟩,⟨(R Z2848 u56 56),(R Z6807 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4348,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R Z5224 u93 93),Z1358,Z1358⟩,⟨Z2210,Z5968,Z2210,Z2210⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6933,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1608,Z5444,Z1608,Z1608⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6268,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3531,(R Z7120 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4842 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1789,(R Z5575 u93 93),Z1789,Z1789⟩,⟨Z2560,Z6592,Z2560,Z2560⟩,⟨Z3758,(R Z7413 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4022 u12 12) u76 76),(R Z7702 u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5123 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5770,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2959 121),(R Z6841 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4431,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,Z5254,Z1384,Z1384⟩,⟨Z2237,Z6036,Z2237,Z2237⟩,⟨Z3351,(R Z6971 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4771 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),Z5479,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 Z2411 63),Z6352,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3596,Z7176,Z3596,Z3596⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4862 u12 12) u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1833,(R Z5626 u109 109),Z1833,Z1833⟩,⟨(R Z2635 u52 52),Z6715,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3803,Z7458,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R Z7522 u28 28),(R u1 Z14 1)⟩,⟨Z971,(R (R Z4890 u12 12) u76 76),Z971,Z971⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5668,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6748,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4136 u84 84) u93 93),(R (R Z7767 u28 28) u119 119),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1199,(R Z5155 u84 84),Z1199,Z1199⟩,⟨(R u121 Z2125 121),(R Z5821 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z6885,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z436,Z4548,Z436,Z436⟩,⟨(R Z1470 u61 61),Z5292,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2271,Z6124,Z2271,Z2271⟩,⟨Z3428,Z7037,Z3428,Z3428⟩⟩,⟨⟨Z754,(R (R Z4808 u12 12) u76 76),Z754,Z754⟩,⟨Z1735,(R Z5517 u93 93),Z1735,Z1735⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6452 u88 88),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3647,Z7293,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3895 u12 12) u76 76),(R Z7591 u28 28),(R u65 Z31 65)⟩,⟨Z1049,(R Z5071 u84 84),Z1049,Z1049⟩,⟨(R Z1923 u109 109),Z5712,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u62 Z2777 62),(R Z6782 u88 88),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4232,Z7837,(R u7 Z306 7)⟩,⟨(R u90 Z1316 90),(R Z5185 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2180,Z5890,Z2180,Z2180⟩,⟨(R u62 Z3188 62),Z6909,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4628 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1565,(R Z5427 u93 93),Z1565,Z1565⟩,⟨Z2308,Z6212,Z2308,Z2308⟩,⟨Z3505,Z7074,Z3505,Z3505⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4828 u12 12) u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1760,(R Z5549 u93 93),Z1760,Z1760⟩,⟨(R u57 Z2516 57),(R (R Z6532 u88 88) u119 119),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3716,(R Z7333 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3999 u12 12) u76 76),(R Z7644 u28 28),(R u65 Z64 65)⟩,⟨Z1089,(R (R Z5108 u84 84) u93 93),Z1089,Z1089⟩,⟨(R u7 Z1992 7),Z5741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6812,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4391 u93 93) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R Z5230 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2221,Z5984,Z2221,Z2221⟩,⟨Z3319,Z6937,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z655 14),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5454,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2365 62),Z6296,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3547,Z7145,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4847 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,Z5596,Z1799,Z1799⟩,⟨(R Z2584 u52 52),Z6620,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3763,Z7420,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4027 u12 12) u76 76),(R Z7714 u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5130 u84 84) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5784,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2963 121),(R (R Z6847 u28 28) u119 119),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4464,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1389,(R Z5260 u109 109),Z1389,Z1389⟩,⟨Z2241,Z6052,Z2241,Z2241⟩,⟨Z3357,Z6978,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4775 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R Z5486 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,Z6368,Z2423,Z2423⟩,⟨Z3611,Z7194,Z3611,Z3611⟩⟩,⟨⟨Z917,(R (R (R Z4868 u12 12) u76 76) u109 109),Z917,Z917⟩,⟨(R u104 Z1845 104),Z5633,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u116 Z2643 116),Z6719,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3809,Z7470,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7546,(R u1 Z18 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5058 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1879,Z5676,Z1879,Z1879⟩,⟨Z2723,(R Z6754 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4160 u84 84) u109 109),Z7778,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5163 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2147,(R Z5828 u109 109),Z2147,Z2147⟩,⟨(R u121 Z3060 121),Z6889,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4575,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u62 Z1504 62),Z5301,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2279,Z6160,Z2279,Z2279⟩,⟨Z3451,Z7056,Z3451,Z3451⟩⟩,⟨⟨Z768,(R (R (R Z4814 u12 12) u76 76) u93 93),Z768,Z768⟩,⟨Z1744,(R (R Z5524 u93 93) u109 109),Z1744,Z1744⟩,⟨Z2484,Z6468,Z2484,Z2484⟩,⟨Z3656,(R Z7297 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3977 u12 12) u76 76) u84 84),Z7597,Z35⟩,⟨(R Z1070 u93 93),(R Z5091 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1949,Z5721,Z1949,Z1949⟩,⟨(R u62 Z2790 62),Z6793,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4319,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5210,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),(R Z5910 u88 88),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6920,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z545,Z4649,Z545,Z545⟩,⟨Z1585,Z5433,Z1585,Z1585⟩,⟨(R Z2318 u61 61),Z6240,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3517,Z7092,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4832 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R (R Z5559 u93 93) u109 109),Z1765,Z1765⟩,⟨(R u121 Z2541 121),(R Z6556 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,(R Z7359 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4004 u12 12) u76 76),(R Z7684 u119 119),(R u65 Z68 65)⟩,⟨Z1098,(R (R Z5113 u84 84) u93 93),Z1098,Z1098⟩,⟨(R u7 Z1997 7),Z5754,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R Z6819 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4399 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1370,Z5236,Z1370,Z1370⟩,⟨Z2225,Z6000,Z2225,Z2225⟩,⟨Z3323,Z6943,Z3323,Z3323⟩⟩,⟨⟨(R u14 Z663 14),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5459,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u126 Z2388 126),(R Z6309 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3574,(R Z7151 u119 119),Z3574,Z3574⟩⟩,⟨⟨Z876,(R (R Z4852 u12 12) u76 76),Z876,Z876⟩,⟨Z1814,Z5603,Z1814,Z1814⟩,⟨Z2596,(R Z6652 u119 119),Z2596,Z2596⟩,⟨Z3780,(R Z7441 u88 88),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4035 u12 12) u76 76),(R Z7733 u28 28),(R Z162 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5136 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5792 u109 109),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6853,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4494,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,Z5264,Z1393,Z1393⟩,⟨Z2245,(R Z6064 u28 28),Z2245,Z2245⟩,⟨Z3375,(R Z6988 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4779 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z5494,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u109 109),(R Z6400 u119 119),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3616,(R Z7217 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z928,(R (R Z4872 u12 12) u76 76),Z928,Z928⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5653,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z2655,Z6727,Z2655,Z2655⟩,⟨Z3825,(R Z7491 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R (R Z7578 u28 28) u88 88),(R u65 Z22 65)⟩,⟨Z1023,(R Z5062 u84 84),Z1023,Z1023⟩,⟨Z1894,(R Z5685 u109 109),Z1894,Z1894⟩,⟨(R Z2741 u61 61),Z6761,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4171 u84 84),Z7800,(R u14 Z267 14)⟩,⟨(R u57 Z1251 57),(R (R Z5168 u84 84) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2161,Z5839,Z2161,Z2161⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6893,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z493,Z4600,Z493,Z493⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z5419 u93 93),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2289,Z6180,Z2289,Z2289⟩,⟨Z3469,Z7061,Z3469,Z3469⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1752,(R (R Z5534 u93 93) u109 109),Z1752,Z1752⟩,⟨(R u104 Z2491 104),(R Z6492 u119 119),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3665,Z7303,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3983 u12 12) u76 76),Z7614,(R u1 Z39 1)⟩,⟨(R Z1075 u93 93),(R Z5096 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1957,(R Z5728 u109 109),Z1957,Z1957⟩,⟨Z2838,Z6798,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z320 71),Z4334,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5215,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2196,(R Z5950 u119 119),Z2196,Z2196⟩,⟨(R u63 Z3229 63),Z6924,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z615,Z4680,Z615,Z615⟩,⟨(R (R Z1603 u93 93) u127 127),Z5437,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2348,(R Z6252 u88 88),Z2348,Z2348⟩,⟨Z3525,Z7103,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4838 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1771,(R (R Z5564 u93 93) u109 109),Z1771,Z1771⟩,⟨(R u121 Z2548 121),Z6576,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3741,Z7399,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4011 u12 12) u76 76),(R (R Z7691 u28 28) u88 88),Z87⟩,⟨Z1108,(R Z5118 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z5762 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z6832 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4408 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,Z5243,Z1375,Z1375⟩,⟨Z2232,Z6020,Z2232,Z2232⟩,⟨Z3333,Z6959,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z676 14),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1659,Z5471,Z1659,Z1659⟩,⟨Z2402,Z6324,Z2402,Z2402⟩,⟨Z3589,(R Z7157 u119 119),Z3589,Z3589⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4857 u12 12) u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨Z2626,(R Z6700 u119 119),Z2626,Z2626⟩,⟨Z3787,(R Z7447 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4043 u12 12) u76 76),(R Z7744 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5142 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z5798,Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z6862 u119 119),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4524 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1433 90),(R Z5277 u109 109),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2253,Z6080,Z2253,Z2253⟩,⟨Z3386,(R Z6994 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4800 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,(R Z5509 u93 93),Z1706,Z1706⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6412 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3620,(R Z7245 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z943,(R (R (R Z4878 u12 12) u76 76) u109 109),Z943,Z943⟩,⟨(R u104 Z1855 104),Z5658,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u116 Z2694 116),Z6735,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3837,Z7503,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R Z7513 u88 88),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R (R Z4885 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1860 116),Z5665,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6744,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z194,(R Z4124 u84 84),(R Z7755 u28 28),Z194⟩,⟨Z1187,(R (R Z5149 u84 84) u109 109),Z1187,Z1187⟩,⟨(R u121 Z2117 121),(R Z5817 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6878,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4537,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R Z5287 u109 109),Z1461,Z1461⟩,⟨(R Z2267 u12 12),Z6112,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3424,Z7016,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1728,(R Z5514 u93 93),Z1728,Z1728⟩,⟨Z2467,Z6436,Z2467,Z2467⟩,⟨Z3642,(R (R Z7256 u28 28) u119 119),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R Z7588 u28 28),(R u65 Z28 65)⟩,⟨Z1044,(R Z5067 u84 84),Z1044,Z1044⟩,⟨Z1920,(R Z5709 u109 109),Z1920,Z1920⟩,⟨(R (R Z2767 u118 118) u119 119),Z6771,(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4199 u93 93),(R Z7822 u119 119),(R Z297 u78 78)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5176 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2173,Z5858,Z2173,Z2173⟩,⟨(R u116 Z3117 116),(R Z6900 u119 119),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z519,Z4616,Z519,Z519⟩,⟨(R u63 Z1560 63),(R Z5424 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2294 u76 76),Z6200,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3500,(R Z7071 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R (R Z4824 u12 12) u76 76) u93 93),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1757,(R Z5540 u93 93),Z1757,Z1757⟩,⟨(R u57 Z2509 57),(R Z6512 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3708,(R Z7322 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R Z7633 u28 28) u88 88),(R u1 Z45 1)⟩,⟨Z1082,(R (R Z5104 u84 84) u93 93),Z1082,Z1082⟩,⟨(R Z1975 u118 118),Z5736,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2935 57),(R Z6808 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4356,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1359,(R Z5225 u93 93),Z1359,Z1359⟩,⟨Z2217,Z5972,Z2217,Z2217⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6934,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1614,Z5445,Z1614,Z1614⟩,⟨(R u62 Z2360 62),Z6272,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3534,(R Z7121 u88 88),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4843 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z5582 u93 93),Z1790,Z1790⟩,⟨Z2579,(R Z6600 u119 119),Z2579,Z2579⟩,⟨Z3759,Z7414,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4023 u12 12) u76 76),(R Z7705 u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5125 u84 84),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5772,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2960 121),(R Z6842 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4439 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1385,Z5256,Z1385,Z1385⟩,⟨Z2238,Z6040,Z2238,Z2238⟩,⟨Z3352,(R Z6972 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4772 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),(R Z5481 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2413 63),Z6356,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3606,(R Z7178 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z909,(R (R Z4863 u12 12) u76 76),Z909,Z909⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5627 u109 109),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z2637 u52 52),Z6716,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3805,Z7464,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,Z7536,(R u1 Z15 1)⟩,⟨Z973,(R (R Z4892 u12 12) u76 76),Z973,Z973⟩,⟨(R u116 Z1864 116),Z5670,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6749,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4142 u84 84),Z7769,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,(R (R Z5157 u84 84) u109 109),Z1203,Z1203⟩,⟨(R Z2131 u109 109),(R Z5823 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3048 121),Z6886,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,(R Z4559 u109 109),Z440,Z440⟩,⟨(R Z1471 u61 61),Z5296,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2273,(R Z6128 u88 88),Z2273,Z2273⟩,⟨Z3430,Z7045,Z3430,Z3430⟩⟩,⟨⟨Z758,(R (R Z4809 u12 12) u76 76),Z758,Z758⟩,⟨Z1740,(R Z5519 u93 93),Z1740,Z1740⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6456 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3649,Z7294,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3914,(R Z7593 u28 28),(R u65 Z32 65)⟩,⟨Z1050,(R (R Z5088 u84 84) u93 93),Z1050,Z1050⟩,⟨Z1924,Z5713,Z1924,Z1924⟩,⟨(R u62 Z2780 62),(R Z6783 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4240,(R Z7839 u119 119),(R u7 Z308 7)⟩,⟨(R u90 Z1317 90),(R Z5188 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2183 u122 122),Z5894,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3191 62),Z6913,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4635 u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u63 Z1566 63),(R Z5429 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2310,Z6224,Z2310,Z2310⟩,⟨Z3506,Z7075,Z3506,Z3506⟩⟩,⟨⟨Z811,(R (R Z4829 u12 12) u76 76),Z811,Z811⟩,⟨Z1761,(R (R Z5551 u93 93) u109 109),Z1761,Z1761⟩,⟨(R u57 Z2518 57),(R Z6536 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3725,Z7334,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4001 u12 12) u76 76),(R Z7646 u28 28),(R u65 Z65 65)⟩,⟨Z1090,(R (R Z5109 u84 84) u93 93),Z1090,Z1090⟩,⟨(R u7 Z1993 7),Z5743,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z6814,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4392 u93 93) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R Z5231 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2222,(R Z5988 u88 88),Z2222,Z2222⟩,⟨Z3320,Z6938,Z3320,Z3320⟩⟩,⟨⟨(R u14 Z656 14),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5456 u109 109),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6300,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3548,Z7146,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4849 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,(R Z5600 u109 109),Z1805,Z1805⟩,⟨(R Z2586 u52 52),(R Z6628 u119 119),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3775,(R (R Z7434 u28 28) u88 88),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4029 u12 12) u76 76),(R Z7715 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5131 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5789 u109 109),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6848,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4478,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1390,Z5261,Z1390,Z1390⟩,⟨Z2242,Z6056,Z2242,Z2242⟩,⟨Z3359,(R Z6983 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5488,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,Z6376,Z2432,Z2432⟩,⟨Z3613,Z7198,Z3613,Z3613⟩⟩,⟨⟨Z919,(R (R Z4869 u12 12) u76 76),Z919,Z919⟩,⟨Z1846,Z5636,Z1846,Z1846⟩,⟨(R u116 Z2647 116),(R Z6720 u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3818,Z7483,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,Z7561,(R u65 Z19 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5059 u84 84) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1885,Z5678,Z1885,Z1885⟩,⟨Z2731,Z6757,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4162 u84 84),Z7791,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R (R Z5165 u84 84) u109 109),Z1235,Z1235⟩,⟨Z2151,(R Z5830 u109 109),Z2151,Z2151⟩,⟨(R Z3069 u127 127),(R Z6890 u88 88),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 Z476 90),Z4576,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1509 62),Z5305,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2280,(R Z6168 u119 119),Z2280,Z2280⟩,⟨Z3452,(R Z7058 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z772 14),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1746,(R Z5530 u93 93),Z1746,Z1746⟩,⟨(R u104 Z2485 104),Z6472,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3658,Z7298,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7602,(R u1 Z36 1)⟩,⟨Z1072,(R Z5092 u84 84),Z1072,Z1072⟩,⟨(R u104 Z1951 104),Z5723,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u62 Z2792 62),Z6794,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4322,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5211,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2188 u122 122),Z5918,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 Z3198 126),(R Z6921 u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z599,Z4652,Z599,Z599⟩,⟨(R Z1600 u93 93),Z5434,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2319 u61 61),Z6244,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3519,(R Z7097 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4833 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1767,(R (R Z5560 u93 93) u109 109),Z1767,Z1767⟩,⟨(R u121 Z2542 121),(R Z6560 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,Z7366,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4006 u12 12) u76 76),(R (R Z7688 u28 28) u88 88),(R u65 Z69 65)⟩,⟨Z1100,(R Z5115 u84 84),Z1100,Z1100⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5757,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2947 57),Z6821,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R Z4400 u93 93),Z334,Z334⟩,⟨Z1372,(R Z5239 u109 109),Z1372,Z1372⟩,⟨Z2226,Z6004,Z2226,Z2226⟩,⟨Z3325,Z6947,Z3325,Z3325⟩⟩,⟨⟨(R u14 Z667 14),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z5460,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u126 Z2391 126),(R Z6312 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3575,Z7152,Z3575,Z3575⟩⟩,⟨⟨Z877,(R (R Z4853 u12 12) u76 76),Z877,Z877⟩,⟨Z1815,Z5604,Z1815,Z1815⟩,⟨(R u116 Z2602 116),Z6660,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3782,(R Z7444 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4036 u12 12) u76 76),(R Z7734 u28 28),(R Z163 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5138 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5794 u109 109),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3018,Z6856,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4500,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1421 90),Z5266,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2247,Z6068,Z2247,Z2247⟩,⟨Z3382,(R (R Z6991 u88 88) u119 119),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4780 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z5497,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6404,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3617,Z7224,Z3617,Z3617⟩⟩,⟨⟨Z938,(R (R Z4874 u12 12) u76 76),Z938,Z938⟩,⟨(R u104 Z1851 104),(R Z5655 u109 109),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2659,Z6731,Z2659,Z2659⟩,⟨Z3830,Z7494,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R Z7580 u88 88),(R u65 Z23 65)⟩,⟨Z1028,(R Z5063 u84 84),Z1028,Z1028⟩,⟨Z1895,Z5689,Z1895,Z1895⟩,⟨(R Z2744 u61 61),(R Z6763 u119 119),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z270,(R Z4176 u84 84),Z7812,Z270⟩,⟨(R u57 Z1253 57),(R (R Z5170 u84 84) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2162,Z5841,Z2162,Z2162⟩,⟨(R (R Z3094 u28 28) u64 64),Z6894,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4602,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5420 u93 93),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R Z2290 u76 76),Z6184,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3471,Z7064,Z3471,Z3471⟩⟩,⟨⟨Z794,(R (R (R Z4819 u12 12) u76 76) u93 93),Z794,Z794⟩,⟨Z1753,(R Z5535 u93 93),Z1753,Z1753⟩,⟨(R u104 Z2495 104),(R (R Z6496 u28 28) u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3668,Z7308,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3984 u12 12) u76 76),Z7615,(R u1 Z40 1)⟩,⟨Z1076,(R Z5098 u84 84),Z1076,Z1076⟩,⟨(R u104 Z1961 104),(R Z5730 u109 109),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u63 Z2839 63),Z6799,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4340 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨Z2198,Z5956,Z2198,Z2198⟩,⟨(R u63 Z3231 63),Z6925,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z625,Z4696,Z625,Z625⟩,⟨(R Z1604 u127 127),Z5438,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2351 62),(R Z6256 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3527,Z7104,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4839 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R Z5566 u93 93),Z1773,Z1773⟩,⟨(R u121 Z2550 121),Z6580,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3754,(R Z7400 u88 88),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4014 u12 12) u76 76),(R (R Z7693 u28 28) u88 88),Z88⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5119 u84 84) u109 109),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u71 Z2018 71),(R Z5764 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z6835 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4416 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,Z5245,Z1376,Z1376⟩,⟨Z2233,(R Z6028 u119 119),Z2233,Z2233⟩,⟨Z3337,(R Z6960 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z677 14),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u1 Z1663 1),Z5475,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2404 63),Z6328,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3591,Z7160,Z3591,Z3591⟩⟩,⟨⟨Z897,(R (R Z4859 u12 12) u76 76),Z897,Z897⟩,⟨Z1820,Z5619,Z1820,Z1820⟩,⟨Z2631,(R Z6708 u119 119),Z2631,Z2631⟩,⟨Z3789,(R Z7449 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4044 u12 12) u76 76),(R (R Z7747 u28 28) u119 119),(R Z189 u76 76)⟩,⟨(R u71 Z1167 71),(R Z5143 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z5800,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z6863,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4525,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5278,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2254,Z6092,Z2254,Z2254⟩,⟨Z3388,Z7005,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4801 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R Z5510 u93 93),Z1712,Z1712⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨Z3632,(R Z7248 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z956,(R (R (R Z4879 u12 12) u76 76) u109 109),Z956,Z956⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5659,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u116 Z2695 116),(R Z6737 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3854,Z7506,Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37286 ok37286)
