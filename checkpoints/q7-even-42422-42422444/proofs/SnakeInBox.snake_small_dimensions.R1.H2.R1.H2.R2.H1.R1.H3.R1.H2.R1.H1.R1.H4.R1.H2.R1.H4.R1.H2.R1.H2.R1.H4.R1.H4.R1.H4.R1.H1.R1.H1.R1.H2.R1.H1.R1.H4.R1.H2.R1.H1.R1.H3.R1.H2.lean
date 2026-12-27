import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s19099 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855301941074556616748) (lf 90117) (lf 90117)) (lf 11611234467) (lf 6510338139) (lf 3408193)) (node (node (lf 9887652990688889487364) (lf 12885606464) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1080969475564880044) (lf 8781695141208057757862) (lf 3424633)) (node (node (lf 1286293) (lf 119854821228628) (lf 1286293) (lf 1286293)) (lf 1153027620231119024) (lf 1974385) (lf 16107044875)) (node (node (lf 4228112411) (lf 828744804203675660) (lf 4228112411) (lf 4228112411)) (lf 7449731147) (lf 3195139) (lf 85769960734748))) (node (node (node (lf 1204359) (lf 981879282807259180) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 53332690051105) (lf 3244363)) (node (node (lf 1302667) (lf 8412697187890150195264) (lf 1302667) (lf 1302667)) (lf 101717107859607) (lf 131407546245347) (lf 3408255)) (node (node (lf 12416458901) (lf 119854821277786) (lf 12416458901) (lf 12416458901)) (lf 1613893) (lf 9445818464107209818288) (lf 125353654517856)) (node (node (lf 35736342749213) (lf 828753601236353050) (lf 35736342749213) (lf 35736342749213)) (lf 1513271052884099088) (lf 3293453) (lf 981879282806915112))) (node (node (node (lf 1122437) (lf 8855464070661142249516) (lf 1122437) (lf 1122437)) (lf 12819243183) (lf 15772475619) (lf 3490139)) (node (node (lf 3288473609) (lf 15704342612) (lf 3288473609) (lf 3288473609)) (lf 1392794) (lf 7315693613) (lf 327691)) (node (node (lf 14698127515) (lf 1080990362460094566) (lf 14698127515) (lf 14698127515)) (lf 13356277897) (lf 958549) (lf 8633850931400998748188)) (node (node (lf 11476983971) (lf 936849888703545382) (lf 11476983971) (lf 11476983971)) (lf 52232641372183) (lf 3195163) (lf 15704342568))) (node (node (node (lf 9740061023700435124228) (lf 12214796342) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62125695672337) (lf 13208400238163494748198) (lf 3457387)) (node (node (lf 1204243) (lf 15704342624) (lf 1204243) (lf 1204243)) (lf 12819292319) (lf 7449927759) (lf 12886007872)) (node (node (lf 86322065875085) (lf 8191210127429340741640) (lf 86322065875085) (lf 86322065875085)) (lf 12175328513094792527882) (lf 893021) (lf 8855301932278463594524)) (node (node (lf 127005875364007) (lf 130857454469230) (lf 127005875364007) (lf 127005875364007)) (lf 999920078253867210) (lf 3457321) (lf 7084369473998944649260)))) (node (node (node (node (lf 155659) (lf 119858310889516) (lf 155659) (lf 155659)) (lf 15771984035) (lf 6510338127) (lf 3195205)) (node (node (lf 702640716170477700) (lf 126456722931776) (lf 702640716170477700) (lf 702640716170477700)) (lf 3691405347) (lf 132506789404901) (lf 3539321)) (node (node (lf 10256632915856606773254) (lf 125352379449428) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1597507) (lf 1657386792527724592) (lf 125351037141003)) (node (node (lf 6375858207) (lf 1044931879968833548) (lf 6375858207) (lf 6375858207)) (lf 14027448523) (lf 3350935) (lf 8855419025868775440412))) (node (node (node (lf 1335435) (lf 1080958476085805100) (lf 1335435) (lf 1335435)) (lf 3288719403) (lf 12986944728738600452128) (lf 3244369)) (node (node (lf 1433735) (lf 981890279936835648) (lf 1433735) (lf 1433735)) (lf 1107989974287311014) (lf 129207851638955) (lf 3539327)) (node (node (lf 12416458889) (lf 1026940569861783642) (lf 12416458889) (lf 12416458889)) (lf 15369543813) (lf 974947) (lf 10469310492)) (node (node (lf 10625612834976808796176) (lf 7305658338692754096160) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1728595) (lf 3244303) (lf 981884780365135912))) (node (node (node (lf 1220741) (lf 1053936878858616876) (lf 1220741) (lf 1220741)) (lf 16040452267) (lf 15772442787) (lf 3490145)) (node (node (lf 5436219409) (lf 786518) (lf 5436219409) (lf 5436219409)) (lf 1564735) (lf 16175177957) (lf 9060679720)) (node (node (lf 1286173) (lf 5460866824533992112136) (lf 1286173) (lf 1286173)) (lf 1630345) (lf 8121147479) (lf 100066027552796)) (node (node (lf 1417349) (lf 8191210143922015158310) (lf 1417349) (lf 1417349)) (lf 1794139) (lf 3326235) (lf 8053751848))) (node (node (node (lf 1187977) (lf 100063611895862) (lf 1187977) (lf 1187977)) (lf 91880723694654925561987088) (lf 135805726957799) (lf 3309935)) (node (node (lf 3422740499) (lf 128658162139236) (lf 3422740499) (lf 3422740499)) (lf 35738356162593) (lf 132507192090831) (lf 688139)) (node (node (lf 121506840682637) (lf 6124985642184786214924) (lf 121506840682637) (lf 121506840682637)) (lf 129207314768067) (lf 2105581) (lf 119857237147676)) (node (lf 26940786663433) (lf 999919527894007962) (lf 3326251) (lf 8412535047308448284716)))) (node (node (node (node (lf 548883) (lf 128654404042796) (lf 548883) (lf 548883)) (lf 33538124898317) (lf 6376087583) (lf 3162439)) (node (node (lf 647185) (lf 981890277923520576) (lf 647185) (lf 647185)) (lf 1499191) (lf 131957033582820) (lf 3391869)) (node (node (lf 12282159251) (lf 119854821228630) (lf 12282159251) (lf 12282159251)) (lf 13356277955) (lf 132507192074417) (lf 125351037157387)) (node (node (lf 14966595743) (lf 828753600833699860) (lf 14966595743) (lf 14966595743)) (lf 13893198023) (lf 3211529) (lf 1080949679992864796))) (node (node (node (lf 1597603) (lf 8634058105779951190060) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 6913040483) (lf 3424597)) (node (node (lf 1695919) (lf 8855464081656258527296) (lf 1695919) (lf 1695919)) (lf 12953526455) (lf 1062978719843958954) (lf 10470088732)) (node (node (lf 828750302433935496) (lf 1035953265466703968) (lf 828750302433935496) (lf 828750302433935496)) (lf 12027736550504854511622) (lf 811059) (lf 6715389547731715719196)) (node (node (lf 106113677893777) (lf 891813892027105312) (lf 106113677893777) (lf 106113677893777)) (lf 5839151123) (lf 3195157) (lf 105559559241768))) (node (node (node (lf 73735) (lf 8486367065097252634678) (lf 73735) (lf 73735)) (lf 1450033) (lf 1603345246266892356) (lf 3424613)) (node (node (lf 14026940557) (lf 983126) (lf 14026940557) (lf 14026940557)) (lf 4228309039) (lf 62129856929895) (lf 1026915279751708683)) (node (node (lf 33537319477269) (lf 828744803935240200) (lf 33537319477269) (lf 33537319477269)) (lf 1908933) (lf 974903) (lf 105563585773596)) (node (node (lf 30239724216359) (lf 936849889374634032) (lf 30239724216359) (lf 30239724216359)) (lf 12765570287955624935450) (lf 3244321) (lf 1080983764853276712))) (node (node (node (lf 352267) (lf 981884782378696758) (lf 352267) (lf 352267)) (lf 106114751783085) (lf 128108608413863) (lf 3482023)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (lf 1441187618913386528) (lf 131407411994831) (lf 786443)) (node (node (lf 990878240020267148) (lf 7010429357724455305228) (lf 990878240020267148) (lf 990878240020267148)) (lf 8634058124478159274122) (lf 7449862207) (lf 128653330300956)) (node (lf 162730942472200) (lf 6241869853) (lf 3309873) (lf 105564659515436)))) (node (node (node (node (lf 1138821) (lf 1026915279752036396) (lf 1138821) (lf 1138821)) (lf 11068532865973856059404) (lf 14967062686) (lf 3293511)) (node (node (lf 1187975) (lf 105561170018368) (lf 1187975) (lf 1187975)) (lf 11437512784544503578662) (lf 13355938164705535475754) (lf 3506557)) (node (node (lf 12416458903) (lf 1080989262411497558) (lf 12416458903) (lf 12416458903)) (lf 13624729795) (lf 132506789224625) (lf 1053962168632688730)) (node (node (lf 12819095703) (lf 6125039690877872898070) (lf 12819095703) (lf 12819095703)) (lf 16040714439) (lf 3326217) (lf 8855473069064303984668))) (node (node (node (lf 4630585349) (lf 1035922479141093420) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 15504023779) (lf 3490135)) (node (node (lf 2214731789) (lf 14630469716) (lf 2214731789) (lf 2214731789)) (lf 12819194011) (lf 7315742821) (lf 85770967367708)) (node (node (lf 87421711769747) (lf 128650914381920) (lf 87421711769747) (lf 87421711769747)) (lf 15503843527) (lf 1859795) (lf 8043555121041219354652)) (node (node (lf 2886000675) (lf 855785095410728998) (lf 2886000675) (lf 2886000675)) (lf 12544308438262509879364) (lf 3227927) (lf 14630469672))) (node (node (node (lf 1122439) (lf 125356540198966) (lf 1122439) (lf 1122439)) (lf 26941055115281) (lf 1892455) (lf 3457383)) (node (node (lf 11879587985) (lf 131956025983066) (lf 11879587985) (lf 11879587985)) (lf 12953575599) (lf 7584210991) (lf 981884783385329718)) (node (node (lf 85837127663781805736280076) (lf 891813890416492552) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1908873) (lf 16577773750) (lf 864776896805077020)) (node (node (lf 88859811120685952419553286) (lf 127556637884486) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 121510733373595) (lf 3227943) (lf 1080989262411497512))) (node (node (node (lf 1400971) (lf 8855473083357955145782) (lf 1400971) (lf 1400971)) (lf 132504104607917) (lf 131407143297191) (lf 3473779)) (node (node (lf 1243008891726479364) (lf 16107110512) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 141300197744817) (lf 8855513644349823500462) (lf 15704342535)) (node (node (lf 2214846487) (lf 7674512144379207122956) (lf 2214846487) (lf 2214846487)) (lf 6376005711) (lf 210014103650366) (lf 1053928081825890332)) (node (lf 10994736874783114616842) (lf 14832853149) (lf 3244351) (lf 864785692898099244))))) (node (node (node (node (node (lf 155653) (lf 864785694508711980) (lf 155653) (lf 155653)) (lf 129204227498147) (lf 53332690001999) (lf 3440961)) (node (node (lf 9887652997286160605194) (lf 119859653066816) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 1080961229026328720) (lf 9076843046387410583718) (lf 3449251)) (node (node (lf 1220741) (lf 8053850196) (lf 1220741) (lf 1220741)) (lf 1153027620231119008) (lf 62129856716849) (lf 1106040)) (node (node (lf 6375596059) (lf 7453178237092054122508) (lf 6375596059) (lf 6375596059)) (lf 6375989319) (lf 3252619) (lf 8412697168098940895260))) (node (node (node (lf 1335431) (lf 94564443144236) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 53332689952801) (lf 3342667)) (node (node (lf 1433739) (lf 8486484164185122619456) (lf 1433739) (lf 1433739)) (lf 135802102669479) (lf 131407411962059) (lf 3441023)) (node (node (lf 1319061) (lf 8486529214475047567450) (lf 1319061) (lf 1319061)) (lf 1459212463387459588) (lf 9445818464106941382832) (lf 8053850123)) (node (node (lf 53328528793629) (lf 909828290133966874) (lf 53328528793629) (lf 53328528793629)) (lf 12396716473473078771728) (lf 3326221) (lf 94564442800168))) (node (node (node (lf 10000375941) (lf 1026915281094344748) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 15504007363) (lf 3318163)) (node (node (lf 5435957257) (lf 16107044948) (lf 5435957257) (lf 5435957257)) (lf 4362575917) (lf 16175177963) (lf 9060384808)) (node (node (lf 10671579283) (lf 1080992561483350122) (lf 10671579283) (lf 10671579283)) (lf 1712327) (lf 2023543) (lf 8855211860285916020764)) (node (node (lf 15235113123) (lf 999900283486847014) (lf 15235113123) (lf 15235113123)) (lf 65426780905495) (lf 3244315) (lf 16107044904))) (node (node (node (lf 1188959098322862084) (lf 1053942375477051446) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 35737416572945) (lf 13208400242012120989734) (lf 3162479)) (node (node (lf 1543675923) (lf 16107044960) (lf 1543675923) (lf 1543675923)) (lf 864796144030826654) (lf 7449927727) (lf 12885426187)) (node (node (lf 121506572230805) (lf 5534689831825006821388) (lf 121506572230805) (lf 121506572230805)) (lf 99740291233317385788735498) (lf 892989) (lf 864776898415689756)) (node (lf 819750800901554310) (lf 999920078253867162) (lf 3195179) (lf 100067101294636)))) (node (node (node (node (lf 286731) (lf 11543511084) (lf 286731) (lf 286731)) (lf 8633859947400709554314) (lf 6510338079) (lf 3227973)) (node (node (lf 774698310208405636) (lf 128655746220096) (lf 774698310208405636) (lf 774698310208405636)) (lf 3691405331) (lf 15638257893) (lf 3187075)) (node (node (lf 10256777031044682629126) (lf 131949449314388) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4765294659) (lf 132507192107241) (lf 128651921014868)) (node (node (lf 10805829787) (lf 909828289194442764) (lf 10805829787) (lf 10805829787)) (lf 14027448519) (lf 3482023) (lf 981870488727535644))) (node (node (node (lf 1597579) (lf 94566053756972) (lf 1597579) (lf 1597579)) (lf 3288719399) (lf 1585320401457250336) (lf 3342673)) (node (node (lf 1695879) (lf 1026926274868412480) (lf 1695879) (lf 1695879)) (lf 1107989974287310998) (lf 1071986469458690250) (lf 9060024331)) (node (node (lf 1319049) (lf 1035947769116541018) (lf 1319049) (lf 1319049)) (lf 1630279) (lf 974931) (lf 981870486713860124)) (node (node (lf 10625756950164884652048) (lf 1044926383752790048) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5839167571) (lf 3260687) (lf 100063611633704))) (node (node (node (lf 13221666949) (lf 1080958476622889004) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 1876069) (lf 3514795)) (node (node (lf 9731940489) (lf 15301640278) (lf 9731940489) (lf 9731940489)) (lf 35738356211759) (lf 16175177901) (lf 11543085067)) (node (node (lf 18143888236565) (lf 1044912088490803208) (lf 18143888236565) (lf 18143888236565)) (lf 15637995657) (lf 8121147447) (lf 8043600157037493141532)) (node (node (lf 1876141) (lf 1044931881982099498) (lf 1876141) (lf 1876141)) (lf 52232909840411) (lf 3391773) (lf 119852807929896))) (node (node (node (lf 1138699) (lf 8412697182392592056374) (lf 1138699) (lf 1138699)) (lf 91882494582086001678942224) (lf 131407277777095) (lf 3342703)) (node (node (lf 10403094675) (lf 131956697071716) (lf 10403094675) (lf 10403094675)) (lf 1441187619047702576) (lf 132507192090799) (lf 1106006)) (node (node (lf 720662262378037388) (lf 6272559594774731063308) (lf 720662262378037388) (lf 720662262378037388)) (lf 981897982089117834) (lf 2105565) (lf 10469769244)) (node (lf 162730942472230) (lf 1810525) (lf 3391789) (lf 8486322023603420708908)))) (node (node (node (node (lf 548899) (lf 131952938975276) (lf 548899) (lf 548899)) (lf 11068316686594672508940) (lf 6376054863) (lf 3211591)) (node (node (lf 647215) (lf 1026926274868314176) (lf 647215) (lf 647215)) (lf 30239992635415) (lf 1925227) (lf 3416479)) (node (node (lf 819742003734659206) (lf 125351037239382) (lf 819742003734659206) (lf 819742003734659206)) (lf 13624713411) (lf 132507191877809) (lf 9060679766)) (node (node (lf 10671579287) (lf 1044926382947483668) (lf 10671579287) (lf 10671579287)) (lf 14966972619) (lf 3227913) (lf 85769960816668))) (node (node (node (lf 7158066364012550996100) (lf 8855419034664868462636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 4228243499) (lf 7181475939) (lf 3490133)) (node (node (lf 7600842271574581133446) (lf 1026926276210622528) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1515703) (lf 1071985919098699946) (lf 10469212171)) (node (node (lf 1269787) (lf 1080989262411497568) (lf 1269787) (lf 1269787)) (lf 98531217821735768159698950) (lf 13651122103079349665842) (lf 7084324429206577840156)) (node (node (lf 12953329809) (lf 828755801064947750) (lf 12953329809) (lf 12953329809)) (lf 14698569923) (lf 3227925) (lf 1026926274868150312))) (node (node (node (lf 188423) (lf 864791192066850870) (lf 188423) (lf 188423)) (lf 26941189365801) (lf 15638241477) (lf 3457381)) (node (node (lf 10805715081) (lf 14630518874) (lf 10805715081) (lf 10805715081)) (lf 4228309023) (lf 7584211051) (lf 1053936877918584843)) (node (node (lf 33537319477261) (lf 828750301493461000) (lf 33537319477261) (lf 33537319477261)) (lf 1613961) (lf 7986798647) (lf 864776895999770652)) (node (node (lf 56628540153895) (lf 999900284157935664) (lf 56628540153895) (lf 56628540153895)) (lf 12765561280206010400794) (lf 3277089) (lf 119854821228584))) (node (node (node (lf 614411) (lf 1026920777310273590) (lf 614411) (lf 614411)) (lf 132503030849709) (lf 131407143526599) (lf 3359091)) (node (node (lf 14161240211) (lf 15436021862) (lf 14161240211) (lf 14161240211)) (lf 106115691389105) (lf 131407411994799) (lf 15301640203)) (node (node (lf 990879889489035404) (lf 7231790286609372577804) (lf 990879889489035404) (lf 990879889489035404)) (lf 1695823) (lf 210014640652382) (lf 131951865233436)) (node (lf 1400875) (lf 6510321749) (lf 3359031) (lf 864785692092792876)))) (node (node (node (node (lf 1204357) (lf 1053936877918912556) (lf 1204357) (lf 1204357)) (lf 11879686315) (lf 122610177917086) (lf 3342663)) (node (node (lf 1302673) (lf 105559559422016) (lf 1302673) (lf 1302673)) (lf 11437512784544503480342) (lf 13355938164705535279146) (lf 3539325)) (node (node (lf 1319063) (lf 1053968763756265558) (lf 1319063) (lf 1319063)) (lf 14161633475) (lf 9445818464107210014928) (lf 119854821228551)) (node (node (lf 14966579351) (lf 828750302432985110) (lf 14966579351) (lf 14966579351)) (lf 16040845519) (lf 3178765) (lf 8855491083462813499420))) (node (node (node (lf 1409392645) (lf 1053936877919010860) (lf 1409392645) (lf 1409392645)) (lf 7449600047) (lf 15772459235) (lf 3359067)) (node (node (lf 3288473613) (lf 786516) (lf 3288473613) (lf 3288473613)) (lf 1556650) (lf 7315742765) (lf 1035913685262712860)) (node (node (lf 10671595675) (lf 1053967665184194660) (lf 10671595675) (lf 10671595675)) (lf 1035941177349128326) (lf 16510632146) (lf 774704904257503260)) (node (node (lf 1368227) (lf 882806693175001126) (lf 1368227) (lf 1368227)) (lf 12544308438262509879316) (lf 3277079) (lf 786472))) (node (node (node (lf 1237127) (lf 126456051843126) (lf 1237127) (lf 1237127)) (lf 62125695672361) (lf 61029808136231) (lf 3359083)) (node (node (lf 14027071633) (lf 14630715482) (lf 14027071633) (lf 14027071633)) (lf 12953575583) (lf 7449960551) (lf 1026920777309929483)) (node (node (lf 85837127663780156267462668) (lf 936849886690279432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1044949476048404616) (lf 206716307161204) (lf 8412580074508629049372)) (node (node (lf 88859811120685952352403462) (lf 127556906319946) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 122610245066955) (lf 3260711) (lf 125352379449384))) (node (node (node (lf 1663115) (lf 1053942376416755766) (lf 1663115) (lf 1663115)) (lf 132503030833297) (lf 135805189808295) (lf 3252619)) (node (node (lf 1220755) (lf 125351037157460) (lf 1220755) (lf 1220755)) (lf 141300197744801) (lf 1080995317913600174) (lf 15704342539)) (node (node (lf 4228128799) (lf 8191020978444014092300) (lf 4228128799) (lf 4228128799)) (lf 7449747535) (lf 17248952513) (lf 1080949679992766492)) (node (lf 10994736874783047434250) (lf 14832844956) (lf 3277119) (lf 8412580083304722071596))))) (node (node (node (node (node (lf 286725) (lf 11543412780) (lf 286725) (lf 286725)) (lf 15772000427) (lf 6510338135) (lf 3522881)) (node (node (lf 95118293082253) (lf 12885688384) (lf 95118293082253) (lf 95118293082253)) (lf 1080969475564880016) (lf 9076870068535266164902) (lf 3473785)) (node (node (lf 10537312389) (lf 1053967664244621396) (lf 10537312389) (lf 10537312389)) (lf 1153027620231053472) (lf 1657386792662171728) (lf 983051)) (node (node (lf 4228112407) (lf 828753600296828940) (lf 4228112407) (lf 4228112407)) (lf 7449731143) (lf 3285391) (lf 8486484144393913319452))) (node (node (node (lf 1597575) (lf 1026915279752052780) (lf 1597575) (lf 1597575)) (lf 1062946280693907596) (lf 1585320401457348688) (lf 3178833)) (node (node (lf 1695883) (lf 8634058116775067467840) (lf 1695883) (lf 1695883)) (lf 105015642742935) (lf 131407411962027) (lf 3473791)) (node (node (lf 1220745) (lf 8634103167064992415834) (lf 1220745) (lf 1220745)) (lf 1459221259480481796) (lf 9445818463007429755056) (lf 9329115232)) (node (node (lf 53328528777233) (lf 127555698114586) (lf 53328528777233) (lf 53328528777233)) (lf 16174948559) (lf 3162383) (lf 1026915279751708712))) (node (node (node (lf 1155205) (lf 8855473077860397006892) (lf 1155205) (lf 1155205)) (lf 11745452199) (lf 15504007331) (lf 3408225)) (node (node (lf 3288604689) (lf 983124) (lf 3288604689) (lf 3288604689)) (lf 4362575901) (lf 15906726117) (lf 9060401192)) (node (node (lf 14698111123) (lf 666609718516678668) (lf 14698111123) (lf 14698111123)) (lf 15638077639) (lf 991351) (lf 774704905868115996)) (node (node (lf 1417379) (lf 127555698212902) (lf 1417379) (lf 1417379)) (lf 12618104422856248672326) (lf 3277083) (lf 983080))) (node (node (node (lf 9740061023700435124228) (lf 100063611879478) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62126769446953) (lf 131407277777123) (lf 3244399)) (node (node (lf 1812111379) (lf 983136) (lf 1812111379) (lf 1812111379)) (lf 1581121) (lf 110620845065368920025317422) (lf 981890280943468608)) (node (node (lf 121506572230797) (lf 5682263784414951669772) (lf 121506572230797) (lf 121506572230797)) (lf 120410416439491) (lf 761917) (lf 10469670940)) (node (lf 1035923583015338118) (lf 999920078253801626) (lf 3244331) (lf 8043600165833586163756)))) (node (node (node (node (lf 548875) (lf 125355869110316) (lf 548875) (lf 548875)) (lf 1417261) (lf 6376087639) (lf 3293509)) (node (node (lf 774704907278172292) (lf 131954281152576) (lf 774704907278172292) (lf 774704907278172292)) (lf 1515669) (lf 16175145191) (lf 3219847)) (node (node (lf 84023517546408279781031942) (lf 1026940568519524438) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 5033730115) (lf 141303419363561) (lf 9060679764)) (node (node (lf 10805829783) (lf 127555697999884) (lf 10805829783) (lf 10805829783)) (lf 14966989007) (lf 3514795) (lf 1026906483659112476))) (node (node (node (lf 1335443) (lf 8412697176895033917484) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 1585320401323032608) (lf 3375445)) (node (node (lf 1433759) (lf 1053947873035288640) (lf 1433759) (lf 1433759)) (lf 1107986675685179542) (lf 1071986469458690218) (lf 85770966990876)) (node (node (lf 1515681) (lf 1053962167626055770) (lf 1515681) (lf 1515681)) (lf 12027664488512300269574) (lf 974899) (lf 1026906483658653724)) (node (node (lf 10625756967207516225552) (lf 828759099197227040) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 6107603027) (lf 3293455) (lf 12885426216))) (node (node (node (lf 1613957) (lf 105565330604086) (lf 1613957) (lf 1613957)) (lf 16040452263) (lf 13134604257418382426180) (lf 3375461)) (node (node (lf 10805715085) (lf 15704342614) (lf 10805715085) (lf 10805715085)) (lf 35738356211743) (lf 15906676909) (lf 11543863340)) (node (node (lf 18143888236557) (lf 1044916486537379848) (lf 18143888236557) (lf 18143888236557)) (lf 1712325) (lf 974951) (lf 8855256896282189807644)) (node (node (lf 1876101) (lf 127555698245674) (lf 1876101) (lf 1876101)) (lf 12765570287955625001034) (lf 3522845) (lf 8053768232))) (node (node (node (lf 106507) (lf 8634058111277509328950) (lf 106507) (lf 106507)) (lf 91882494649641645491191824) (lf 131407277777063) (lf 3408241)) (node (node (lf 14161191059) (lf 15301804132) (lf 14161191059) (lf 14161191059)) (lf 1441187619047702560) (lf 132507192058063) (lf 14630469643)) (node (node (lf 990879889489084564) (lf 6493920523659648335884) (lf 990879889489084564) (lf 990879889489084564)) (lf 1053955576127045770) (lf 1941725) (lf 125354795368476)) (node (lf 162730472685576) (lf 6510321755) (lf 3457325) (lf 8855256905078282829868)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543707692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11068532865974057410602) (lf 14967062734) (lf 3227975)) (node (node (lf 81605370723245044590002182) (lf 1053947873035190336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 34638307581975) (lf 61030076604459) (lf 3441021)) (node (node (lf 10805764245) (lf 8053850198) (lf 10805764245) (lf 10805764245)) (lf 14161584323) (lf 132507057856689) (lf 9329115222)) (node (node (lf 12819095707) (lf 1044931880505704468) (lf 12819095707) (lf 12819095707)) (lf 16040714443) (lf 3260681) (lf 8486529180390187106332))) (node (node (node (lf 872488965) (lf 981879284820557868) (lf 872488965) (lf 872488965)) (lf 7449468971) (lf 7181492323) (lf 3359063)) (node (node (lf 1187857) (lf 1053947873974894656) (lf 1187857) (lf 1187857)) (lf 12953526455) (lf 1941613) (lf 10470121500)) (node (node (lf 10404098780955983101962) (lf 125352379449440) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 13893165251) (lf 2023651) (lf 94568469331996)) (node (node (lf 864779649745649808) (lf 828759099599880230) (lf 864779649745649808) (lf 864779649745649808)) (lf 14698569875) (lf 3162391) (lf 105561169854504))) (node (node (node (lf 319495) (lf 12214501430) (lf 319495) (lf 319495)) (lf 62125695688745) (lf 15906676933) (lf 3408231)) (node (node (lf 11879456905) (lf 125358956118106) (lf 11879456905) (lf 11879456905)) (lf 11732417495893667069982) (lf 7584211047) (lf 12214919222)) (node (node (lf 51129505521677) (lf 1044923083607244808) (lf 51129505521677) (lf 51129505521677)) (lf 1908945) (lf 7986667575) (lf 864776896133988380)) (node (node (lf 88858040197222780681601030) (lf 127555698294832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 122610379350219) (lf 3162407) (lf 125351037239336))) (node (node (node (lf 1155211) (lf 100063611977782) (lf 1155211) (lf 1155211)) (lf 132504104607919) (lf 127008828350631) (lf 3391859)) (node (node (lf 945840594210685075) (lf 131957099724906) (lf 945840594210685075) (lf 945840594210685075)) (lf 106115691389089) (lf 1080995317913796814) (lf 15301959780)) (node (node (lf 1302559) (lf 7305577262904345001996) (lf 1302559) (lf 1302559)) (lf 5436465227) (lf 210014640652350) (lf 10469965852)) (node (lf 10994466657705893576714) (lf 6510321693) (lf 3408183) (lf 864785692227010604)))) (node (node (node (node (lf 1335429) (lf 1080958476085788716) (lf 1335429) (lf 1335429)) (lf 11611234445) (lf 14966964382) (lf 3162443)) (node (node (lf 1433745) (lf 1026926274868330560) (lf 1433745) (lf 1433745)) (lf 105015777091751) (lf 13355929156955920744490) (lf 3359103)) (node (node (lf 1237129) (lf 1026940568519573594) (lf 1237129) (lf 1237129)) (lf 15235375299) (lf 9445818464107210014896) (lf 125351037239303)) (node (node (lf 14966841503) (lf 828753600967917590) (lf 14966841503) (lf 14966841503)) (lf 1712209) (lf 3195149) (lf 1080949680529866780))) (node (node (node (lf 4630618117) (lf 1080958476085887020) (lf 4630618117) (lf 4630618117)) (lf 11879702699) (lf 15369789635) (lf 3391835)) (node (node (lf 5435957261) (lf 15301640276) (lf 5435957261) (lf 5435957261)) (lf 1556634) (lf 7584194661) (lf 1080949681536499740)) (node (node (lf 10537361555) (lf 1080989262948466788) (lf 10537361555) (lf 10537361555)) (lf 1630405) (lf 991349) (lf 8412490002516081475612)) (node (node (lf 1400995) (lf 891813892429758502) (lf 1400995) (lf 1400995)) (lf 12544308438262509764628) (lf 3293463) (lf 15301640232))) (node (node (node (lf 1368199) (lf 128655075131446) (lf 1368199) (lf 1368199)) (lf 35737416605713) (lf 13208400242012121219142) (lf 3391851)) (node (node (lf 14027202705) (lf 15301640288) (lf 14027202705) (lf 14027202705)) (lf 106115691372703) (lf 7449960527) (lf 1035927978913873974)) (node (node (lf 88521223397517) (lf 999900281473581064) (lf 88521223397517) (lf 88521223397517)) (lf 1663051) (lf 206716307161204) (lf 8486367050803601473564)) (node (node (lf 100617059360931) (lf 127557308973136) (lf 100617059360931) (lf 100617059360931)) (lf 122610245001371) (lf 3309863) (lf 128650914381864))) (node (node (node (lf 80999653353768227677749252) (lf 1080963974181027894) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 132504104607889) (lf 9076870068535266394310) (lf 3375481)) (node (node (lf 10537312403) (lf 8053768276) (lf 10537312403) (lf 10537312403)) (lf 106115288670369) (lf 1080995317645164718) (lf 15704612970)) (node (node (lf 6375612447) (lf 1044916486805815308) (lf 6375612447) (lf 6375612447)) (lf 5302214727) (lf 17248944320) (lf 1026906483659030556)) (node (lf 11745468587) (lf 1826911) (lf 3309887) (lf 8486367059599694495788))))) (node (node (node (node (node (lf 548869) (lf 11543429164) (lf 548869) (lf 548869)) (lf 15772016811) (lf 53332690001951) (lf 3547567)) (node (node (lf 95118293049477) (lf 125357211287616) (lf 95118293049477) (lf 95118293049477)) (lf 1080969475564863632) (lf 9076870067985174806694) (lf 3506553)) (node (node (lf 47832447049751) (lf 1080989262411497556) (lf 47832447049751) (lf 47832447049751)) (lf 1153027619828400288) (lf 1657386792662171696) (lf 9060401236)) (node (node (lf 6375596055) (lf 1044926382410612748) (lf 6375596055) (lf 6375596055)) (lf 7449862223) (lf 3318163) (lf 8634058096983858167836))) (node (node (node (lf 1204363) (lf 1053936877918928940) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 1585320401457348640) (lf 3211601)) (node (node (lf 1302663) (lf 8855419045659984740416) (lf 1302663) (lf 1302663)) (lf 855785096552431766) (lf 131407411765419) (lf 3506559)) (node (node (lf 1515669) (lf 8855464095949909688410) (lf 1515669) (lf 1515669)) (lf 15369543875) (lf 958547) (lf 1053967664244621323)) (node (node (lf 53330676293661) (lf 828753601639006240) (lf 53330676293661) (lf 53330676293661)) (lf 16174948497) (lf 3211535) (lf 94566053412904))) (node (node (node (lf 13221601413) (lf 8855491092258906521644) (lf 13221601413) (lf 13221601413)) (lf 12819226795) (lf 15772442819) (lf 3440993)) (node (node (lf 5436088337) (lf 14630469718) (lf 5436088337) (lf 5436088337)) (lf 4094009373) (lf 15906726061) (lf 125351036780555)) (node (node (lf 8043492070650799079562) (lf 101166210785318) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1908935) (lf 8121147495) (lf 7084369465202851627036)) (node (node (lf 1876131) (lf 1071957877524906022) (lf 1876131) (lf 1876131)) (lf 12618104422856248672278) (lf 3293467) (lf 119852807913512))) (node (node (node (lf 1188972292932182022) (lf 1026920777310191670) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 62125695639569) (lf 128108608643239) (lf 3285391)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (lf 35738356260897) (lf 132507192090855) (lf 1106004)) (node (node (lf 121506840682645) (lf 5903624713299868942348) (lf 121506840682645) (lf 121506840682645)) (lf 129207314800843) (lf 1711431637323710524) (lf 10469687324)) (node (lf 1035927981061849222) (lf 990912328639266970) (lf 3309867) (lf 819749696624312364)))) (node (node (node (node (lf 286739) (lf 126455380754476) (lf 286739) (lf 286739)) (lf 26941055131661) (lf 6376087631) (lf 3342661)) (node (node (lf 253969) (lf 12885884992) (lf 253969) (lf 253969)) (lf 1507476) (lf 16175145189) (lf 3375485)) (node (node (lf 10671546515) (lf 1053962166686400598) (lf 10671546515) (lf 10671546515)) (lf 5033746499) (lf 132507192074449) (lf 9329115220)) (node (node (lf 12819112095) (lf 1044946173620207628) (lf 12819112095) (lf 12819112095)) (lf 16040730831) (lf 3178761) (lf 1053928081825988636))) (node (node (node (lf 1597587) (lf 8486484153190006341676) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 1859683) (lf 3391829)) (node (node (lf 1695903) (lf 105561170116672) (lf 1695903) (lf 1695903)) (lf 1107989974220062870) (lf 1071986469458493610) (lf 85764591550475)) (node (node (lf 1515657) (lf 1080983765390327898) (lf 1515657) (lf 1515657)) (lf 12027736546106338197510) (lf 811091) (lf 85769960357916)) (node (node (lf 12953329823) (lf 1044931881311010848) (lf 12953329823) (lf 12953329823)) (lf 6107619411) (lf 3326223) (lf 981890277923356712))) (node (node (node (lf 1105927) (lf 8043645207327418089526) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 1603345246266892386) (lf 3391845)) (node (node (lf 11879456909) (lf 16107044950) (lf 11879456909) (lf 11879456909)) (lf 4362592311) (lf 1957999) (lf 981879285827190828)) (node (node (lf 18143888187405) (lf 5903633718300100444168) (lf 18143888187405) (lf 18143888187405)) (lf 15638077637) (lf 974935) (lf 819740902141902876)) (node (node (lf 125355869618308) (lf 1044946175633473578) (lf 125355869618308) (lf 125355869618308)) (lf 12765570287955625000986) (lf 3178785) (lf 1026940568519524392))) (node (node (node (lf 221195) (lf 8855419040162426601526) (lf 221195) (lf 221195)) (lf 91882494649641645491159056) (lf 135805324288167) (lf 3457393)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 1441187619047604256) (lf 132507192058031) (lf 1106016)) (node (node (lf 990879889489084556) (lf 828743704692031500) (lf 990879889489084556) (lf 990879889489084556)) (lf 1053962173196812426) (lf 17181802716) (lf 126454307012636)) (node (lf 1333091880732508168) (lf 6241869909) (lf 3522861) (lf 819749698234925100)))) (node (node (node (node (lf 1106053) (lf 981879282807242796) (lf 1106053) (lf 1106053)) (lf 11068532859376786292748) (lf 122610177917086) (lf 3260743)) (node (node (lf 1187979) (lf 1080969471202066496) (lf 1187979) (lf 1187979)) (lf 11437260579116744491030) (lf 13355938164705535475786) (lf 3473789)) (node (node (lf 1237141) (lf 1035953265466703958) (lf 1237141) (lf 1237141)) (lf 15235326147) (lf 141303419314353) (lf 1053962166686400519)) (node (node (lf 14966579355) (lf 828747003898052630) (lf 14966579355) (lf 14966579355)) (lf 14966972615) (lf 3293449) (lf 8855464061865049227292))) (node (node (node (lf 1409359877) (lf 1026915279752134700) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 6913024035) (lf 3424599)) (node (node (lf 1140957193) (lf 1080969471739166784) (lf 1140957193) (lf 1140957193)) (lf 1581241) (lf 7584194667) (lf 85770967351324)) (node (node (lf 10404368998033136959498) (lf 126451891093600) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 15503777987) (lf 2023635) (lf 774704903452196892)) (node (node (lf 1335331) (lf 1044931881713664038) (lf 1335331) (lf 1335331)) (lf 119860928987282) (lf 3211543) (lf 688168))) (node (node (node (lf 581639) (lf 12214599734) (lf 581639) (lf 581639)) (lf 35737416605737) (lf 1062977070778040516) (lf 3424615)) (node (node (lf 14026940553) (lf 128657491050586) (lf 14026940553) (lf 14026940553)) (lf 12953575607) (lf 7584211023) (lf 100064618528822)) (node (node (lf 85837127663781805736280084) (lf 828753600028393480) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 15638077577) (lf 16577781943) (lf 8043645193033766928412)) (node (node (lf 88859811084653856798556166) (lf 127556503666756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 122610379350171) (lf 3211559) (lf 8053850152))) (node (node (node (lf 1269899) (lf 1026920778652483638) (lf 1269899) (lf 1269899)) (lf 106114751766673) (lf 135805726941383) (lf 3424627)) (node (node (lf 1220629) (lf 15704457322) (lf 1220629) (lf 1220629)) (lf 106115691323553) (lf 1080995317913796782) (lf 15435874315)) (node (node (lf 2214846491) (lf 7453151215494289850380) (lf 2214846491) (lf 2214846491)) (lf 5436465223) (lf 210014640521278) (lf 1026906483659014172)) (node (lf 90068884478223274941366282) (lf 6241820701) (lf 3424567) (lf 8043645201829859950636)))) (node (node (node (node (lf 1597573) (lf 94566053740588) (lf 1597573) (lf 1597573)) (lf 130303739125901) (lf 122610177917086) (lf 3195211)) (node (node (lf 1695889) (lf 981890278326222912) (lf 1695889) (lf 1695889)) (lf 135802505339063) (lf 13355938164155175485482) (lf 3383707)) (node (node (lf 1515671) (lf 1053962166686449754) (lf 1515671) (lf 1515671)) (lf 8338874188302428700867) (lf 8892402629997261095088) (lf 125351037239307)) (node (node (lf 1318945) (lf 127555698081814) (lf 1318945) (lf 1318945)) (lf 1513262256791076880) (lf 3244301) (lf 11543085096))) (node (node (node (lf 4630683653) (lf 94566053838892) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 15369789603) (lf 3440987)) (node (node (lf 2214731785) (lf 15435874388) (lf 2214731785) (lf 2214731785)) (lf 12752076954) (lf 7584194605) (lf 327687)) (node (node (lf 120407060603027) (lf 1053968764695822438) (lf 120407060603027) (lf 120407060603027)) (lf 15637995717) (lf 958565) (lf 8486276978811053899804)) (node (node (lf 1859747) (lf 909828290939273254) (lf 1859747) (lf 1859747)) (lf 47834326425623) (lf 3326231) (lf 15435874344))) (node (node (node (lf 1630343) (lf 131953610063926) (lf 1630343) (lf 1630343)) (lf 62126769446957) (lf 13208400242012121219110) (lf 3441003)) (node (node (lf 7674638256168252833928) (lf 15435874400) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819292335) (lf 7449960495) (lf 12885426183)) (node (node (lf 121506840682651) (lf 127555697967112) (lf 121506840682651) (lf 121506840682651)) (lf 12175256455500754599946) (lf 206716307161204) (lf 8633941003393546321948)) (node (node (lf 127005875298467) (lf 127558248497246) (lf 127005875298467) (lf 127005875298467)) (lf 120410684874907) (lf 3326247) (lf 131949449314344))) (node (node (node (lf 9887580933094851559428) (lf 12885590080) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 864788446912544912) (lf 9076870068535266394278) (lf 3408249)) (node (node (lf 10537312389) (lf 1053962166686400596) (lf 10537312389) (lf 10537312389)) (lf 869299194036617376) (lf 1076488969238724782) (lf 16107044871)) (node (node (lf 2080595991) (lf 8781316788803793485836) (lf 2080595991) (lf 2080595991)) (lf 6375989323) (lf 3187075) (lf 1080949679992782876)) (node (lf 129204361732267) (lf 53332690034775) (lf 3350935) (lf 8633941012189639344172))))))
set_option maxRecDepth 524288 in
private def p19099 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x436029810c8217014c085410980a604221afc07306bd01fe036807e810701b404143bd8a820ef21ddc541077507ee03881fa86c701cc1b143b98a820ee20fcc07103f119ae4f589e88cd30b0c4f244518a7e1142226c53f0899113e29f844e8ccf1a0c33b46578d06195a31bc6830c6d17de34185f68ca31a0c32846638d261a422f5c6930bd5172e34985ca8b6719ec2d9464b8d162a3230ec68b0cc5181e345861c8c0b181c30245ef8c0e17ba2e6c6070b99192632586488c83192c32046398c9618e2330c6710cc1196633886588ca719c4329465b8d3e196a2ffc5ff0cd518ae2ff862a8c1f17fc30746438c8619a22e9c6670ba5005634680148c131a3430445678d36159a34ac6990acd1a4634885668d1f1a3c2b346798d2e159a2c0c6950acd14ce33c8532802b160400a4ac7830208cc16a4a3380aa28ca538c0e71487014c521413582ee04d2511c05d14e1070e03c81c293db01e4511436b80f60daa046c0750119022e03a808a83c701740f1436d80f60db21b7c07b06dd079e02e81e683cb01740f2420b80f2082a089c05b0225022603a80888ba301dc4f6414780ee051a0a5c5d1035104d603780e5029604d2562c44700652b0e2be856e8677017c19d4ac1898e08922fec6430bf92afe2b583008c4717fc3114abd80ee065c55a4abb831a02ca088c11101e92ae60dd81ce8b57092427f40958b56025255bc0dd071602ca55ac0dd15670e3405945898b120202558c07113f12abe2e7858e8b0f0144039858715392ab62e0861295230c3c5484a33846228ca555c6130c3f1a3430f45a580f208f4059406580a202542d2868b0b1e01940028a3484f709ec0594a4980a22aaa30ac0951492042a2d4c0950b4a16a4345867b0b1e1854555c063000e0cb21b8c07b06e12aa602e823f01652a960c0806f15492a560288a94954f1a842b945dd852a1772552c0e715470a544fc4aa1813e0a1254bca9706e12a7e01a8080953b0dd4028830f065d2a6e028832e953318941d04a97804a02ca54ac00700c516be2d78094952701440854a91892a0d8a542c42315092a3e2c98628951b169404a4a35946a075a33ac6930cea14ca545c519050928c65188066951302fc0f4822b0bb9293615982aa947f108c1d145dd80a2293432185dd03aa003c0028a3e949b01442cb85bd149917ee33385fa950f083413f45e78c86179a305c67b0c15186e2ff861a8b13162404a45a78b4e0252503c095140e0e7a542c0950746281e50385a4950729cc1784a81864e27ea2e2c1bb0b8929fe2c9859e94fb0fb41d783ff079d19be02e866e83eb01c40fa4a7b94da07ac2f0868494db14f45364a798586095c1784a7785660a3a53ac62b0bfe168a2d0c5e70c861682539c6810c0529c611f81e28abb1574537c5670cfe1a4c34845e18ce21782319c2b7051d16362c686328cdf08fc3374a1f943e109a536c5450ab929ae350863d8d2618f2534c26505d51a0634186808b5b16b404a4a6781ee0a3a532c6390c961a9a317c6930c5d298e080828e94c3153c20285768d3b1a7c34e8a2c94bf0e6c20d4a5d8372116c0ed45d98cf617622c9c67b0b2527e60298095149204322cec68d0b3919ce299856713f219ca52dc5770ace27e434e4a5993de1932528c07100aa06e452881f70bae178e34685e2948f015452845d5812a01fc2c4c5a50d16166a2c3c61b012a16242d7457f8baa17742bf85870b1e18645234a578b520252523ca4700c9295604a832f0b52294e33d861494a306e40eb4a4f861e0f041994a4d80c2000c084426d84da0252525c07b071202ca2c2c585012916e633d85b8949316e433d85a88b0b16142d5426d8b5a09b42f8c5870be1291e003832e8b6b1a2c2da4a4580c228c604a8a310b1d1716125805d053a078a2ddc6670b8916162c285bb021128ee51d85d4948705fc08446118d1617522e0c68d0b81173e34586108357173c0d54a418b76199c2ed4a3f8212018451ec5b514771a2c2c745b18d1a16c251cc5870bb928de350865d8d26197251ac5dd012a161c2d645838b3e160c2d980f8946706e40ea4a318d161692517c05d049619be0dd81e28b17162c33749f18a8a15d44f8855a8b1b16343434a2d8a8a15da0dfc1bf006528ae21385410756191c31883ba908309944204a29837a01140e74a278aa215da2f9c69f0be519de33b85328c631a0c318463b8d3e18ea31ac69f0c6909d613e827501652896285856e8387070c124820a944709141054a218ab6109450fc6810d06191a50ec551059e0a6250dc54107560ee250cc2bd058201e40de8247041527fe18c89fe942f01ec1c8831906e1285630b8a138cce16ea508c0a5015600ca507c5670ca21a0c34a41bf837e14ea506c39b01650c5e0c88416862b0c5418b853a9417026405381b49413036417e8284940f1a2c3124a0581f607140194a03848613f24ffc07b07220daa20cc07b062627fa20ac419015e1052500c191071a106a4ffc38906d527f62b382eb0d221a4c30049fb839a071c01949f98d3e1a3a4fbc53d0aba113c33f864f8d26193a2f6c2150ace17b4338869693eb14dc0c98195055527ce1f683ce93e319f44f7c69f0d3927b607981468abf14f42a5855e93d70b14163880093d31d84161874293cf0ebc1e649e584be12fc10a49e383a607aa2adc53d0ab5) (ReplayFast.packedGroup 6 0x2fa61e4841697cf0f740a34be58b7a17f41744be383ea179c5bb4b1785e60b8a31cc3b70a750bee17d856e8217061c1e0810a878b15241e28639162d02e60a780b900fd2f8614a868297bf15242ad4bdd878207a43624bdb83722792523c231148d1a7634e8a6c97b302a404c8284970f0fbc5c34af98ab62be433e4bd78c2e294c5098a570012042a5eac4330972113a512c50d14492f4e30f85d6890b08dc2ee4481890a14d42404bd18a8a15ca20dc3dd08352f3e187835e96df05fc5b746458c5e19145e6c3f3084d2abe0098005155d2f2e0cf81309793132422b4bc784f20c1a573c30b15cd256e02c895a978b0b3c5138bc385d61aa630286a89783086c13f4bbf87f215ba5dec05d00b60ab25ddc01d03c529262ca8617149112a625384a908f90ba60bd82e8977308ac4f2457f8afe075a5dbc23903ad2ed61cf8a8d951a18a25d9c60b0c4126be2388b74935726bc0f489aa9763027c04e84fe975f0c4c1b54bad879604da5d5c17f01ce0432338c053030e16b22f4c31d0a7517361ee89fe8a4708c40ed451f8a3e15a42914261830a043212cc073092a06e412c89e503ae19c42ef82610bfe139212cc25903ee17a42f185ff0b4e099c272425984b609642e684e4975329cc53644a3872a128c18e836c974f01740f2802901652e960c78b5496730fcc59c4b9588722e525d1c3ed08020f325d0c4d1086a125a5cfc327065200ca5cec04701192b3e03d8079159d2e6e26d845e9733074c4e24a3b947601825cbc53d07ea15725cac48b08ad2e4e03d807707f20f925c8c02903c52e3e264856e971b133c2ba4b8580ea01e413c8b848b9b190c2d6415b8ace17340ad4b8b814a028403d8077083a0f925c4c433089d1bd603d80790976130437a4b87875a0eea232c4650a752e1626582249707198424c4b81844a028c04b828495a32b4425746f58dfa2b2437a4b7f88020f3a2c6c58d0775199e33386a2962b2c542c04b7d8a7a15725bdc245038207925bcc23f16e92dde03882290b592dd60dd81e495570df4187833315560d8a5b9c381061e116c1994b7188b60cc25b7c0e70c292db6039837f0c952dae11b818914ad2da62a6857496cf03645b2c18f01652d8e06c819101651a7634e867c96c310cc4fb444d88661132537c55f058629ba5afc2c304be27f25aec50716b7162c3424ae595ca0cb2296ca6b079d12ce1b584b28537036c0668978852f0a5c296829a96b30f2c1af4b5784820b8a5aac079048e02ca5a9c0e301ce259230ac0530c292d4602680328887110c5a7c5570a752d36281826e9697064c0778112969312645a3c2c9050f07cc15d4281850e02741404b4585ae0aea207c40f09ba15ca5a1c39b14052d0626a85068c5b159459e84050c5a2be64f78572945715942028b3914560b2457c4a2b8aca28aa59fc431089d2cf61d583ba96730eac59c4b3b8c921a9a59cca61077618c43514b3789a615d259ac24705c52cce261856e966310041f68426965f19fc5364af589722bd2596c20516570504160449b896e126a594c48f08ad2c9e0a08170964b1014213449d8cf2198424e4b238b022c863408a6c963f0814160449b89a6126a58ec43b09552c6e1648b1982820af21e8c40107a1191e57b8646962f1a1c2ad4b158c620eea589c2c905792c4619286090c4d2c3e1fc814107c52c362bd856e961710fc21e803282b30fd40ac427b84e609ea1e9c3ef07a52c262ad8a7394e60bb2583c2b7060d2c1610284ac9607081415d4b01837a082a57ac07300e22bd257fc6810cbd0566037806d058a069c0ac4afd94fa2bee57b863e95f3067c1814af78d02156a57ac43309390f4e1d683d295e7015430c8a531472295c00581d695e301d406680b28a67117c32c853295df036c0da4aaf865e2abc0304aed8322036c5594a1580a60f043488a1502190ba611682e905a92bae22084aa95d308b417485ad0bfa0b52573c039065e2b96557806295c7061414a810880fb08c40dc807c95c302f401e80809593131456449e9846206e414a89e8958b067420e447788922b12239c47308ee14ea51dca3b03ad2b4e0678ad2951703745454adf86f2192a56ec03500c629fe53f807e95b710ec22b4ad9848614441414abb80b62aea569c04515a52b5e021808895ab0b6c0594ab58482067455a4ad38442022a506c19d14192b4627e84fb159f11042584acd86160cb2565c4e901652a6e1cd8a9a941b093c5064ac9887612c255bc4c309612a3e547839e954b042c52081da953f0f0408641ab8c9606aa54cc64b15312a6e12784fc95270c4419d4a9188b20cea546c59300c12a26185832e94bb18941cf4a51819a022a527c59300cd28fe068808a8b43179c0fb407d80fa16840fb4a358ace18141764a058306192a4f5c24f05c527a651985d70bc607ea2c4c06d0b11279602a8a348b0f0df42c3457f80ae15fa081c10314091a7e061839e8d370de451f469980e62a4234bc23715491a4e02b8a5c8d230dfc527468d80be2ada345c17915251a0e0bc8a888cf70ddc54d467780da2a7a338c23114a10186028806080c70144031406780a2019a0eac05503a90206036808083ef01c40fb413780de04da197c057065d01f6036807c86c301cc1b0432d80ae0cb2199c05706650cc602b833083b701540ed41d780aa075a0ecc05503b1)) (q (ReplayFast.packedGroup 6 0x10cc5c1486d8c0217ac10a483b91420b0c41647e7858627f238ccc5d18bd1c2e1908b288d2b12ec34a4025804a1b960a08a188db315041f98b228abb152457e443d84ae0a1e2b389fd0bde0b241438214805312fc0144025804a1574377843c8abb009421f88d3150215142ae883b16fa0b0c66688ac8abb3334012843f11a62a0447184d3181215743fc87e70d9f0b3c4f8455d8a8a14f457b858105862212014c4d51975009654088d3004a00a421e870b0c7e1c62014c8f5005220c42ae8ccd1149157629e8a6f10d900a647a853d0c7e206c66688950586198c3508c8c804b234c54081cd00522d6c24784c9087a28640118025195e0aec1648ccb195615142ae857b161a2d140b186d9051e157c179867d0a3a27bc5c6455d8d9e14f42ae86e4999718fc3734b5b91a62a0447a8cdd1996134c4048cbb0f7114265ad8508999720cc6658ccd114d337647a88d3150218fc66684010a7a230c65186a1100a21fc161866295032a0446d4cdb84be096c3d74a8191ca2a04666c2b714c52a064628541194210041f68ccc887b00a40e6843d14322ca409e8a8099b3096c2834cd789a6327266ac3bb01ee18ca646cc09191921b6604886c8c7f10041f9854515ee18fc3518a2d16fd334e34083d099a32dfc667c1331431333640a888f05861a3c4f78c0d18122182665c53d0ab9332631d83ce93a310144e84cc784ca1e82646c8ff112a32344314b3585822cd415e4cc584be141a3d8c25f0f61330e12b8bc48f63096c3d84cc189a615442b94aa78cc62a9a65fc39306d92ca62648b2894a306f465348d391a632fa0b6c16d14a205c2282c4d30a0932fe45d83ed117132f621c8b4e9957235c25d880896ff0eb45bf443f91c212ec405443d887e10f46554cbb84b6327265cc25b042917de2a885f6996f0fcc1f78920996b095c1754cb392420eb44814cb1872610721dec3f3077932be6578caa805301dc0148c88995f02a41054cad80ee01e415f4cab806604f46444ca9813e105a653c23d0415070e15d81c30a753296189836c9947134c5e848f591ea12ec25b8812969310d426d8b4916d1328647b84bb10292f0e5e18574993f0b5c15a82a8993b2d745364c9b89aa141264cc19d0579325e2028af8992b0fcc1f688fe91eb23d425f881099270fd41f687869923133c28e415787ea055a61fc401187d323e1678a60991b10046064c8b8aae111429d493592520fb449a4915881a100448a4c8985820af4123820a990f21cc1f6886a990b1d5c1f68758922710344894c83899210e4244845698eb12e463a4c3b85be0aea210c2cf0abe30ec33e842113de289a640c8dd07ea1db263fc88507ea1d421e8c4010c7e1a8c1e88a2d945a31f60998b1298f70b3c4fe449789b6125c51b8b689843132c6104c798756244263bc3c10c2915762a282c30ab91a56161869491a70fbc1f988d298eb12ec3fd4c73880a15ca638c4310a8e27da637c1a705e12f362028bcc98db0f7c29d4c6b968e15d2634c2c90575319e2a3855a811b011404645e9863617a2632c4890902147c5fd866e98bb12e462e4497886a136c24b4c6381ba09fa630c2d70579317e47484c11021317625d880c98b7316c3b283f51175316e1f983f70ed531660228088946b069c51a4c57859e0bb262ac4b911b9314e25c88ec98a312e43b64c4f891a1202626c3b5028a0f8a322c4050c8a302a625c31907220db2624c3ad07562432623c2e10575311621984b9141f283c2274c438a9e103452d4c41815e0b8a323c647084d30fe202890c987b069c61dc2cf14e530e62a4855c95072a0c2ad4c378aa20b3c2ba4c35863a0c4c22b4c3396421a8a618c2ab01df064c0778146985f0e5427d49d382660af24e8c54d09aa15ca4d6c9d1135a108c4e94afb875a2e8c2a28afa985b27bc5304c2b8ad61492614c0c91531127e21a84db093d2f365308b3b1799309e33086a50ae929ce539855e984b13545b44c23831602ca610c27917e5307e2198c1a983b15145be4c1b8a8a27da60ccaff0935055e0d38156982f092428e4c1586aa0d0c2404a7b83a629ea609c4b7097224ca24ec4b9086612725f7c24909f52ed60618bb4975b0e545f74a49818629225a6c0c916992dae02a8b6a8c5b153c3164a15830e28522c3c0c30b0d060e0c18bac96e30e145b84b6784822d9a608c19108390f461f683d095bb02f456e4c0f846607d234dc0c70d351a661be86988d2708d4349469180ae1a425fbc04d17ed2fc61ba8bf08caf065c32b40b9807602e25e3c57b178d113625c844c974312dc5d04c0d859e289a4f5c19d13d5302e1f98b3c95df06445774677816e19da58ec4c5163930260808a76838712940e14c0788b615fa602c1bb03c5300e2608b3e8b5316a4000800d15c930060dd81e68857067c2154a3d947a018a557c3950492129c27c457f955e15fa291c1b90a451da61f7876897ff276c4f0849513992ff65fe8bff097a23a25ffc8f517fb12dc25c88ea8ed30fdc3b446a78c7e190432886a7089e14a42bb4bfb8aae10e423e4bf98582086c50c4bf78436114c5fac1bd039d2be62a28af897e715ec2904bf1861a0d7a5f7c4a706d927b60e089ec8caf0e4c20d44f783320b8a27ac4f5016213da2fbc4d50aea1a8c2fb8657053214c422f4bed847e07925dbc45b176d2fae1f783ad0771) (ReplayFast.packedGroup 6 0x26244c3894a92ab26ac4aa494d932a25340f4899293e7130c4f984eb0a39337e64c841c87ab0f5466f4d0187ee22fa567c4c7159d2d7e25f8b5e955b0ebc1e746918d222ab40c14c8589a62f8a44fcc8507ea0fc444f4c938066051415e4ac980f201ec564478f99261e3c1f8891e99ff12dc5be4cf1851e01246784cfd858e0fd4331431787ba0c5a67dc58f00c133e60618a4899ef0e9c2924cf5898e33ce22084ac99e3081410481ce986b30d41b64cef86360f6c1b84ced84020b025b7c39b16dd32660cb8c9899d71ff4612880094c310045e846538756153c53084050ca52ece186836117660c9251fc045147d33a6269849898db31b41604a6588822992673c4e715d5301e1c28c0699cb02dc0304ce38a820fdc3314b91972202ca4c3c1e9130d3386146830699bf0e4c5d74cdd8792051a668c30f06fa0cba667c03500c527a64b8896312d227a44b544cd899a115a0e0c1c1048a078a665c39106320cea55ccab919870ac44f2c049051d004e006801313c9280e1218aa11405322e2628c8a99771f7415d85a5060132de1ba83a0996b32d4019458d8756163265ac0fb051d199e29f8b7d0a52283a2bbc6670aed315e1628c569967110423f4caf86d20f82655c4cf18412d6e158828e8e23072c388445d89a6151421a8a6d13e22be45f1867f0d0a062432e86590b16117402b8b5a995309e42bd8304915b14fc4564c9b89962c32613cc2714d9325610381fd004929160288a449567035c02c819d156532361be830f06592a7e0c38a9e97df129c5f74c8b887612b2643c0c100c131e62208b0498eb101434e8b390e190ec607183b1078d317e1ae84aa8c8f0fcc3234c5d87821a2a622c2c9160530ce265857b04f21472613c67f0c5e286a5d0c0c104d90abe2ab82ae96b713542a384b7174210d424c8c9b193a0dfc22f81b916b52f8e12d84bf19392c162638b0496b703245ad4bd788f223f20abc2c502ad2d361178b4c94cb130c5324a8189722a02411c3f910451616029858495d305ec5744ae580a62f5a524c03900c51a2e5248a130d1600440018ae4837f01040df4b3b884a2cec2bb45098a12156a5c4c26513f92dbe1218b6296c3069c1fa84268097011c025816a924314dc07a49158aae120a45ac915116a2482591c18f02d52b56019813d057929ae15e818f1669299627384ac94b712ec445491183e62442516c07700f20b02513c8c507e62392189c07b062528761f9842c94330fcc43f4823827e208a13fc0b104fd27ce11e82430959275616489f09277013422b427f813e09fa189c313006507de24a81f692730c6c1b54937858632d249ac09b1951244626784ac920b093c27f490187822dba01ec03d18f22402481c1790c290ab615680f10a7523fe07e803291fb09340f2425984720962295c52b077122d62028910912b257c4ea887b83d2271209cc13902d516a602b85a882d305a42b7486d9152100445740ed81da14ea293c5450a4d21960e98a1c90c71f5c0e98936909302140b74823876a0f8a3f4c24305091f7616c8ad484ef021413b82248e47027404d82e28dcb0fbc46b4573859e0baa296ccc90d1d149e2a7855110d102ee2a7840d075e14b42b9403d875a0ebc47e4025807a009446e8025007a02ec49d89050dca18fc49240bb999a302405d803d004a1b942938565190e0fb421088a08a4f1b9405d803d004a286409987230a4e31d425d87e9104a20b41678a968a4f1f74486889d0a4e219a3eec53d18711c8e41d855d113a0b0c41240bb807a009450c8141126a24a40998843097602ec1618527181221da293c4010aa2303416786a114b618f429389f284bb15ec13a8306807b097401e88e08e37322c019403d886612e460d803c8db310344114695881a1902339c54b0939194e53283c68c8319fc33e863d13de28b41e745ef818e2a62207cc3314c1097601e825d199a103a2eac2c31985127625c8b60882322a41618834881f1b9431f840f1062229426082c30db1103e25c8c1e84bb33343728b23007a151429e825d11fe225440d8c9508020b0c52d82cf1812218a12ecb23183e00f601e802511d902ee66688b2807b333401e8939086620fc05d88650a7e22bc161849d196e248465986630d1e1a8432d8b4904ba302443a425d8586198c35085f50e4615441678c0d186e19cc20789fd1886104426f82890516095c12e8bb90c2a0a5a24ec03d107e22bc16180bb02820af416082c903e61f5c12b886d05d511362f58600807b333405d8c09007902ee26084b9109100f643286e5007a20d440187ef059e333c44c403d90ca1b941f9853f007a214c43d88710d2a1904668403d87e614fc01e88b5059e1f7201ec6e507e614fc0a48903057a0aec09981f30aa2223c16182cf0cc6159c33c849d14b6226435085ef0ca601cc20584090e3630dc10c8215089a137c05d803d0ba9240e37283f30a7e0b2450c8133113222a41618c4491330fcc2008b7f14d6289a432cccd1206207c44c82c3164614fc372890107da100433186a1181a30244324b8381ee302a2c6c58d14d91f7645a82c313fa095c3ee4b5b84522f8a591c4c10972206a57ec64f17112a5e2a783af081a14b42bb4a5980f62a5a51bc4d30ae629645c44579950228dc2bc4af7984e2a06219849894df0fe40a08b0f07ce326465848ad8cf2))) (q (q (ReplayFast.packedGroup 6 0x34ca130c25912ca03cc1b185e683eb09644b280f3005e0e440fa896906c60cea0fac39104b2259408f8963030a01c4029809301c200bc0dc8295069617942fc8a5703f607d416a849304ae3434519897b0bb6104c509826086971764548852284b3047c4b18185059207cc07085c7026e0f242fe847112d209644bb8a17092627a40f4834b12910966070811f12c606142e381370bfa11c44b48053005e0cec22c8259158f34244bf45fd872e0e444bd83cb12ed11c623885e7805e0cea0f3c29103cd171e08f8963030a01c402980930b7602542e1896906e600bc19d847912fe0dec69245c38b8e17f42f385c30bb206e414a8c0f03aa095c56345c99a2634544be447b894e0b0223ac021004e05d405a812b01660e3c4bc436388ea11ec29d409386c625fc0498d270126089c01681e486c7024c113802d03c608ec4b88d19012509ee0c189768127089c0108027005a05d44b48239045608c44bf896d12d62d4c049820b04f613ea049c969046e25c45a98093158a25ea049c969046225ac11c897f094e25dc249823712e20ae44b2822b12da05d4013822716a634844a4802116ce259c04980e10796060c2e185c90b26188c1b18bab800e07da5a9c969047225fc1ca8977073225d4187839b12f608c44b5822b12da08dc4b8809301c20ae44b283cb03061724311836309262fe25a1c05106f204ac5a94a8582fa2a12572c49512d51a3611c83c108b62eaa2dfc37b070a0e044bc897512ee01ec3464011830a014c09585bf15ca163c2c985cf0b6a0424004801115c625fc5eb897506ee19ec11984591a092b9609580628b7f0614029812b0002001c00181090b7e16e45bc861b08b219ec4ba847912fe2b8e1bd823b14ad2a5602a896b00e2163c325896f023325c40c2896302f6046251ec1e9190d199615c896a846b19944b341f982ea2c5a0fbc0bf00c5065e0cb811b830e05f44b1811b12cd065e1c2823500e207e40fb845b032d07de0388235070a015c09585af0c36192c2c781f683f3015c09585af0c36192c2c7845903ef2a5433d419d847e0a0c1068393032625dc54e86130bc6086c4b58235092a07e20cdc23503ed064e22c8193032f2de44b4419388b2116c5a1897e83232b94196418b9472148a0bacd4b12f204ac0c889751a8225a40ba837912f6066c0ce819712c625c44b28295031625245388a1312fa16540c6418b83220d244ba41759a22352c4bc812b1a8225a40ba806f000200244b28193032a258c4b88a3d15c505d64be818b12ce352c4bc812b032225d46a08969067e25cc0ba823712e206744bd8a4908462a3a0bac19112ea0cfc4b98d4b12f204ac6a0896900aa05d45a9ca570d2f164c524418d94920cfc4b9418b9a9625e40958d4112d205d40c6818b031e2d4c4b1412b8186031c09544f7867e25f20ccc34712f906466a589791a8225a402a8175015e02b41bb819112c606640c9819b031a25c44b2897b12ce08dc03780c714ae294c54285010d2e25fc68384f68d2f352c4bc8697129235044b480550322258c0c68967018e0ddc0c9896500de05d40cc8971046e295c2c98a5308b60cbe0318007065d341e22c84fc8d2f341c0c8cd4b12f20ddc6a0896902ea06444b380c70d2e0f044bd819d032e2d4e4b8896516a608dc14a8d428d2f352c4bc819112ce0ddc063868b1a2106466a5897906ee35044b48129031606440c7894912ca25ec4b880c307821a5a6a5c35512f935261a189749a8f0314060812b8256259a6a2c57112fd350e03785849a8302b453b8c049a7f086c1414d3d8522078a67dc64b000a33ea69dc399067534e6116823b12da25fc06e838f155134de0848179025a259a69ac39312f534ce681897e9577036455d4d3186ea0c341b041db849a25fc05880ad0ae210744bd400f830a014c14a8aa514ae27e42ec800f03b52a96004800b154934be1258d1312d12eae0ed8a41175534b62818c2884b30e0412c4d2b85e627aa694c3c11565349e236897c950b0de45424d259a3a25e2691c5c512dd348602c80d5016508ce038823314ad347e1c7841c9a3b0d144be4b51862a2d4268dc09d013e13f2683c11d12c52dde179896e9567044c4b1434b869625f2238c47112f928261c18ab312f51996504896e8c3b0bf44b7433181860182095c12b12910a9668989690376032430e86250cca294c321838500ae0e8c152845916f62dd44b5824b16ee25c40c2896303ce0a844b742a5870a19ec54e83311a0e25dc20382a512f52f0611e8bc099df0e4c6774d19853a25ba5edc07117b504a6094896e9a2f07a44be89491a2634561ab89789a27301c688c9491a1f04bc4b74c07819208e40f48c0695670df41bb897712f201ec5594d0d87ba285a685c07100de25ac15c8964947700040058a3a9a1311ac4be45dd8bba258a27bc32f061634244b942a5872601ec02e81750cae25940c0817702fe25c44b3896304960a9405981b309ed34261a8897c9a0f0034117850301920ddc02b8a989a0b2dec4b5411f823e25ba251c385094625fa08cc11912cd340e2b8897a88d3116c1858385066511962348464996710c423041a9817e06a2546c0c3151a32da5ebc39917ae11e4018833a821f043c07a4c5d89ce32ca4d5c61515ca004419649959382269c4e1899d137a255c1bc8c5c930f0b040ca82ba9297) (ReplayFast.packedGroup 6 0x24c4fc81371a89063606b8969052200b40ed81e281af047c4b180d7052a07d44b840d781ae25b40328975031a25fc22d81e7023e258c0c383c10126038407a8aa513f107d606b896d00ca25d40c6897f08b6079c0ba8291162e25ba0f3c06512ea047c4b180e1047a09044b58971052a0d8c54f418d81ae25b408f8963030e01944ba83c10126038412184750c2a04de0488965005e04da06bc11f12c6061c03289750782024c0708d4701ae252409489670c2a01c44b5809112ca01944ba811f12c6038415c8971052a2f9454f40d79a8e047c4b1818700ca25d41e0809112ca024c01781e90026116c4bf80d7026f01c4039896b12ee0e54253814506e1035e08f89630126061c03289750782038430a401395e6004c199409180ca25d408f8963012601bc0fc896d1a8e02444bd8383120102460fc896d1a8e063406b81e712fe024408f8133124201944ba813706fa0ddc4bb89790946120c2878bef058104de01381f912da07d401081751a8e0634059811f12c605fc0378053012603842d385c1026e0f2449a427b825e25220fcc1e712fe02444b4811f12c605fc037806512ea024c0708021004e05d41218475031a02cc06e897906ee25bc480858512f60a4414a8d2b12e106360f3897f023e258c0bf806f00ca25d4029809306e60e541cd85af12ee25ec30d81f881af079c4bf811f12c605fc037806512ea014c049896d1a8e06342d7861b01ae0e541cd897712f607e618783c10659035e09982c1023e258c0ba81e712fe25b40fa80d7012225a414a8971158a25ec01380210166351c0bf809300de014c0c685a70b8203845d884a704f506364b681f503ce25fc099806512ea0084013817506e60df4059897708f62ec206bc96d03ea02444b4806512ea047c4b18021004e05d406b8971031a0dcc1bb8a0901660a6c4a4868312cd06364b680d712e2351c0f3897f023e258c0bf806f00ca25d404980e10042009c0ba89f9078225ec1cd8a0d1a3e304468780de81af07d46a3809112d206340328975023e258c010802702ea0dcc1bb80b312f2035c14d894917c2259a0facd4703ce25fc0488969023e258c0bf806512ea024c0708175049e09244b8896b052a170c0c6813707060f2452f897a83cf02444b4811f12c605fc03289750126116c1c281e703f225b46a385c903ea252414a841312e107e60f380b100ca25d40488969023e258c0bf80e102ea08f4120896b12e206e414a868d0d2625ec2eb85c117d204da0f3c06512ea02444b4845b023e258c0708021004e05d40f380b5025602cc4bc838d071225ec348897683cf01944ba8385012225a408f896302fe01bc02980930b5a28e40f3896d1a2e17245db8cfb1291079e08f8963012225a40fa896f052a25c40f381f884c32a744bb41f580ca07d44ba41e780ca25d41c2809112d2116c08f896302fe01bc04980e10522161407ac06512ea047c4b180e10042009c0ba80b5025602cc4bc838d071225ec50a8976812300b404880f51a8e2fb44b640f58266024407a802d03ce063207ac06512ea047c010802702ea0dcc1c2838312fe25ec12680b301ea0ed449a4091805a02441258d1903c5024608f8133124200b44be80910256351c4bc896d144608fc1ab8a8b0556252417e80bf12cd02464be846708da0244032897512fe07d61c2818d823e258c037817f030703840498584812301944ba897f070a047c4b1817f00de014c04980e1005e00b40ba829104c225b46a381e30382169c05885c1026e0f24259837112ee060c20f897a80cb343c4a4818d08b2024408f89630126008401381f512d20a544b88065011e061c0bc817f12f6259c4b2839705722d9c4b5896d037207a40eb86110b1e019a032c11f12c602440fa896912de0a544b88d0f12920e2c0c684590522024c0ba841300ca13fe58b896c80cb343c4a4838b031a11640498d4703d228ec03244138482091c4b6896b1a8e07a45ed41f581220a440168a230382078c4b6896b0496351c0fa89708717063468e897906f62b1a1a5c11f12c600840138175156a03744b88aa9052a25a2174c5010a062a6c4bf425980722a342e68976831b00bc19d838b12f204ac08f896300a60dcc1cb897b030e024c1c8897700e6192c2c7833d069225cc5248948812302441cb897b023e258c1b98187071625e409580e101260e444bb80730b0902461a58a130b2a0d244a4809112d209644b68d4703190966016817504b208fc1744091869225241a58a130b2a16f451c809308e206344b6809104b106360c6897c80c3104c030447183d228f4209c00503a90d2e08f89630696061c4bd839982ea10721a5c11f12c603840844259823e258c0298093005e096411f8241047a25a44b8896b030a01c41a58a57025634921b1ca410a45096608f896301260384010802702ea02cc69080b501b225244b381790212161450980010b2a018a0fac071023e258c04980e1005a05d40c281f512da09644b4823f04c21614174c5bf12fe11e40f24261847e00b469e425986c6047c4b18295037207d44b6818500e2014c049802f0696179452b81fb092613744bf82431a1213fa0fac11f12c606140388053012600bc12c896503ea25dc1308969052a0d8c1a585f914ae0b54174837506fe0b944b3897912f62bbc09f8a0084c309841b1c3970732)) (q (ReplayFast.packedGroup 6 0xddc6878949025600ac028823912de0bf4179896712e205ec0c5896b152a08cc529832e831708f469f418381ea05d403d8aa912d225d4015897d0a2225bc0c1827904ea0bcc011801700b625c40e78963052a319415886dc830725f4288897f12f2145428b856f1a1e25245e0896b032e25ec1bb812b00560f54573897281eb25d4015897d1a1e252405880f5031a2a2c142897f12f214040c18977072625ec0cb8bc112d5060e687894902562a745298629196d03d60c183730056343c4a4818b12d218744b380bf1a9625e407a897f07360e540c9897b12ee294c0398b6b033b2ddc4b840f59a1e252411c896f04360bcc4b58119032e161c07a41939a1e25246a5839504c225e20c5c18304f200ac1b980b112fa2de4236897f031625e411a8d0f129202fc573834f12e5062e6878949033a25ec0cb896b002207020c1c02b016225f456c828312fe14644bc827f0316060c4b4418b9a1e252411c896f05fa0bcc4b3897102f6161c4bb83931a05060e5bc866f09122ae2094ca8d061a0cc4268858f0c0e0d82032c12912e100ae4be802b031a25fc0c1896908b625d40c1896912fa00ac0c6897f04720d1419f897912e601940c5418d8a221fa20c5c17500be16944b58d0f129200e44bc812b030625a41bd818b00f602cc1208a9500c5062e4bc837b0256343c4a48977061a12541b086970c4100ae0c1896912fa00ac288897f08b60d1c4ba4065872e0e444bd897700e60632015c18312d225f4687894900562b64141897f044e090411e845b12ea0cfc4b9803912fa343c4a4834512f204ac1bd8a9503ee0192015c18312d211644be817504e2352c4bc818b12ea017c10d896b00e208c40c6897b072e02cc015833a831b0cfc4b98d0f1292046c5a1418b830625a46a58979041a116422d8377032625fc0c5821b12d5062e4bd812b1a1e25240288071046206e45bb8971031213d42d684930b41060e22c8b78826f06ec5a8412985ee259a086c22f14ad03d669a897681af0924240409386ee2a22030c97512d208ac02b812b06e6003c0ba8d1312fe0e541cd897712f601cc187811b0b5a192c52b8a390b1e294c4be832d1a520a440308359129100464b7829105420a744b1801112e102460f48d47149d023e4b181850bb9019630e8966804305f45b6401386e60e62007c02f00ca25d40488965001e0dcc1c1837d012625ea007c00f0026259a007c021011e035c4bd80f502522524007861b0b32019a007c06512ea003c4bf80d712f6060c1cd809112ca00bc6468093831a25da010c00f12fe07944b480d712f60084013801312ce04a45b7894903d225b2009c08f001e25fc09b80d712f603d40c1811f12c6024c0708902801f035c4bd808f01ea060c048896500ca25d408f896301260384010802702ea004c4b68abd12f2003c4b381790d162524690839312ee01cc30a400f811e035c4bd8021002625b40c1811f12c607944b480f5012601944ba845b001e25c40138b6305ee03641c9827f050a2dc44bb85010c32190c10d8ae509c9004e032897503ca25a422d80d712f6023c07a8183023e258c0498021004e345c009817912ce04a45768949180e25e2047c18303ca25a40328975023e258c04981db011e079c4bf845b001e25c4120824712da25ac68b8d2f148e25e42ef861b16e611a44bb841912e5023e058818303ca25a406b897b00ca25d408f896301c2023c0958d4712f225b41a58243047a04344bf896b0b7a116c0c541e7830607944b4811f12c6024c070824f049225c44b58185052a2ac20edc18303ca25a406b897b0122259408f8963012603841ee897700e6076c0f3897f049e25c40c28aa283cf076c048896501ae25ec1ee89770792060c0f2896900ca25d408f89630126116c0078aab12e21254123896a83b702c40c180d712f6047c4b180e1011e04ac6a3897912da0d2c121823d021a25fc4b585b70c3e07d20c1c1e512d2035c4bd806512ea05d40c1812b1a8e03d44bc896d01620d2c121823d082e25fc4b5845b0a462f4c0fa418380ca25d408f896303ca25a406b897b012225940708021004e060c0bc810712ce04a40f3894903b625fc4bb845b061e07e457689790cf6185c5098d3712dd07e60588c10830707944b4806512ea0c5c4b881830482091c127896d12d625fc03881b908b6345c5dc418383f2047c4b181e512d2060c4b78291062e25c4029809302ea295c2c9835706c613fc0f4827a86c707944b4809112ca024c5ed866486af074c199c0671a210c5e08f896303ca25a414a81838306047c4b1809301c216140fcc0d712f602444b28021004e05d4039897707260f7449a80b28307035c4bd809112ca05d4058818300e6106c4bb4183823e060c4b141e583ca035c4bd824512d609344bf8071012608fc4b68d47023e258c029824b12e206142d7862303ea02c40ba841e83eb02444b2806512ea0f241ee869912ed0796048896501e600b40f181e5169e119c4be41e7873630420edc393062d06361ee836a81eb00840138175016a04ac059838d12f1035e01680d712d206341258d3d01ae25a40c6824b023e258c0c3806512ea0f0404889650126038407a89f900e2199207ac02d01e9063606b8969005a25c40c681db1a8e25b411f80f581ea11640f241db92e201944ba80e1023e258c0c681870782) (q (ReplayFast.packedGroup 6 0x6560e082bb0582092c0ca82e283ab045417f41bb838228bc15d41b7885e14a45c684ac80c3018423f41ad88ee2ada0d4c57b166506761bb868a833714ac2ad419989a62a020cbc37f16b1064e024804502e106362d5890505750616221871a830703ac0a3417f876a0ecc4fd4175805a006c0e7415b897222b209bc4c319ce29944ff84a8825715ec26582790a4904a62758aca823f23f4256411b84f20c0208cc4cf1915044e1d78694821b13141048b9f15b50426167893681eb31e410284cf13aa0aea06ec20514c9024e045816a81233264658408f803603f40b64065898e081425840618a6a0aa2015c3790312192a009c24f16c90046062810c801f15ac0b9400b832a2c8a003c0c715bd001627a84fd072a12c2001c003000a25a41158239046e08c44b6897f12e225ac4be896f05e6144410d8280800b000c00280971a1e25240ba8d2312e208b469c896d12f2004433740038006001c0cc8974800f0e0c009897a8007002c0018d2312d1000e001800b023e258c00280b51a1e25240288945005625b400382e500c2163c2ca8597001e174c2f8896704d209bc0bc81a9035a12fc32583f5058e01bc0ad406180060182007c2f512dd001e015896d0006002c08f8963000a343c4a48d0b000e05fc0c3817912ca25ec4b3829b00c2163c308800f12ea301c4bf89eb052228cc332400f800a047c4b1817912ce0a6c0c3897b02fe2594001800b013e026404b8d0f1292003c032897304b2140c56382e880cb01341888033036e075c22c8a9280c3001405a8332800f000c00380048057000c0058d0b023e258c00280d912ce05e4003c0b51a1e04ac4a440038016047c4b18005016a343c4a4805103d225b44be80dd01b225e44b381791a16192c52b858f14a629240158973000e000c2c281d30cf60cfc4ba402b800a02d468780631291002e08f8963000a02d4687894900a225c40c2806112da002c4b48295005625f2030c0611a1e252404781e900ca06ec4b4408f800a02d46878949023e258c4b88185001612144b4400b80c2002a032c005013a343c4a481e903c625a2030c97100c225a4032806f12ca01cc4bb807112d6001404f897d16f6119c2ab853b07be24e2032c291023e258c0c28005016a0274687894900a2295c529808f00ca25cc4be89af16ea25d422c8092811f001405a8d0f129201444bc829b01ba259c574896c80cb001404c8097001e25bc151813680c30a4408f896312e2061400280b51a1e2524028848503d225f44b6802b8056192c2c2858f0006018a015c005023e258c05a8d0f129201c4004896b02122fdc50989730b2a2922005c005013a3012002c06112ea002c0028397023625ea002c06112ea343c4a4802b00ca25a40f4800b000a258c0c2897102ea05fc4b2807700be061c4bd8a0d12fe04644bc850316aa25ac0bc822b1a8e02442c785970c2217c45198b4d04d6041c1618a7311a1001608c8979011e01844ba805f005601944b4822b1a1e25240f4800f02ea044c14880910b1e184451981d503b225ac002845900f2332c54980b312ee25cc124812912fd02466878949005601944b481e91a8e019a005c11912f2023c030897500be00ac03289690456343c4a481e91a8e05d4048896b00f2060c4b9803901ea29142c7859700e6002c30885f112ee07541c88b55016625c4124897f059e2d320c1c06109ee25d2048c08f005601944b4822b1a1e25246a3805100e2295c687894900560194048896881eb00e4198408f80c225d469280f512f600ac03289690456351c687894903d2047c047897100c225d402f837b06ea25fc4bb807b141904660308d4881eb00ac03289690456351c687894903d2047c047897100c225d402f817506f20e1c1bf897912fe25dc1278a4a80c303d4195802b00ca25a41158d0f129207a46a38175180e01841bb897f0afe11644be811912d601e412480b300b6258c0c186ab0255060e0c2818312e1046603289691a1e252401581e904560ddc6a3857f08b2301c4bf832b00c206e408c8971120a024424985e503f5060e007817502fe061c0bc896512f6259c54d850d0a1615bc0af83d7028d04ae0288a30823301944b4807106ee343c4a4802b045607a46a38051146206140c9406580ca092c12282ba80cb019407acd4b12f101964be802b1a1e25240ba819912ea0ddc5ba845908da11bc233897f045e140c4b782a50b8a301415084e512e2258c24985710a7606144bd858712ee0e4c1ed8a58805725b40cc8d4b01ea25d40158d0f129205d44bc812b06ee060c4bb8a9d14a618a408c896b00f21694554896900ca076c28083a080cb016c4b18d0f129201942c38237033901960bc818500c904664ba802b12f204640c68969032e064e08f8962831b04640f980f502ea017411f8b45172104660c1897712ea25e407a897d02ea04644b4823f174e123414241198056343c4a48a9d0c26178c4be81b90462161c0c6896f12fe04640cd8241150d060e4ba897906ee343c4a4812b01ea25f4028800f02ea01ec55489690306064c0ed896b050a06344b7824112fe25c408c82330bb21a4c14882951565076e0ba8bd90b49064e07a817500f62aa44b489750056064c4bf82430166016c4b1819717de25aa0cbc3771a1e2524095805112de0bcc4b88119052a08cc2ec85228327) (ReplayFast.packedGroup 6 0x454153427d84fa149222dc3f30f7510d626184e70a3510b61d7835a85c30e941d380b285bf0b7c17080b28857016c0b9441f8a8a0fb42008a20882f15b42b5851c88070b5c6188c60829710140a5424381ee29da030c5570482090c03041df83be24521edc3f31179061618b81848207040c53b43c1858a338a1d8cb47166d06de16481b6872f0da4032439183d20aea055c1c9163e04f4055438386d212aa1aac4f109e602ca0c8c64d0cb62a0203ec98d006a02dc03e400980120642191c009072d0c5e0048390802700240094231801208c20f1c00903c506b600481ac821b0024086417f801205fa0c2c009030904a600481288627002452543078012324a17cc00916150b360048cba8597002465a428380122b5212ec009062507a600487dc83a3002412e418b80122e7a0b6c009174904c60048b668233002457841038012040a082c00913f502ce00480b28067002401940ab81322c12053c3f9001205040538b0f020a105a054c009072232bc01940a78282064c58f816c8133002423b405d8392017202fc1f3023101760048b2b161e08041c8405b8012041447f405986160c8a004c00900b1005e1d5823c8013002415b86ef002e1b0c36285490ab619fc3178a671815016600b86c880470b2418b401780120adc00b856b0dde0a3c07b812306060b2463a86ea802f002415b843500120adc0988017014e02ac20e86ef00ba016402d81e9004622541aa89ac804700242bd809905f2062c15d4017801202a404c8017004607442b7405b80ba269c05f805f00b601644ca822386aa27120e8c30704460744141413185961bbc00480ab014e016420e82b712a6257421181308597048c096828e8263067c004805b00b20b2c15b81308597049c4ad805906aa257a14ac0f716b508de0e985f683a32e3c0e7415989b609ea083c605126d03964aa814f1295019e1e4836a801303941598008809f152c006c55b046e1a22004c6e7001a052436a86e1015602a4053805d00b2013c03386c902b2155437783f305c610741678c8f0ca609842028b39052a25843518107018e272401b863703a2002214ac2cf1799056636a871300cf1bac2a586e10ab619f44f78c8f0ddd0026031858f0b2216c407c80090762100c325400d801a1b8438186d50abe1a2430286ef0d620b14637400d8e060e0c36a86e107821b84162854b01ca016c02c804f025a157c377867f0d0e0fcc2e58649034e05645b08a73085a0de416682cb0192192c006858f052a253c0f4806687831ab413286bc87071c0c36a83c10a9614043708383058a0f6a1c1c3830d750f0636a86b10e0614042a983c107b71b841fb804f0abe1bbc33f86870d12069c32385cb0c92181417682f102b210b416682cb06f230a21e0c6e1058a1ac21c1c05f00ba123424084cf0d9d0036370855f0d0e192402f805d00b629cc3238a83085a26644d482cd05960e0c06483c10019039607286e108561bbc383854917be1a1c324841f0d6e069c1ed8b60883f016c02c841f086b048c147442b8e1a039638186ef0dc2016c02c83f301ca067c0d38131086a03dc2c640e581ca30245de85430c8e0f6e02f8a0b1362016c4cd83c108cd0396072845b07b610ac53184678dc2017c02e805b00b2282c35c899b1362269c4a982c517ba2a0a22dc0e50dc2067c0d3843580b6016435c841f820204c2072c3f300b601645ef83ab0cfe18bc1dd80f717960eac1f98bdf0cfe18bc1dd8a1b007e03dc3438649014e026402d8059085610b420f8cf90b2216c409881b502922b7407c80e301ca26040ae899688570f6c323441f80be016c02c89510782256220dc3f7184d106625c8afc836306c442444178722104e10482c087bb327c5a543db8a92152c36b419180ee308a006c9ab001a06421ebc06d00e6260a1cbc07713ea0e5c0c14021884600821eac25704ca212a1e3c53f0a8224221dcc375073e29d404043858616015c1c28a54875f0494097828e8733155c52643978a760e461da83b300650e3618d844287171d943ba87670ed209fa1c4c7df0f4e097c3da437f86f6140c1d1437d80ca0e545824203898e112410184ac86e30814560436380de2812010c375018e008452e4013957e0c1c0d9801286b30dec696435780e208a452b434f840a322a1a5c8ed098220521a2c39506d50cee39782650f390cce25c8c1c86630fd451a432f834e315a196c9ef16d10cae3de84bd0f850c5e1fe869c862312fc662423181b608c20edc54d03b50bf62a78c7285ef12dc67442e98a8e32ca154c37d179d0a961bb8acc8547087451442a1816e333a14ec03519c90a6e2628ada850b130c67341bf80b206fa13fc541187109ee25c8af684eb12e42bc4271897228da137c3ef16fd09ae12484a7160109a61d485390e160ee2130c405167509662bd827d0992123c67b424d943e2f7a125c24d1809052e1d5854907e6156c323867f0cfa1a1c31786350c922cf450d83c70762109401f817901f2031c2d9814a83ef069c0fb4245984232a41ce842a847b150458a423996ba156a11bc6050ae508d616384bf0b0108c61c7801283f30b145c441f7981a1aa462b411b8af6046a0fac4bf1971079e25b8cd683cb07944a084db1285079626984d5127d078e15989e51969076e21a8b9a83b305f40bd869c83af12c4255824909f9))))) (q (q (q (ReplayFast.packedGroup 6 0xadc0d645138e52144c3cf864b0a2d1ade33e89ef036d06ce263811b178e06a45c2818f07f60b2c0d9802f02520e0a0d6c28f19e201240d683d9058106de2638b03040a06da182c30505b51ac615b82308d5b13b419c8c4e8d57203c163876e893b151424e89f7058e10cc408468b840a2c7c3458987005e051a2dec5bd0ef11aa61478cf103050cb659f832d0c9908c624682308d33320460e45d9896a158c33e868913de18142ba85d905d512762a2849d0ee11a5e2208b4e8d2b20141fb87348d27112c2e94139814204e2348c0c71509074651681d081530ee4054468d8bae10044044385818e0e12345c06506fa0daa15ac2b505ae046a1aac4c7040a2c144c3835500090f8638c81a90b4d0ee603b807b07c9097612e83e0817b02f41dc4683897e1fc2339c4cf18bd125652d87f087bb10ec26284b1092a322a153cb4518c22dec07782a6855f0f7415741dd83ba0012194c67310bd0a0e1948327050519ce25f87e28cdf12fc40546658a46169422e866a8cb713043f1464b89821e7a31cc4e714ca0a140e0844d93fe12021c4c44d07111846564810486630b14198444d87aa22dc1ea8610842b0b0c10a844d126d18de25f821784b6085a11cc4bf047106460c88bd48c6b322405685d08c47123428f461d87f204fc047461987e62012308c25b100517f6265809d04e6091c2414013856e004a2fcc539095517de25e885e8bcf0b84610412f838e04ba294c5e70f8504be17c852881cb04b409780e48473096c11c45f1863e20522f3c4bf0f3d178e1028182862f0c5c01945df895a12bc223836a863f12fc47c4315862a18e218bc317063d1776019836903590e0e22d807901320e0c01945db879a279c1d688fa8bb3094464845d78982202a2e9cc5311ed171e26087f0815b02b410589868aff058456b45438afe135427740a78282150c05345558aaa31fa250c4490132128403c845a8b6705041fc83b306d20f9a27ec0b1188112962d985c71279128627a8099094a128405184fc8b9322f42608804863f0da418f433586320cd40eb45c7897a23e22dfc6f50d9916ce25e88ec8aab0b3c28a42ff8a7e283a130c82b107e1fbc2aa8260822b045417f44fd888e116c50884fc8b4f169c25f84bd1019169e47584c110250b6e16d82bc81cb03944a64517858e3072118c231178d0b36105809d015a02c41664005800a12b222dc4ad095e01ec04c441986361192118cb8504610dfe265827902da120a10dc66f145e0c0201bc21b14a1000e01b8035000508f61d58a2b04790406080885d0202145c1bf84190202072c2df8c1c86ff106408085d703960dfc2d94419820229b433f841910b110fe03c807517010e2e0a282c08203152c1c5855b0cfa27bc08088e1191e23321c5c101111508fe2b0838a820308fc080845b0396316c2a5855b0cfa27bc2d38b7d097610fc2e0cc8f100d116e01281cb0203152c0808719004a316c2d58b7c8203116c080854b047e156c33e89ef145a07240e2849d0b86170409982bd166a0b0410e800a8b83237416785c08b870c5c53745c1991e23ec44c890c88b708fc22d854b0ab619f44f7867319022df462a8c8f1195116e162854b0ab619f44f785c10efa323c22d45c18ac6307a11fc5c90ba608fc63f854b0396170c2d6c1cb0b5508fe63f854b0ab619f44f7867f0cba18bc29e81cb0b8e08fc5be8c7f0ac616b450d8321190617020c1c2c1130e060a2e9c5d30baf072c01245d3910a05243398893029622722e6cb3d11011726339888683b7074c0ed45c789761fc22e1cb7d19fe12ec40045c19692148a2dfc4bb0fc50dfe16282c30e6108fe3fa8755113612ec67e4061847e0182055ca2d0155029e5c980a680bb2e4c02e419d81920dfa05fc0bf033911c61fc8b2687af01bc1eb43c78a7a0f1a1acc22f06b10b3651682cc821b01e4086422b845611c2003c17d000d0c1e65683068b7b0b1c40d45b790320b0c44945b38e8e0b1c3f045ad8fe60b1c3a945ab8b4e1d4416387f08b4f0b0c16287348b4b16943ff82c70ebd169616182c50e81168608982c9163222422cbc79b058e211a2cac78d058e20da2c2c819058e1dda09acb87166204d4137445b8f1a0b1445542fd89a60bf21f8c45b0f6d0e2e3b4838b07e222e22c0c72907e21ee22bfcd010edd15e63b883f711810e2e2b2838a89df13bc46140d181a2120a2b8c5490a96219a2a9c38f09f5151e15d898705c5119e61f84668a87326459a452b87f615ba13ec3a704f914a60c58b2887b70f6c46e44f388ea13cc3ad45238a461cfc161875c8a470b1416387fc8a330514644451790ae0fcc42a4139838e041402d81388a2b1d241fa88568843159421045138f760fd4394451182961d52287c2db057514360d38a788a17033411244ff899e298227bc0d118b1043e0a1810e89e70b1c3fd44f18fda0b1c3a644ef87ee1dca275c2b70595002600482bc83a30adc16d81e9036607420b9c045009205ca268c4bf101d0f8618b83e088df11bc46f44a9805e078a251c1e109f5047e5bd811e892b13a45d744858aae13bc0f0847e89073164112447b81f6041223bc1c703c508c6619812b0462046a23ac2c3058a1cf2237c3f3117d11b625c88ee87d30c5c1f444698062007c0e743058af60e3c28983a700120c12233c91312390c0e1818ab9022b) (ReplayFast.packedGroup 6 0xcfa1b1c9c300a6025c4df8319030e255c06a833f936a08bc11489c7175a26ca0c3c22313820de405a8a8f054105360a689a0812f088c4e0837900ba18a431385930c16187c04b89b5019e03540408984812f088c4e0822d045e08a44dc89b3012e26140c389bb067e053c1a08956830f2fc41e58184829f21ec14e40978196255c4e2822313820cfc4dd8039061a01a669881910649017611189c1016a0e7a029c2231382270c1bc8053130a032c06780cd136a01744ab89a70446270405a800180a218a43128593000e0004031405d8446270405a83a3033a14044e389c508d6346a029c2231382270c1bc80b500da01744ce8053030e281a02ec06d044627044e18379016a027c04e809700d2269c0698abb12ae01440a78363005626844dc8957006a26d405a82a10b22167402e43db92ae00d402889b500da088c4e08379016a02f41cf820f0c4a26cc1b1802b13420ae44dc414f8446270405a8a5c80d3270c0be806d044627041bc80b5140e01440348956823b26441ed89be81c7129c6778465176100ee065898501a6269c092811d132226740a7803b0172038c2c143db829205344d080eb17cd0ba6106820f04d626ca0c2c2b913410206150895680bb020410782b91365008e58c802300b903f607e818508be0fc44698c5b0ac211b410a81f3165506166668c5a81fb11c41748a2708a2234c62d83eb0ac22e2c0e58cc316b60f6c0e280fd18e20614237445184da1142238c47111a6289c1748c5b165a0402238cc0918b511b658d8c5a88bf2864442445183960f6a208c4bf16be2d1c2f643dd891e0f7414d43cf83fa08920d6c1450bb9045617a82d7168a2d6c1588b7b006e0452055c1ad1606093c05543b780162992196c7191839024e2c982a08097012c04942f9804a0bd65a28a2d05620bd467842a785ae0ac415342f5968a08242628c6116b60ac4075818b18120be212fc4bf19b1070e15989e082e7136c25c832c8287097c45887b304b61fea09dc83304ae1f4209cc00300c504de0de81e2826332dc1868b10825b09b4080403d82860b6a007c48d026e155c31c400b82622fd4024804508e200940988bf5008a0124678800f02d60af400582f505662cd2007c131001e00946788bf5003e006c15c812d0ad60fac666803c809b24ac43881d30fa500f664a807902760b8409984c3091a0edc6048559038614ec290842f04a200f409c84670a8a29b433f863d009a2df42db883b18920f3a01ec03d116a306c260868c807b05cc60d803c82e7158c32d8bc50b8d04b60968172827322d445988430fb6175443b403d807a113c17f864d19921042026c5c911aa18fc2234041874a0f12007cc09004a130c64a813117ea012402284710082013400f8079027204b4007816b027618e4170835b1a76146a09cc13113ca2fd2098c48f037a01e4012829b064e04c451f83a7074a325414182e102da04e2098c48f004a0a6c0de80790506009424784c900f206f414d818b064e0ae422884e908be15ac2928ad30262016c0b5445f891e0a6c047818a88a3146c2b5808e888f175c46e41dd813212aa083c67f0cfa18f44f78106823f2dec0ee811e86eb0dd434f442d885a099412d87f2885b207412b889688531d0c1328732842b095c10a436b81622a82120c5e906d5051e15d82410a8d02b605681471911097e12f82571081097e3d2825f0fb10c5e2a9842c84c7098c18b42f9839a03ec17c8457038e10a418b83848863069c50e44298916332c24782631a762c72210c50b0905100e341888c872f111c1cb85e2878b130c094851a870b0b5c153c2a70aae100a1b7c4d303210cd6616864c865717a41b742e98c32202a169c1290bcd09b666680e884c70cdc19a41b784ee07a20d6c2050a8d041e5308673174503a608381ad02021514536867d13de03a40d9c1b713ed03a60d68101020e31144f884cf18f212f42b18a6d0d0a17840d68101020e31144f8869d070e08340d9840b01d2098c3d686df0dc6213444481d309c607ac5d081ec84c7069c5d440e98d3a102c2078a6d0cfa17cc34285e113e20e1c3a486b30e521dbc3a889e303a6138c4328263052e03a430a41b394da19f42f986850cb217840d68101020e31144f8869d070e1bc43dd876b10ae237c44289e303a6138c539886504c60ba414b81a101d231da0d6c1b3035a158c63885650a8a29b44fb867f0d0e14bc219864f0c921bec470885d08a223342078c97080a0b441698425084e0e141e241b3835a29b408385630a8a06ca0d6c107035a199c28b854514da06ce35b89f6835b0b94083820d0896158425c84bd035a1f045fe85450df61be4470885d0ee21ac42ad846d0d0a1a1c0e984310bc21964324845f03d607b426784e109c60304610826d073a102c0d18428835b041c0d6844100ca2b3c22081c9038a1a2c1b484ea835b112c60084bd020e07240e281ad056e06cc4788491173217da0d6c44b020e07240e2832b056e06ca083c513093a06b42d5864b0cce14542aa8c7f14da108434481071015192e2d584c10bae196c2e38c3d0e69127622587190a2e12743334517983e15e20d6c44b035a145c62d86670a8a29b44fb867f0a5e18bc66a8805058e1d9228bc5a707c315ec53284e7091a10d40e08c14835b06b42b18c710d5506b662d8175145a30742d383e107f6)) (q (ReplayFast.packedGroup 6 0x85c36041618cfe17ac3718161041a08620b0c6e30cfe193c11184bd0cba2bd4114806b00de01cc0368cc305622d6c0e28b3f089e1bdc21785570a7608cc4d1898b02c20c8a119c55701da0e3401942298e0a020c36942238cfe17ac11181cb0d9608660368071097e085c10c82c705f21aba111c5eb00da01c4363863716b603dc36887110c5e1c7c6058708842f01b40388216841f1c140398071183229b2105ca6d0e0907f65368aff15e9077e10284c7163e2c0c1ec82c9171a12ba0eccb2b039208042e141b7819e01920cbc37d098e08140db418d91e6302453686890c0a065c0c6880f0f7e1dbc53c81a711bd065e60481cb14da065c33f864f145a040c53b8397122e2f5448d419791ce29b433f864f032e2f54477419796060b2420788de831b0454444412d84da065c0ef818d03fa1fc409680e904da2cb40ec888283fb065c136888483b307642ae41df84da22040cbc5450ab619f44f7818d032e202c2e087e283b304cc58f419781d204b413680aa831b07640cb818d0586077c3ac85110ea5077e0ec818d058622140ec818d058629b407e81971102052c2d0840e83b309b4106819d8896330c5fa8b44832f0b1c0c6c4c1030f03f43334137859204dc15d4185990205ee2798c1c814701e403d80a3014a2b420bcc775111e069c4724177899609e42108bc682ab33b40194153895a0d14258414f859208da0a6cc5511c104be6048100824f30246668100824b1e5c132875a824733c401b411d84ca095c41e411983a6239a08bc7b10f4502d62bd80b5004900260048ca8806b15242ad86870c9219f44f78b25192e274420281d909c613842f78424804315440104007806a001a083ca2d0721039e2a5823881cb11140ef40e3824e0392009c56b002503561dc825c81a7073409740cf88821282065c86310e902fe2ad867f0d0a17ac2c580bd8cd2017c18840b9864e2e5205bc273079d02d6261800b177e0f7204ec2b70001014e6008052812f150463d409389aa3272043c2e10c45020e17a826c810307a416f810080ff318c28d4069805a1462031c1bd0416329c60b405d87be174202cc1fd05b20afa02bc3ad020d014e0e98000808f2f040a3403b810e0892013cc01000100861618257059e2f0a00ac2b7005e009c01682ca800300041474007854202dc53f40018446011c0298117133a048c4d389c1024a255c1bb80c70002251c4dd803919f20c2c573858f0b2216642c985b50b3a18ac02b8985000e15fc4d04007817e0efc1e1817900a2031c03780e714e2005414484370cea14cc2fa8ae30531000601d8007004226f4000809f00b230444d34059930a255c01a80930b3e188449a83c9016a026c05c807f0552047202bc2a10b2218242c785cf006a0ddc56e8ae1054a02e41d0805902a6055425f8016800f000401080071376014e1a889c4800f03344d380cf136a032c4ab8223138226f41bb8057016a027c04e8039138a2b9c03184590b1e16642c986070c56001c2808503138e2a6c27c89b9092605ec1198d311366129c4df40078446270406689a7019e26d41bb8057016a32dc4df8657134201bc0bb801106ae271c07189b2800300040038047937a00861a389c4800f270c00389bf0136027404f82231382108c4d38119130a01b4069895700a203644da8021041a083c4d9826b138e102c1ac40218136027404f82231382108c4d38119130a034c4ab803500a203644da8379016a19dc2cf85a314a6164c315814f053a0e8412a8589080e0a941a889ba800f088c4e08423134e03644da809b013a027c08c898501a6255c1bc830f000e19dc2cf859b14a6181c64683ff06bd001e11189c1016a0274106820f13662c0424983610c42181c2c98625053a096c1d04001844627044e1837900a626f40008985000e269c06980d912ae26d401a8021137e0f6c05e825317690086069895701b226d4010822313820de405a839f0c4e16741748676800f01b402b822313820de405a8047000e2972023c021044627041bc818712ae03544da822d045226e44d9805d0c4e187c2ce8047137e0c3c0cb8184808f02d404e84a71602083415c814d010500864e38021136a03544ab80d9134e015c11189c1008e136434d80930c51011e4ab89a700da088c4e080070b1e0a82010c06d00ae088c4e0822f0a0606743488629134e164c06980808003014c4de80571386088c4e080cf019a26d44d38001137e01cc01089c7045e140c3484021937e0c3c06689a7019e26d4065895700ae088c4e089c3099e008402389ba804300e41ba86290c4e0084305861f045201a2023c9bf00e603344d3817d019e26d4065895700ae088c4e08047136608a42c380970d21011e023821d17ea114c4e2409788b2140468d4001819a269c0be80cf136a015c11189c106f202d4000858f0b32164c2e7862b06ae025c0ce89b306122eb44e34001819a269c0be80cf136a015c11189c106f202d400083a3033a14044e289c7063226cc1ab818d14a6025a18ccbad08322aba0c6c0cd134e032c5d58956812f088c4e080cf136a06744e38379016a0e8c28080cb12ae19ec22c8d1a800303344d380cb12ae088c4e080b50c52294c00080cf136a032c4ab82231382027c1178229138e26cc253836d061219ec22c818c80a7270c0298097137e0c641b18985019e) (ReplayFast.packedGroup 6 0x3a41538015016a03743c3891f034e2ea4164809c81bb013400a823f066502d600a88a5113e0cca04ec04d01d20af40778398809b013406e8015047e307425d88d6809b02740268015016a15142ad867f0bd61a142c5805f0396202205ac1cb0f4212fc00a87c70b0209fc3e540ad817e1e82027c8a70276013c437409d809a236421d8b29064208fc45c8c27118d013635480b500220acc4354015802a0274162804d114202b405ac2b70d5102b602680150f9e158c492809d058a2284153886b016a248c163882d015a1ac449340ad802a01344948a6d0cfa27bc49284671945013604e82c5058e0054056883511520a9c438855102161aa40dd892d0002013411888b504e224ba085c0ad013a0b1415b88a8815b0274162801501d202b4354838502162292056c2b301d1027600a87830f1603a404e82a70ead027616187390f1600543c180e914da19f44f78563013a042c3c3409d8a8a06ca049c4d3033219445ea4015813a1e2c04e872b03961ce400a878705861d5c056878904b60bd43a5856301ce024c0dd84cf024a2c74245844c813b072c00a82c7058a20c43fb82f5098a1f9441a81bb013a04945ca88170642106c410409d8f42074c04e40ad8af6086200ac1cb002a1e2c1638834802b124c2b18545039607340e380ad0c6a156c33f867d0cba27bc5a48125197a00540804125905e0b1c3c2410b94da19fc3278bd502161e0c16282a71141042e2b18a6d0cfa27bc33f865d0926072c0e38b490c6a32f40c640dd9012072c46a40c58562046c2fe82c905ba27c41708caa80eb01d406182f5056a2ff2061c075145a12d40618b03040a0b244f884cf095e2c1418e8102818729b433f864f17aa15140a687711116069c5848c7d14da19fc2e5824302ad01d651684c10a8a11a422387190e6a0bd42e381a7026e2c22023c723008e120a008c29101d2221c00882cf052203a4080854b0ab627c434e867d0d12133c2f9860500ea0bac23a82c518f21e5203ac0750e5a049412b873d01ba1e5203ac22f070e0b3c24982c518ae05f4062807509ca29a43de40758bfe190c03a80c300aa0a5a008c29101d2152c2ad86890c0a0044197876c8023152c2ad86890c0a19f42f986850cb20b3c4f884e10d3a1c743c682c518ae0bac0d080110b721f540e98865052e14c4145810b08c105de26582c1161a09e41128165056e05da0b6c1c119e5036e06d816c808302bc04f804081b303640da410d898a122c5ca80b9021a0a0c02d804b827a1c8c27e816d009507d6267841683c304f404c40c989a6066204ac22d0192025202fc25f00be07d20ccc65f0d4631ac0cc40d180160f72052c52501a20892050c0a1014a10720d5c4810736337a06acc4d01a904c60a283e881e712f463840f189722d2203fc07f0a3903b62ab82f518c20b5c5a289ed055d0196102837d00ca31b4120406b856600e201ac06b0069039603581aa802301ac008402b80d600aa061c06b0ce102560358a9880eb01ac2d7406180d6025201cc061091600e44ec823908b20ebc4af80c3071e03c465289db19a2186c2cc80e500ea0a844c640e5891600e44ec84590472030c1c7806101e232944ed8cd10c2e284c21c80e5031603b45a740f188722f2411b40c3891600e41d7806113b208e4078835a80c3030c01cc2390872155c19b8479055a18442458039047211e419c8439067a0d245e487c5112a018427d4039847200e421c848b122a27640f080c301e22f2418b40f189160d3422a89dd01e2276c1ca8c3481e30ddc22c8cd1061e184c30b861f1426122c21c8557197a03b418a83c906bd03b614880e101e203cc4cf8a431349030e245843901ca155c564829b031603b41474039891608e4267843906720cdc23c8343000227742258291067a0d2422b829b13ae257c25a836d0072030c4ed8131061a29b419286850c1a183c2c58a390b3208ac28342398872122c225855713c211fc5fd83af06720cdc1a1895f13ba0dec19e84cd0536275c4f6836d00722ffc5d989da846f155c48a84a308f908ce67988f2845323444628b3911c9088e1bf8bc68247048c18040478e46011a091c123057508661fd8b8e8427006c00a420f81a6073400a420b8276229a0feccdb198e1fda013c2b7004d07be10281ad163d068e0a0800b058102d60ed86550cb219743528b4880e710242708af880e30fd40d1840b084d01be02a805103dd01b62a281a30816191a035c705165e082c374867d13de01b4039806f0c7a0f4c37681fd0e0a01ac0e281c90a8a081458182c1059206b4114870080db1b2c2f580b500da01c4161821304ae1b020fec6fb041e07f4382420f8df61c141078b210cbd083e10782190dee1c043798705016a0b94080855700e601b4038843909121214111832b139e263c10e8b0084471c1405a82e5020201ac0bf8cbc843301cc038849e82c312dc33140b584161b8c382867f0cba058405a86f315ea020c37d40b5816a1c0210bc5b3020902d60e681c7039601ac2648b0d016a0964069848f01160fec017857b00d60514034830705b60f5c16c83130789058637181610cfe085c10c870504da088c36d82330e4d08a62ba8c25045108ce33e89ef040a1c142a58b030d8e0b242ba82370453133c67a86f68447072c10b42198cba01cc038849a842f1b2c33f85eb097e))) (q (q (ReplayFast.packedGroup 6 0x3c1f0806e80ab139c1a740098012072c004807500c2018c2a2855b0cfe18bc0e38a2d00aa00942de80710642062c5f58069002901c601285bd011a071c24580fd172a15a415b8633131a0b3407b89cd0b1a0844413405580b60094038805480c729b433e89ef0a8a01c40128061001201d403182e500b601540408c85166e328c16480d1195a01a424581bb05760414580833701ad0206536867f0c5e0204163881d107a02a441440818f221dec0a5877e80eb00240e5806300b601c4012854501fa23d45be8a6d0d0a196403a859709e2076c42282c70f3101d603a88ef0052204203ac45d190a203a038c02500c200242648b0d07f628b4038406380c2002415880390229018603184b500c203f460e40618012018c264806080c7040400481cb14da19f44f7867f0cba01d42b583eb014a123c03180bd183a009404040bd94da12542a28c690bb1029600483eb039623d460e800900c3072c01281010012072c030805a80eb04bc0808009039629b433e89ef0cfe197456180fd00ea158c040c5a5169201ac2914075838e072c0808c1d0b7e12a4069407180d2034a030c06b0cc9015647a8c1d0d2a13bc642857880a31a542a18be309dd0026004812700460144030871900a9018627980ed0229015660e8023190101460048127004604042b882e50ab619fc31780fd065a00ae01185950b0a00ac16380a9104900ae011814b0ef9002601188e914da1a1432c812700b6008c01584cb00121c84028810110e615ec13c81db126212340958c3304fa02941d2824901020c14059405180461e34640814d183a0b1415a88aa801300ac02a800905220fd453686870c92016c03a806100e2101464b8b2516c2137c26e81a500a101d620780618046232a004c101170a132c0938061099e30841d283a709ee07a405b800880c304042bd89f10592035202ac12718a2049c01580230d3229b434386490a8a008c02a869d15f2133c3bb82c90046191c12282e70eb5015601184050ef9014653686850bc20b542fd806100aa01440f6402b8056049c03a802314da1e5c33f89070c5e15145fe8b97123202a61fa8405049a054459e402b94da19f44f786850b161514011805b0e3a24cc6098ca303ce141459b826704aa0de40158a5c80eb008c05e405b80b6072c3dd87b714da19fc33e86870c5e18f44f7864900ea0054200813504de2bec20f8a6116621a742dd8181070208ec06386bf00c101d602d80750e52020e012861d1592085a03ac7b714da19fc317808300b601d4294848f0b7e1eec1fa826901a600bc0a2806905360c841de80f7022202560828633028a043c59a40838f76005431f87b680eb01d4163879e80eb1eec1fa8c1c80b71ef4011c12d004602542a2805b098e29b433e89ef0cfe18f45818205163e0b2409989f10d3a133c1fe8203095e0d741e9801503be05140e480a8804701d42258bfd14da19fc32780950106113c2258bfd14da19fc02d84330dfa222c1e087710186008c00a81131199030e0ec86e4810729b433f864f00ea0254041844b17fa18bc227852f01fa0a541dd409580ea230c07988bf0a8a29b4340805b019203d44604075812a22ec062809510fe30243b282c50a8a112c03a8b96812b302402d81c5039229b433f864f17aa031428080e901e2025406186b50c7e07bc00a40c394da19fc22582c501860f0204ac7710df20252078c0e907e60314536867f0c5e03c2074cc0901d103c653b80f70b9903a63b583f714da19fc3178a7701ee2cf44644095858a1a2430286870c92069c5b0843105da0bc41bc8189012903162bd805b04f22e142658b5b0562338408d82fb02ce031202dc05b033a09b2073c83d023a045a068c01508021b6202dc05b181204b202dc05b089603a403a818700b704b460485aa80970c9c21d8ac9098a071c082805b0c3a054c025828280ff068c068406f898a2c746458367040e01bc03f40538522014c47940e58592274c55640dd894a174c1a58205163e07140e481ac81ab0adc09140bd89a6325c46540358dfe00d447140b5840e041a056c7e30e92143442b401180222162010c2cf0042244410a406f8876131449d856b0536337c06a404f898a092c0b6404d8576151c27e824f0bbd005606e804f002a013446d80b5020201bc10680d1114221ac167891d081e2432037c06f11b6037405a810101560052037c04f11b6037405a8101009a0054068882c809f236c05a812c809b236c02680dd016a0402026c8db016a01343d4854b01ba1ebc02780f1039602b2026c8db009e03c456480b501ba0054037884f0abe1a142f081cb009a1fdc0e381eb01ce074c26788a3021a322a037c04f11b603c405a8a6d0cfe1a142f5858b00de072c05e87e480df013c13288db14da1a2430286850bc201bc33e89ef0a8a00540a482cf186e30342b982ef09ae13642b1817d0a12108c072404f81e202d406e88db114e072c41982c3009d03c605a80dd021603c4026410b816a042c09688da81cb031c072410b816a037446d88a110d6157c344860501e220ec2b940f1802a037405540ef84f2326c102837102ca0b0206ecccd002902d66048014813b133c26a8232809b07f4105401591b6013422580e9002a0acc3544015809a03a4536867d13de19fc32e8015031a03c438b878f123e00d44874015809a) (ReplayFast.packedGroup 6 0x272073c0030451038e00181788197000c06540e1800623ca06fc00307a9035e001831e81ab000c34940d1800617c2067c003094903260018260818f000c1c440c580060cea061c0030695030600181e4817f000c43640bd8006328205ac0030e4902ce00187148163000c38740ad800621a2054c003115d029e00188b6814b000c462409b8006218204ac0031029023600188d08117000c4474083800623e2040c00311c901f6001872e80eb000c3ba407380061e4a038c0030f3901be001874480db000c429406b80061f5a034c003103d018e001884a80c3000c41f405f8006200a02dc0030fdd015e001887c80a3000c3b1404f80061f12026c0031055012e00187cc8083000c3d3403f80061eaa01ec0030f0100ee001874e806b000c3e440238006242a007c00311ed00264118014800f02640cb40038006002400a4003800e000c0e58082801300240038a6d0cfe18bc0078b87117619f44f7868100460f42007c009000e29b433e89ef001e00ec45d802386ba13fc58e400f800e003c0018009039601fc536867f0c5e131421d8493004600d45f5835d007e075c1b98bb2807722ec6698a6c806b03dc1e480030012001c0e5807f087613140078a6d0cfe18f41e98133006a009c0b580450116026c04f828f057a075c59a829f0481009e14782b314d5001e00180270076001c6668280800f001c01acccd0005001e011803b001e29b434285e10922009c01a800302920024249805b145a050c0ca80a7136e05d423481f1000e0aec2a389cb09fa093c11381b903f612cc2f280990b2601141508988800f0a8c00389888077009c01a8003001200ec01e84c3014e002c026403d8012130c0018a2d03520fe40ba84690016143c0a982bb058214e429a82d902be05940df82e101be04a45f9403b804e000c004803b0352002c15d82c105e6058c147403b804e000c0058035028d009e01a80030012009c07780aa804f002410284c700060524007805b0922028c53686850bc200f413b804100762c7c01381e106a90106102820d0926094411081eb03e22c0c179807d139900f600480350156000a01acc090007002400182f5006a29b433f853d007a03f4331403d8b5a010201ac03d001e01040e58a6d0cfa27bc342858b0cfe17ac2b0804b119e00d4478404b8ac6003c004805b09a2017c33789d1100d010601e805b000629b434486050082002402781c9098e10fc2be856f038a003c24883fb056629dc07d81e3019e0e0c131811f1406012a01ec03d000607240e58009098629b433f863d004632040288015056629dc07d83fb08ce10542ed89df145a0d7451281dc80a300f40e281c9001228b40f7404f8046013a01eca6d0d12181402d8023008200f4027c06b088e20343b6850d110d00f6001803d0011010600482f5000500f65648029838e078c008c02f01a611a2006cb5b0af60c0a001c003056e016c004800f0022072c001800d0042073401e81c708762b24019818b098a098c0288015180200040e98329183a00a416387e28053016c63380090082015c3c880290e7501063bd80290e6d00f61098002804f02c405a402188762b24069857b091e096402089f3007a02ca006c00300220024564820f001a004400785450012016c478876f0ab60b1c33f86850bd6162c02f400d8022072c007880e800700440e5800f0a8a000c291804f00421fac00687fc8043009c008800f000615140308889001210ec262800f00b6008425f88f080c3003c0048851017e21e2013c0110396003c001800908762ca419080271112216c07e800f00b604243008603117e18bc340819a809f000c00881cb001e016c0278027804e1faa027c2571111009e291873f0ffa30f441c40038022003c0048c01039610ec564805b18ce19fc34286890bc21814027802703a607b4001842d00c200a4084866b0ec2100c67140618022072c02780091592003c600805b004e074c21d8c670d0a17840f68003085a151421480c100b6074c63386890c0a19f44f786850cb2003c03087f919d62004039806d05a213544e885a908c5018619780e680070304000828d04a2072c59480d3091e2e740708993000604e42c885b101c603e2013c05b18ce1a2430280110396009a027c0110396016c53d8c670d121814013c0ad109900460278023001e016c08c8011001e009a027c02310b10046011801080572c6400a400f80c2003c027800901fa29b433f862f00c6169c03482e5183a00ac030800f0012013c03185a7199a01a60118a6d01fa15c40348b7d0b6e029c624801508ce1902034c02302f5018e01183e1076e0042030c0f50011013e030800f009e169c031806880d7008c0c24069804630240c2406385ea0022027c00f0012155c220853b09860ea453680fd009e123414284410aae14ec1ef8a6518ba0af42e28cf080c3002422080558aae0192027c67d13de19fc31e8023002a119c1e6835d15d6133c5e8404b86a62252007c00f001213140e58b9500d6013c02a804b0afa14aa02ac1c700122b240e684c5017213aa027c1cd00122b2426280b9038e00cc245806b009e05fc02a84730716129c0d5813080ab00240e68ac9098a02e40e3803300d6013c5ca848b001e12041a0821300122b240bf81cb00b60a0444a828d0129003e004848914ca139c0de805500d6)) (q (ReplayFast.packedGroup 6 0x6400584d318b6150400285ab02c219b400e4019802a022c00480190b56316c01083c7009e10f404a4021814a00640278009011616ac2a08a2d0042316c3318601017d0086030801900de0134202820f00be011c0fb86450486016a004c02701a2030c0408095017a10ec2df84b5009e0084200800902022c3459483270116175423b809a8043009c06185bf01a2008406e80d301ca023a010c027017a030c21d80d116520c84010862f0049009e01380130029009e0e580ce804b029407e8a1b0119006e17a82d7168a04541588b5b006e155c0ea82aa802b072c00a80e9001e10cc25c800718b6006c03c808a8037001c03a4015810e00160038025002a2c7c00d80eb0092001200dc02500360dc4102801518762c0c26380a3051e0a7c1b58ad10bd2040a00dc025002a006c013828e800b2c7c1028c3b188e131c0518099036e001402e8696804f2c7c1028c3b098e028c0758043004d006e0128015163e081461d84c70146001c015801b005e03bc044809f00a900ae581829f00ca011404c4015802a1c8c0038025040a131c2418025040a051a012c025000e00aa012c0250106072c074800f08662ff429f800718b619e4347866113de0bdc0f9800718b60aec06682c90aa200ec03681f9007d00ae03a82c5011500960e58025018213d424881c2804b020c516800702060acc221810901cd007e219800e8017002c0038009098a0092004cccd00b2019c00480a50a820fbc02c8019003e029c25f868f0c76014c440401f8032016406b80191812007c02b8007018e002405283ef0a82104402c401f8032001c0638009014a0fbc04b401d818e141a00cc0070056002e00c800901fa333402c80e9098214fc00380a5075a002c06380670bda07cc15d82c1059204cc4fe852d080202a2005c019001202941d680fd199a001c02c80e9098214fc00582bb05820b24099801d058610f4296840100d5007605484010d4e09ba00cc007004a130c2b6802d003e006400e80fd199a016407484c10a7e011421580c7033e00c4033c2c3011500c62b3860505e2022a016c007004a28b40188009005a073a018c007004a333426180c701fa016407484c10a7e2fd415d82c90fce022a016c02d00621124019820908b612c41ca806680b3001c04a405580ce2b42015c07f004900260768a2d01ba001c012800901ea03ec07c839b0bf10026003802501ba00ac20981930066337c004402b81ce03cc07c4027813201540024015839603a458182bb001e2ff40f98433002a1974336810b0106041c2834015820e1262003c00701da009c00380dd01da005407d80f90142024200ac02b0592001c07680dd010a01640d88c61039603a403b80d5001e0d7403d8c4b185e125c0f480e101e20e4c00a80090a6e14e40aa8bbb090d00ae003802a810b001c06e80ed0afa15bc15e81cb01d201dc06a800701ba03b416480850402087c0b7817114d6063c07f80fb01f2107407380e3015503fe007835d092e03842ab85e9197e0db400480ab81fe2842042c0ed058101de00380ed163d001e00380270106001c03b8081001e134c0e580e908020b040f98b1304e901de58f800781023024042813d026601dc0e481050156001c5814105801e026c08286a10c7a29f404641058802330404140858266004c082808b010a302404d4085859e0212048c0e701c607240aa401581ba03e40488014804f009c15e410b8106022c132804e81f703b406e80fa82130a3c0e5810901d207cc102836f001d04264c382c101d63372083c4d3010504161f6808082030f241fd401587c6005207dc3e5002903e61f3801481eb0d9c00a40f386d20052078c365002903be0a2801481db050400a40e787660052071c3b5002903761fc801481b70fcc11e40d981c2053c58140cd87620bda010c095009e1804010808b017f038c53c40b7858e1504027843d011502be04685410106025411a86310c662e0c0404087804e2c0a023c06f034e017a013c0fd004e0b2451682c10266011c0ec8015010b2a5c0464047804e0b2400984cb008e02140c18a76810b072c1e38013145a03740458081066201d2013c205006e009a03cc2c505fd009e10281cb01d2003c16480bf004e0ae405b82c9040a003c0e580e9019a02141238079010e0362042c4cb010a0e9c615816e810f02bc276808681b30b24102800f016e072c07480cd057201e40f9802705be0874293816f03ea09ea05bc013040a003c15c807903e60b2426581cb01d2033405b83a7074a0b7c0ca80d901c23054267852704f503662a68158816f02dc28f40cd891a02fe0b980e0816f316c0f984cf02b609d413d83fd0a9a038424685250ad602dc1f283e306362eb205bc015080202fc1628072804f004c0c7802716ae063c013801318120362013c0db0026009c0c784cb05660b8c535815d016d009e06d818f0026132c0da80cd0242089415c802681b70b2414780f701cd004e13c857b01b6003c009817703fe03b4077818f160d03be06d800f002605dc0ff80ed035e32a2076cb8505a5004e06d800f03522e1413c857b09960e9c290809f0025036e07682b718420e9c1d282790af6132c08d8bc70446036c0b4822481db133c0e580e902ee07cc0c840e5827e0052029c40d01ca310a001c00300a503a600188ec81bb000c06e409d8006) (q (ReplayFast.packedGroup 4 0x2e040800b0006003c05285410012003467e8074801b000435082fd0119000e00580a501fa001c0008501000a02bc002863301ee000415b82f5145a03f4004807d007600f40398003002e036c006862d0ad233c404e400d898a02e423d4007809e001400d809b0002072c07481c5039228b42a8800718b6024c0078205098e036458f844109620274099808d017603cc07780328003020c00a8005002628b40088001038e0734165400181060054002857b0012000401a806b0096299c06d40018106001400a857b024600142bd800d043600041e380e90a4e03f400982c9003201a4026805b00c2032432983ab080a000c1ce82930aee123421a801e80330b24002857b001a086c00080e900320384065800318060cd40564019800a15ec006821b0d5a0742006c0050026006416b800c803300140098b5b01ee00a4002857b001202c405a80db0165005615b8005802a002400c800b18b60014011807100c6029c16285410f86037c1434005814a00640058c5b0a82007402880c5000a16ac208806e803b002c00c8009003a316c00280b700bd00762a0800b18b600640048005145a00740fc854116be010200ec2c9003a0aec1048019000a031c0058c5b00120b142a08c7b078219b45a080e10136078c159803908d10076052800f0012) (ReplayFast.packedGroup 1 0x8003001e134c052854101fa001400380090102002c026854f080a2a9c31980f70c59))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19099 : (runProg 6 (evenMask 217) (s19099,get4 s19099 0) p19099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h38 h52 h63 h64 h76 h82 h84 h90 h93 h94 h100 h102 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s19099 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5244,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u93 Z1054 93),(R u63 Z2404 63),Z3615⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5599 u38 38) u102 102) u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,(R Z1230 u84 84),Z2662,Z3860⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z5766 u106 106) u124 124),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,(R Z1654 u94 94),Z2878,(R (R Z4543 u38 38) u102 102)⟩,⟨⟨(R u7 Z719 7),(R Z6907 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1993 7),Z3319,(R (R Z5027 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5277 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1114 82),Z2458,Z3665⟩,⟨⟨(R u71 Z324 71),Z5626,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1375,Z2746,Z3882⟩,⟨⟨(R u76 Z584 76),(R (R Z5821 u112 112) u124 124),(R u76 Z584 76),(R u76 Z584 76)⟩,Z1712,Z2928,(R Z4652 u112 112)⟩,⟨⟨Z761,(R Z7322 u28 28),Z761,Z761⟩,(R (R Z2053 u36 36) u38 38),Z3378,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5300,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R u71 Z1163 71),(R u121 Z2544 121),Z3739⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5713 u38 38) u102 102) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u62 Z2790 62),(R (R (R Z4147 u38 38) u84 84) u102 102)⟩,⟨⟨(R u93 Z635 93),(R Z5866 u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,(R u100 Z1848 100),(R u62 (R u57 Z2971 57) 62),Z4933⟩,⟨⟨(R u65 Z849 65),(R Z7592 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2207,Z3443,(R (R (R Z5144 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5462 u38 38) u102 102) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1198,(R Z2637 u52 52),Z3806⟩,⟨⟨Z387,(R (R (R Z5734 u38 38) u102 102) u112 112),Z387,Z387⟩,(R u93 Z1591 93),(R u63 Z2842 63),(R (R Z4426 u38 38) u102 102)⟩,⟨⟨Z683,Z6853,Z683,Z683⟩,(R Z1894 u38 38),(R u62 Z3191 62),Z4988⟩,⟨⟨Z961,(R (R Z7768 u28 28) u52 52),Z961,Z961⟩,(R Z2342 u125 125),Z3512,Z5209⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5260 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u93 Z1067 93),(R u63 Z2409 63),Z3633⟩,⟨⟨(R Z295 u102 102),(R (R Z5603 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u57 Z1250 57),Z2693,Z3864⟩,⟨⟨(R Z514 u12 12),(R (R Z5777 u106 106) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1659,(R (R Z2904 u52 52) u64 64),(R Z4567 u106 106)⟩,⟨⟨(R u7 Z725 7),(R Z6990 u52 52),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2007 71),Z3328,Z5033⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5282 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u7 Z1132 7),(R Z2478 u64 64),Z3691⟩,⟨⟨(R u71 Z328 71),(R Z5630 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1389 u89 89),Z2764,Z3886⟩,⟨⟨(R u76 Z589 76),(R Z5826 u124 124),(R u76 Z589 76),(R u76 Z589 76)⟩,(R u100 Z1754 100),(R u57 Z2939 57),(R (R (R Z4910 u38 38) u84 84) u102 102)⟩,⟨⟨(R Z779 u12 12),Z7416,(R Z779 u12 12),(R Z779 u12 12)⟩,Z2083,Z3385,(R Z5094 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5308 u124 124),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R u71 Z1171 71),(R u121 Z2551 121),Z3762⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z5718 u38 38) u102 102) u107 107) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1553,(R u126 Z2809 126),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z652,Z6713,Z652,Z652⟩,(R u108 (R u100 Z1853 100) 108),(R u57 Z3021 57),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z7602,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,Z2295,Z3449,(R (R (R Z5155 u84 84) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z5479 u107 107) u124 124),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1203,Z2644,Z3824⟩,⟨⟨(R u1 Z401 1),(R (R Z5739 u38 38) u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1614,Z2854,(R (R (R Z4515 u38 38) u102 102) u106 106)⟩,⟨⟨Z693,Z6888,Z693,Z693⟩,Z1914,(R u126 Z3201 126),(R (R Z5004 u38 38) u102 102)⟩,⟨Z976,(R Z2347 u125 125),Z3525,Z5216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5264 u38 38) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1084,(R u63 Z2417 63),Z3642⟩,⟨⟨(R u7 Z306 7),(R Z5609 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1341,(R (R Z2714 u84 84) u124 124),Z3874⟩,⟨⟨(R u76 Z522 76),(R (R Z5794 u107 107) u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u65 Z1689 65),Z2911,(R Z4599 u107 107)⟩,⟨⟨(R u71 Z740 71),(R Z7097 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u71 Z2016 71),Z3352,(R Z5039 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5288,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1141 7),(R u57 Z2509 57),Z3710⟩,⟨⟨(R u71 Z332 71),Z5640,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u90 Z1421 90),(R Z2770 u125 125),(R (R Z4078 u38 38) u102 102)⟩,⟨⟨(R u76 Z593 76),(R Z5838 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,(R Z1790 u36 36),(R u57 Z2946 57),Z4922⟩,⟨⟨Z798,(R Z7446 u28 28),Z798,Z798⟩,(R u57 Z2099 57),Z3413,(R (R Z5120 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5438,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1182,(R (R Z2586 u18 18) u52 52),Z3778⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z5723 u38 38) u102 102) u107 107) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u63 Z1571 63),Z2826,Z4231⟩,⟨⟨Z664,(R Z6754 u28 28),Z664,Z664⟩,(R u108 (R u100 Z1858 100) 108),(R u63 (R u57 Z3031 57) 63),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨Z922,(R Z7692 u28 28),Z922,Z922⟩,(R Z2319 u61 61),Z3471,(R Z5169 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5486 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1210,Z2649,Z3830⟩,⟨⟨(R u65 Z428 65),(R (R Z5744 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1632 u28 28) u64 64),Z2863,(R (R (R Z4527 u38 38) u102 102) u112 112)⟩,⟨⟨(R Z703 u94 94),Z6892,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1923,(R u63 Z3231 63),(R (R Z5008 u38 38) u102 102)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R u62 Z2358 62),Z3550,(R (R Z5236 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5271 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1101 u18 18),(R (R (R Z2450 u107 107) u112 112) u127 127),Z3649⟩,⟨⟨(R u71 Z319 71),(R (R Z5615 u106 106) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1363 u28 28),(R Z2741 u61 61),Z3878⟩,⟨⟨(R u76 Z578 76),(R Z5804 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,(R u65 Z1698 65),Z2923,Z4634⟩,⟨⟨(R u71 Z748 71),Z7189,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2022 71),Z3359,Z5048⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5293 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1148 7),(R u121 Z2535 121),Z3722⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5709 u38 38) u102 102) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u93 Z1487 93),(R u62 Z2777 62),(R Z4086 u107 107)⟩,⟨⟨Z626,(R (R Z5848 u112 112) u124 124),Z626,Z626⟩,(R u100 Z1797 100),(R u121 Z2961 121),Z4929⟩,⟨⟨(R u1 Z823 1),(R Z7588 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2157 u44 44),Z3425,(R (R (R Z5140 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5458 u38 38) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1194,Z2613,Z3789⟩,⟨⟨(R u71 Z368 71),(R (R Z5729 u38 38) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u93 Z1581 93),(R u63 Z2834 63),Z4338⟩,⟨⟨Z676,(R Z6841 u28 28),Z676,Z676⟩,(R u108 (R u100 Z1864 100) 108),(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z4984 u112 112)⟩,⟨⟨Z942,(R (R Z7752 u28 28) u52 52),Z942,Z942⟩,Z2330,Z3501,(R Z5180 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5500,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1223,Z2658,Z3839⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z5750 u38 38) u102 102) u124 124),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,Z1641,Z2874,(R (R Z4537 u38 38) u102 102)⟩,⟨⟨(R u7 Z710 7),Z6896,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1986 7),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5017 u106 106)⟩,⟨(R Z1047 u29 29),(R u126 Z2384 126),Z3609,(R Z5240 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5245 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1056,Z2406,Z3616⟩,⟨⟨(R Z271 u38 38),(R (R Z5600 u38 38) u102 102),(R Z271 u38 38),(R Z271 u38 38)⟩,(R Z1231 u84 84),Z2663,Z3861⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,(R Z1655 u94 94),Z2888,(R (R (R Z4546 u38 38) u102 102) u124 124)⟩,⟨⟨(R u7 Z720 7),Z6926,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1995 7),Z3322,Z5030⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5278 u107 107) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),Z2463,Z3670⟩,⟨⟨(R u71 Z325 71),Z5627,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1376,Z2757,Z3883⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5823,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,(R (R Z1734 u36 36) u38 38),Z2929,(R (R Z4667 u112 112) u124 124)⟩,⟨⟨Z762,(R Z7356 u28 28),Z762,Z762⟩,(R Z2055 u36 36),Z3380,(R (R Z5066 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5301 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1165 71),(R u121 Z2547 121),Z3756⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5714 u38 38) u102 102) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u62 Z1515 62),(R u126 Z2800 126),(R (R Z4150 u84 84) u106 106)⟩,⟨⟨(R u93 Z637 93),(R Z5869 u124 124),(R u93 Z637 93),(R u93 Z637 93)⟩,(R u108 (R u100 Z1849 100) 108),Z3018,Z4934⟩,⟨⟨(R u65 Z856 65),(R Z7594 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2209,Z3445,(R (R (R Z5145 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5469 u106 106),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1199,(R Z2638 u52 52),Z3818⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5735 u38 38) u102 102) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1604 u127 127),(R u63 Z2843 63),(R (R Z4427 u38 38) u102 102)⟩,⟨⟨Z685,Z6884,Z685,Z685⟩,Z1897,(R u62 Z3192 62),(R Z4989 u124 124)⟩,⟨(R Z964 u84 84),(R Z2344 u125 125),Z3519,(R (R Z5211 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5261 u38 38) u102 102) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1072,(R u63 Z2411 63),Z3635⟩,⟨⟨(R Z296 u102 102),(R (R Z5604 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,(R u57 Z1251 57),(R u100 Z2695 100),Z3866⟩,⟨⟨(R Z515 u12 12),(R (R Z5786 u106 106) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u1 Z1663 1),Z2905,(R Z4574 u106 106)⟩,⟨⟨(R u71 Z733 71),(R Z6995 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2010 71),Z3335,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5283 u107 107) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1135 7),(R (R Z2479 u44 44) u64 64),Z3696⟩,⟨⟨(R u71 Z329 71),(R Z5632 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1390 u89 89),(R Z2766 u125 125),(R Z3903 u84 84)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5830 u124 124),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,Z1765,(R u57 Z2940 57),(R Z4913 u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z7421 u52 52),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u57 Z2086 57),Z3386,(R (R Z5100 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5310 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1172 71),Z2560,Z3763⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1558,(R u126 Z2813 126),(R (R Z4211 u38 38) u102 102)⟩,⟨⟨Z653,(R Z6729 u52 52),Z653,Z653⟩,(R u100 Z1854 100),(R u57 Z3022 57),Z4958⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z7641 u52 52),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,Z2310,Z3452,(R (R Z5157 u84 84) u107 107)⟩⟩,⟨⟨⟨Z194,Z5482,Z194,Z194⟩,Z1205,Z2645,Z3825⟩,⟨⟨(R u65 Z418 65),(R (R Z5740 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1628 u28 28) u64 64),Z2855,(R (R (R Z4518 u38 38) u102 102) u107 107)⟩,⟨⟨(R Z699 u94 94),Z6889,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1919 u102 102),(R u126 Z3202 126),(R (R (R Z5005 u38 38) u102 102) u112 112)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z2348,Z3528,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5265 u38 38) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1097 u18 18),(R u63 Z2418 63),Z3644⟩,⟨⟨(R u7 Z316 7),(R Z5611 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1355,Z2719,Z3875⟩,⟨⟨(R Z545 u107 107),(R (R Z5796 u107 107) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u65 Z1692 65),Z2914,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z7105 u52 52),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2018 71),Z3353,(R (R Z5040 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5289,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u7 Z1143 7),(R u57 Z2512 57),Z3713⟩,⟨⟨(R u71 Z333 71),(R Z5641 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u90 (R u76 Z1423 76) 90),(R Z2771 u125 125),(R (R Z4079 u38 38) u102 102)⟩,⟨⟨Z599,(R Z5840 u112 112),Z599,Z599⟩,Z1791,(R (R u57 Z2948 57) u61 61),Z4924⟩,⟨⟨(R u76 Z801 76),(R Z7568 u28 28),(R u76 Z801 76),(R u76 Z801 76)⟩,(R u121 Z2126 121),Z3415,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5441 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1183,(R u82 Z2602 82),Z3780⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5725 u38 38) u102 102) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u63 Z1572 63),(R u63 Z2827 63),Z4239⟩,⟨⟨Z666,(R Z6783 u28 28),Z666,Z666⟩,(R u108 (R u100 Z1859 100) 108),(R u57 Z3033 57),(R Z4981 u106 106)⟩,⟨⟨Z926,(R Z7694 u28 28),Z926,Z926⟩,(R Z2320 u61 61),Z3472,(R (R Z5170 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5488 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1212,Z2651,Z3833⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5745 u38 38) u102 102) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1637,Z2864,(R (R Z4531 u38 38) u102 102)⟩,⟨⟨(R Z704 u94 94),Z6893,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1977,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5009 u38 38) u102 102)⟩,⟨Z1023,(R u62 Z2360 62),Z3572,(R Z5237 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5273 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u82 Z1103 82),(R (R Z2451 u112 112) u127 127),Z3651⟩,⟨⟨(R u71 Z320 71),(R (R Z5618 u107 107) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1366 u28 28),(R Z2743 u61 61),Z3879⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5807 u107 107),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,(R u65 Z1703 65),Z2925,(R Z4641 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z7192 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2023 71),Z3372,Z5051⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5294 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1149 7),(R u121 Z2538 121),Z3733⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5710 u38 38) u102 102) u106 106) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R u62 Z2781 62),Z4102⟩,⟨⟨(R u93 Z628 93),(R Z5858 u124 124),(R u93 Z628 93),(R u93 Z628 93)⟩,(R Z1817 u107 107),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4930 u112 112)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z7589 u28 28),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R Z2159 u44 44),Z3427,(R (R (R (R Z5141 u38 38) u84 84) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5459 u38 38) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1195,Z2632,Z3801⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5730 u38 38) u102 102) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u93 Z1582 93),(R u63 Z2836 63),Z4347⟩,⟨⟨Z677,(R Z6843 u28 28),Z677,Z677⟩,(R u100 Z1867 100),(R (R (R Z3092 u44 44) u52 52) u64 64),Z4985⟩,⟨⟨Z943,(R (R Z7757 u28 28) u52 52),Z943,Z943⟩,Z2332,Z3503,(R (R Z5181 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5504 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1224,Z2659,Z3854⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z5755 u106 106) u107 107),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,Z1642,(R Z2875 u127 127),(R (R Z4539 u38 38) u102 102)⟩,⟨⟨(R u7 Z713 7),Z6898,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1987 7),(R u126 Z3305 126),(R Z5018 u106 106)⟩,⟨(R Z1049 u29 29),(R (R (R Z2396 u102 102) u106 106) u112 112),Z3610,Z5241⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5258 u38 38) u102 102) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u93 Z1058 93),(R u63 Z2407 63),Z3619⟩,⟨⟨Z287,(R (R (R Z5601 u38 38) u102 102) u112 112),Z287,Z287⟩,(R Z1233 u84 84),Z2664,Z3862⟩,⟨⟨(R u90 Z483 90),(R Z5775 u106 106),(R u90 Z483 90),(R u90 Z483 90)⟩,(R Z1656 u94 94),(R (R Z2899 u52 52) u64 64),(R (R (R Z4547 u38 38) u102 102) u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z6961 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1996 7),Z3324,Z5031⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5279 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1126 u94 94),(R (R Z2475 u44 44) u64 64),Z3689⟩,⟨⟨(R u71 Z326 71),Z5628,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1384,Z2758,Z3884⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z5824,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,(R (R Z1735 u36 36) u38 38),Z2930,(R (R Z4668 u112 112) u124 124)⟩,⟨⟨Z773,(R (R Z7360 u28 28) u52 52),Z773,Z773⟩,(R u100 Z2062 100),Z3382,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5304,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R u71 Z1167 71),(R u121 Z2548 121),Z3759⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z5715 u38 38) u102 102) u106 106) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u62 Z1516 62),(R u126 Z2803 126),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u93 Z644 93),Z6029,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u100 Z1850 100),(R u63 (R u57 Z3019 57) 63),(R Z4935 u124 124)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z7595 u28 28) u52 52),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,(R Z2210 u44 44),Z3446,(R (R (R (R Z5146 u38 38) u84 84) u102 102) u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5471 u106 106) u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1200,Z2640,Z3821⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5736 u38 38) u102 102) u112 112) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1606,Z2848,Z4438⟩,⟨⟨Z687,Z6885,Z687,Z687⟩,Z1908,(R u62 Z3193 62),(R (R (R Z5002 u38 38) u102 102) u106 106)⟩,⟨(R Z966 u84 84),(R Z2345 u125 125),Z3521,Z5214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5262 u38 38) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1076,(R u63 Z2413 63),Z3639⟩,⟨⟨(R Z298 u102 102),(R (R Z5605 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,(R u90 (R u82 Z1328 82) 90),(R u100 Z2698 100),Z3868⟩,⟨⟨Z519,(R Z5790 u107 107),Z519,Z519⟩,(R u1 Z1666 1),Z2909,(R (R Z4582 u106 106) u124 124)⟩,⟨⟨(R u71 Z736 71),(R (R Z6999 u28 28) u52 52),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u71 Z2012 71),Z3337,(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5286,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1137 7),(R (R Z2480 u44 44) u64 64),Z3707⟩,⟨⟨(R u71 Z330 71),(R Z5634 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1391 u89 89),(R Z2767 u125 125),(R Z4050 u84 84)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5833 u124 124),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,(R Z1787 u36 36),(R u57 Z2941 57),(R Z4915 u84 84)⟩,⟨⟨(R Z783 u12 12),(R Z7434 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u57 Z2089 57),Z3388,(R (R (R Z5116 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5432 u38 38) u102 102),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R u71 Z1174 71),(R Z2581 u52 52),Z3775⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1559,(R u126 Z2816 126),(R (R Z4212 u38 38) u102 102)⟩,⟨⟨Z654,(R Z6746 u52 52),Z654,Z654⟩,(R u108 (R u100 Z1855 100) 108),(R u63 (R u57 Z3029 57) 63),Z4963⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z7650 u28 28) u52 52),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,(R Z2316 u61 61),Z3458,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5484,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1206,Z2646,Z3827⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5741 u38 38) u102 102) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1629 u28 28) u64 64),Z2857,(R (R Z4523 u38 38) u102 102)⟩,⟨⟨(R Z701 u94 94),Z6890,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1920 u102 102),(R u126 Z3207 126),(R (R Z5006 u38 38) u102 102)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R u62 Z2351 62),Z3531,Z5219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5266 u38 38) u102 102) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1098 u18 18),(R (R (R Z2448 u107 107) u112 112) u127 127),Z3645⟩,⟨⟨(R u7 Z317 7),(R Z5613 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1358,Z2735,Z3876⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5800 u107 107) u112 112) u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,(R u65 Z1694 65),Z2917,(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R u71 Z745 71),(R Z7126 u52 52),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2019 71),Z3355,Z5042⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5290 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1145 7),(R u57 Z2518 57),Z3716⟩,⟨⟨Z334,(R Z5648 u124 124),Z334,Z334⟩,(R u76 Z1426 76),Z2772,(R (R Z4080 u38 38) u102 102)⟩,⟨⟨(R Z620 u29 29),(R (R Z5841 u112 112) u124 124),(R Z620 u29 29),(R Z620 u29 29)⟩,(R u100 Z1792 100),(R u121 Z2955 121),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R Z808 u112 112),(R Z7578 u28 28),(R Z808 u112 112),(R Z808 u112 112)⟩,(R u121 Z2128 121),Z3422,(R (R Z5125 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5454 u38 38) u102 102) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1189,(R u82 Z2605 82),Z3786⟩,⟨⟨(R u71 Z366 71),(R (R Z5726 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1574 u29 29),(R u63 Z2830 63),(R (R Z4326 u38 38) u102 102)⟩,⟨⟨Z667,(R Z6791 u52 52),Z667,Z667⟩,(R u108 (R u100 Z1861 100) 108),(R u57 Z3034 57),(R Z4982 u107 107)⟩,⟨⟨Z938,(R (R Z7695 u28 28) u52 52),Z938,Z938⟩,Z2323,Z3498,(R (R Z5172 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5492 u112 112) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1217,Z2655,Z3835⟩,⟨⟨(R Z436 u89 89),(R (R Z5747 u38 38) u102 102),(R Z436 u89 89),(R Z436 u89 89)⟩,Z1638,(R Z2872 u127 127),(R (R Z4532 u38 38) u102 102)⟩,⟨⟨Z705,Z6894,Z705,Z705⟩,(R u7 Z1981 7),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z5010 u38 38) u102 102) u124 124)⟩,⟨(R Z1044 u29 29),(R u62 Z2364 62),Z3574,(R Z5238 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5274 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u82 Z1108 82),(R (R (R Z2452 u107 107) u112 112) u127 127),Z3661⟩,⟨⟨(R u71 Z321 71),(R Z5619 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1372,(R Z2744 u61 61),Z3880⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5817 u112 112),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,(R u65 Z1704 65),Z2926,(R Z4649 u112 112)⟩,⟨⟨(R u71 Z751 71),(R Z7217 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2030,Z3373,(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5295 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1158 71),(R u121 Z2541 121),Z3735⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5711 u38 38) u102 102) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u62 Z2783 62),Z4110⟩,⟨⟨(R u93 Z631 93),(R Z5860 u124 124),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u108 (R u100 Z1846 100) 108),(R u62 (R u57 Z2966 57) 62),Z4931⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z7590 u28 28),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R Z2162 u44 44),Z3428,(R (R (R Z5142 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5460 u38 38) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1196,(R Z2634 u52 52),Z3803⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5732 u38 38) u102 102) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1585,(R u63 Z2839 63),Z4350⟩,⟨⟨Z680,(R Z6845 u28 28),Z680,Z680⟩,Z1871,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4986⟩,⟨⟨Z954,(R (R Z7761 u28 28) u52 52),Z954,Z954⟩,Z2336,Z3505,(R (R Z5188 u84 84) u124 124)⟩⟩,⟨⟨⟨Z268,(R Z5506 u124 124),Z268,Z268⟩,Z1228,Z2660,Z3858⟩,⟨⟨(R u90 Z472 90),(R (R (R Z5759 u106 106) u107 107) u124 124),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1649,(R Z2876 u127 127),(R (R Z4540 u38 38) u102 102)⟩,⟨⟨(R u7 Z714 7),(R Z6899 u52 52),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1990 7),(R (R (R Z3315 u112 112) u124 124) u127 127),(R Z5023 u107 107)⟩,⟨(R u93 Z1051 93),Z2401,Z3611,Z5242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u93 Z1064 93),Z2408,Z3620⟩,⟨⟨Z290,(R (R Z5602 u38 38) u102 102),Z290,Z290⟩,(R Z1234 u84 84),Z2665,Z3863⟩,⟨⟨Z512,(R Z5776 u106 106),Z512,Z512⟩,(R Z1658 u94 94),(R (R Z2900 u52 52) u64 64),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z6969 u52 52),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1997 7),Z3326,Z5032⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5281 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,(R (R Z2477 u44 44) u64 64),Z3690⟩,⟨⟨(R u71 Z327 71),Z5629,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1388 u89 89),Z2761,Z3885⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5825,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,(R u100 Z1741 100),(R u57 Z2936 57),Z4679⟩,⟨⟨Z774,(R Z7413 u28 28),Z774,Z774⟩,(R u100 Z2075 100),Z3384,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5307,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1169 71),(R u121 Z2550 121),Z3760⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u62 Z1520 62),(R u126 Z2807 126),(R Z4167 u84 84)⟩,⟨⟨Z647,(R Z6409 u28 28),Z647,Z647⟩,(R u108 (R u100 Z1852 100) 108),(R u57 Z3020 57),Z4953⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z7596 u28 28),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,(R Z2212 u44 44),Z3447,(R (R Z5149 u84 84) u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5475 u107 107),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,Z1201,Z2643,Z3823⟩,⟨⟨(R u1 Z398 1),(R (R Z5738 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1609,Z2852,(R (R (R Z4514 u38 38) u102 102) u106 106)⟩,⟨⟨Z691,Z6886,Z691,Z691⟩,Z1911,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z5003 u38 38) u102 102) u107 107)⟩,⟨(R Z967 u84 84),(R Z2346 u125 125),Z3524,(R Z5215 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5263 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1079,(R u63 Z2415 63),Z3641⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5606 u38 38) u102 102) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R u100 Z2704 100),Z3873⟩,⟨⟨(R u76 Z520 76),(R Z5792 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,(R u1 Z1672 1),Z2910,(R (R Z4584 u106 106) u124 124)⟩,⟨⟨(R u71 Z739 71),(R Z7025 u52 52),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u71 Z2013 71),Z3351,(R Z5038 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5287,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1139 7),Z2507,Z3708⟩,⟨⟨(R u71 Z331 71),(R (R Z5636 u112 112) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1393 u89 89),(R Z2769 u125 125),(R Z4051 u84 84)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5835 u124 124),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,(R Z1788 u36 36),(R u57 Z2945 57),(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R u76 Z790 76),(R Z7442 u52 52),(R u76 Z790 76),(R u76 Z790 76)⟩,(R u57 Z2095 57),Z3390,(R Z5119 u84 84)⟩⟩,⟨⟨⟨Z88,Z5435,Z88,Z88⟩,(R u71 Z1175 71),(R (R Z2582 u18 18) u52 52),Z3776⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5722 u38 38) u102 102) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u63 Z1560 63),Z2825,Z4222⟩,⟨⟨Z663,Z6749,Z663,Z663⟩,(R u100 Z1856 100),(R u63 (R u57 Z3030 57) 63),(R Z4964 u124 124)⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z7676 u52 52),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,(R Z2318 u61 61),Z3469,(R Z5166 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5485,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1207,Z2648,Z3829⟩,⟨⟨(R u65 Z424 65),(R (R Z5743 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1631 u28 28) u64 64),Z2858,(R (R (R Z4526 u38 38) u102 102) u112 112)⟩,⟨⟨(R Z702 u94 94),(R Z6891 u28 28),(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1922 u102 102),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z5007 u38 38) u102 102)⟩,⟨(R (R Z995 u28 28) u52 52),(R u62 Z2354 62),Z3534,(R Z5220 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5269 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1099 u18 18),(R (R Z2449 u107 107) u112 112),Z3647⟩,⟨⟨(R u71 Z318 71),(R Z5614 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1362 u28 28),(R Z2740 u61 61),Z3877⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5802 u107 107),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,(R u65 Z1695 65),Z2922,Z4633⟩,⟨⟨(R u71 Z746 71),(R Z7178 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2021 71),Z3357,Z5044⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5292 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1146 7),(R u57 Z2522 57),Z3719⟩,⟨⟨(R u7 Z335 7),(R Z5650 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u90 (R u76 Z1432 76) 90),(R u62 Z2774 62),(R Z4082 u106 106)⟩,⟨⟨(R Z625 u29 29),(R (R Z5845 u112 112) u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,(R u100 Z1794 100),(R u121 Z2956 121),(R Z4927 u106 106)⟩,⟨⟨Z811,(R Z7586 u52 52),Z811,Z811⟩,(R (R Z2131 u106 106) u107 107),Z3424,(R (R (R (R Z5138 u38 38) u84 84) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5457 u38 38) u102 102) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1193,(R Z2607 u122 122),Z3787⟩,⟨⟨(R u71 Z367 71),(R (R Z5728 u38 38) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u93 Z1580 93),(R u63 Z2833 63),(R Z4334 u107 107)⟩,⟨⟨Z675,(R Z6808 u28 28),Z675,Z675⟩,(R u100 Z1863 100),(R u121 Z3059 121),Z4983⟩,⟨⟨Z940,(R (R Z7746 u28 28) u52 52),Z940,Z940⟩,Z2325,Z3500,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5497 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1222,Z2656,Z3837⟩,⟨⟨Z440,(R (R (R Z5748 u38 38) u102 102) u124 124),Z440,Z440⟩,Z1640,(R Z2873 u127 127),(R (R Z4535 u38 38) u102 102)⟩,⟨⟨(R u7 Z707 7),Z6895,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1984 7),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5015 u106 106)⟩,⟨Z1046,(R u62 Z2367 62),Z3575,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5275 u106 106) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1112,(R (R Z2453 u107 107) u127 127),Z3663⟩,⟨⟨(R u71 Z322 71),(R Z5625 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1374,(R Z2745 u61 61),Z3881⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5819 u112 112),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,Z1706,Z2927,(R Z4651 u112 112)⟩,⟨⟨Z758,(R (R Z7255 u28 28) u52 52),Z758,Z758⟩,(R (R Z2052 u36 36) u38 38),Z3375,(R (R (R Z5062 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5296 u112 112) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1161 71),(R u121 Z2542 121),Z3737⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5712 u38 38) u102 102) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u62 Z2787 62),(R (R (R Z4145 u38 38) u84 84) u102 102)⟩,⟨⟨Z632,(R Z5864 u124 124),Z632,Z632⟩,(R u100 Z1847 100),(R u62 (R u57 Z2970 57) 62),Z4932⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z7591 u28 28),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z2204,Z3430,(R (R (R Z5143 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5461 u38 38) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1197,(R Z2635 u52 52),Z3805⟩,⟨⟨Z386,(R (R (R Z5733 u38 38) u102 102) u112 112),Z386,Z386⟩,(R u93 Z1590 93),(R u63 Z2840 63),(R (R Z4425 u38 38) u102 102)⟩,⟨⟨Z682,(R (R Z6846 u28 28) u52 52),Z682,Z682⟩,(R Z1893 u38 38),(R (R (R Z3094 u28 28) u44 44) u64 64),Z4987⟩,⟨⟨Z958,(R (R Z7766 u28 28) u52 52),Z958,Z958⟩,Z2339,Z3506,(R (R Z5190 u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z5598 u38 38) u102 102) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,(R Z1229 u84 84),Z2661,Z3859⟩,⟨⟨(R u76 Z477 76),(R Z5764 u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,(R Z1653 u94 94),(R Z2877 u127 127),(R (R Z4541 u38 38) u102 102)⟩,⟨⟨(R u7 Z716 7),Z6900,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1992 7),Z3318,(R Z5026 u107 107)⟩,⟨Z1053,Z2402,Z3613,Z5243⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19099 ok19099)
