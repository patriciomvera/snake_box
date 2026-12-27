import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s38090 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 7674728331454972461094) (lf 90117)) (node (lf 2886000675) (lf 1026937273474383956) (lf 2886000675) (lf 2886000675)) (node (lf 1728707) (lf 125356540198966) (lf 1728707) (lf 1728707)) (node (lf 1008928926440472734) (lf 1103478676869480486) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1155211) (lf 3162479) (lf 1155211) (lf 1155211)) (node (lf 1450121) (lf 918839882200645660) (lf 1450121) (lf 1450121)) (node (lf 15638012101) (lf 981890280339488832) (lf 15638012101) (lf 15638012101)) (node (lf 15638257891) (lf 738665111585325064) (lf 15638257891) (lf 15638257891))) (node (node (lf 1543675923) (lf 12080021511) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605713) (lf 9150503889449974857772) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412365) (lf 9150611997831264501844) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 7453277316283856453644) (lf 2023635) (lf 2023635))) (node (node (lf 32437673631771) (lf 123155503644700) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482905) (lf 8265123228703135580212) (lf 1482905) (lf 1482905)) (node (lf 16577716439) (lf 1103472078054785036) (lf 16577716439) (lf 16577716439)) (node (lf 3178761) (lf 6272613645666841002010) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3440961) (lf 8191264189316566958122) (lf 1597579)) (node (lf 55528894275619) (lf 1026943870544150624) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571876035) (lf 7822320309438543102010) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890896033) (lf 1103509463463952426) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 918813498284261508) (lf 3473785) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452195) (lf 981901273039798300) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 954873080621727816) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755017) (lf 7453367386077380771848) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1220629) (lf 981886979388424203) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 126455380754476) (lf 3557187603) (lf 3557187603)) (node (lf 8265082710607389065360) (lf 14362329174) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800663) (lf 7453178241490100633620) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236565) (lf 918833290231250996) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221098) (lf 12080627764) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12691900407449987498068) (lf 1103489670777962516) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3326223) (lf 7674755346455666966554) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 1044931877553242160) (lf 9463472261)) (node (lf 15369412773) (lf 819754091852234780) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 117660227125306) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 1103503967650562116) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302673) (lf 102258473926667) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 15033171996) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 8412670172889455689804) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425608) (lf 6051198665889813790732) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 954846693886673028) (lf 1026932874555457612) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1387137825643986964) (lf 8043618184630142189620) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916691) (lf 126458870415456) (lf 14295916691) (lf 14295916691)) (node (lf 206716307046488) (lf 104463537471508) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10805829783) (lf 864793393237590074) (lf 10805829783) (lf 10805829783)) (node (lf 7084410014100092207262) (lf 8412580088802280210486) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999920078253867162) (lf 1103469879971020826) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326235) (lf 1044939577892864032) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205138888510980100) (lf 3440987) (lf 936856480538820676) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 954863182198259740) (lf 12282355879) (lf 12282355879)) (node (lf 126458200129730) (lf 109964048269376) (lf 126458200129730) (lf 126458200129730)) (node (lf 125909316706469) (lf 7453115184498247565320) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5435957257) (lf 918828887084204043) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 7822239236948668891180) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 1035940072937799756) (lf 7449747535) (lf 7449747535)) (node (lf 1648378493358686254) (lf 855768600991186956) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 819742003801809042) (lf 15301640199) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819292339) (lf 8265042163909842763828) (lf 12819292339) (lf 12819292339)) (node (lf 117112149942421) (lf 1103469878763061256) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018081) (lf 738672808166719510) (lf 17249018081) (lf 17249018081))) (node (node (lf 10625612834976808796176) (lf 954873082366558280) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197744801) (lf 8486457137089800208438) (lf 141300197744801) (lf 141300197744801)) (node (lf 69825498701855) (lf 1103492970118201376) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309863) (lf 909831589339938852) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 8191264187117543702566) (lf 155659)) (node (lf 11208532131) (lf 116558434123860) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1035927978309894198) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 1103496269055787046) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 1044931881714614408) (lf 1026926274868150300) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15638012041) (lf 125357211287616) (lf 15638012041) (lf 15638012041)) (node (lf 15638257831) (lf 747672310840082440) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422740499) (lf 98964502642699) (lf 3422740499) (lf 3422740499)) (node (lf 1369129474381414416) (lf 8412670155297269645356) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12396576851988690042896) (lf 1117009264277127252) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 1044939576550686732) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 136349643374620) (lf 50031738707987) (lf 50031738707987)) (node (lf 2039961) (lf 9150566944242804670516) (lf 2039961) (lf 2039961)) (node (lf 53332287348821) (lf 1103489670241091596) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 7453223280784909303834) (lf 3293449) (lf 3293449)))) (node (node (node (lf 873787397950750852) (lf 3457347) (lf 104465416519728) (lf 873787397950750852)) (node (lf 10773132750418740527108) (lf 123155503890528) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747322053) (lf 9150485882748046737466) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564941984) (lf 1103496269726875696) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 139275) (lf 3219847) (lf 139275) (lf 139275)) (node (lf 1417261) (lf 116556688949276) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 123158724870216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621361843598311496) (lf 7674755336560062316552) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 46731190509573) (lf 12483387450) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148170915) (lf 6863008549512073887796) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229187940496) (lf 9150593986731289870426) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986667575) (lf 7674566191972782178324) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305635348) (lf 1008905282778824756) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855786745484361882) (lf 7527109351664846848054) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909840411) (lf 1103503964429336596) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 738678305724858400) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 1044942878441013316) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 918833285130780700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181635) (lf 981886981804605498) (lf 13893181635) (lf 13893181635)) (node (lf 1876069) (lf 134703731114058) (lf 1876069) (lf 1876069))) (node (node (lf 1433739) (lf 112159514787868) (lf 1433739) (lf 1433739)) (node (lf 103915728511141) (lf 15301640220) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 8265105227498765598796) (lf 112713566560397) (lf 112713566560397)) (node (lf 15235375275) (lf 855765302456254476) (lf 15235375275) (lf 15235375275))) (node (node (lf 954862087250813060) (lf 14227767307) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 99517816152213) (lf 9150422829054728552500) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569923) (lf 1117015861346893920) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284712) (lf 7453367392674450538516) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12819095707) (lf 963872585039921210) (lf 12819095707) (lf 12819095707)) (node (lf 864796144030826654) (lf 7822320307239519846454) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853205) (lf 1103489671180615706) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 8191237162221244547104) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9731907717) (lf 3318163) (lf 1044942872669519940) (lf 9731907717)) (node (lf 1035927981531652258) (lf 12214255644) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852101) (lf 8486421113790339317824) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003056068993060733092) (lf 666607517547266056) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9731940489) (lf 1026915279751708683) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 7822257251347178405932) (lf 11879702699) (lf 11879702699)) (node (lf 12322920488879407095882) (lf 8412679184486756958292) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 131407076245678) (lf 7453205258689818394636) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 963870386419851410) (lf 16643981323) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12282290327) (lf 8043699249423435006004) (lf 12282290327) (lf 12282290327)) (node (lf 1098995421161226388) (lf 1103478674856214536) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 7453250300183650320406) (lf 3187075) (lf 3187075))) (node (node (lf 123705863905425) (lf 13423018056) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595480224) (lf 8412679167994082541622) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 105784551419033653416149022) (lf 1103509462792863776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 909817290588504100) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 1044926379995103270) (lf 548899)) (node (lf 11476983971) (lf 14362542166) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 7379562422871689527354) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315872) (lf 1103512761730449446) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994520702001000833034) (lf 1008916274136809500) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1044949476249731208) (lf 12885934144) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577847527) (lf 7231916385199915925512) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 981884780365135883) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 8265105209906579554348) (lf 11879686289) (lf 11879686289)) (node (lf 114912858317001) (lf 8412724221582542372950) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007253) (lf 8560199054298754662412) (lf 2007253) (lf 2007253))) (node (node (lf 120407194820755) (lf 954857689203769388) (lf 120407194820755) (lf 120407194820755)) (node (lf 172627285393450) (lf 1008905281033994292) (lf 172627285393450) (lf 172627285393450)) (node (lf 66526963769431) (lf 1103509461450686476) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 7453250302382673575962) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 882802289893998640) (lf 2483101701)) (node (lf 12148056227) (lf 16644243576) (lf 12148056227) (lf 12148056227)) (node (lf 117111478853765) (lf 9150503897146556252218) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 134703329296452) (lf 6913040483) (lf 6913040483))) (node (node (lf 253963) (lf 3408255) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 1117010363385823260) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 9150611991234194735176) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257893) (lf 8781559980984648679432) (lf 15638257893) (lf 15638257893))) (node (node (lf 10182981046450943836164) (lf 12885426187) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 8264961099116549947444) (lf 12282388627) (lf 12282388627)) (node (lf 5704933443) (lf 126458467762266) (lf 5704933443) (lf 5704933443)) (node (lf 16577781975) (lf 738671708655091732) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302559) (lf 1116991673835913268) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 8412553067204515938358) (lf 12953559221) (lf 12953559221)) (node (lf 1558295504352788506) (lf 1103473178237517846) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 7453250305681208459296) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 1044946176975896650) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 1026919677798285340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503843529) (lf 125356808634426) (lf 15503843529) (lf 15503843529)) (node (lf 6778806309) (lf 1103509466014089296) (lf 6778806309) (lf 6778806309))) (node (node (lf 1695919) (lf 119852807454731) (lf 1695919) (lf 1695919)) (node (lf 846773498580123812) (lf 16643981340) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769924) (lf 8412724216084984234060) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15168258218) (lf 666609716570521612) (lf 15168258218) (lf 15168258218))) (node (node (lf 10256777044238822162438) (lf 1026940568519524363) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1499191) (lf 7822284277342989189172) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 1117018060370149476) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007261) (lf 8560199058696801173524) (lf 2007261) (lf 2007261))) (node (node (lf 14966841503) (lf 1116994972370796602) (lf 14966841503) (lf 14966841503)) (node (lf 21475368992) (lf 900819989488533558) (lf 21475368992) (lf 21475368992)) (node (lf 14832804045) (lf 1103503964831989786) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 936836689329520672) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13490069641) (lf 3490145) (lf 1071967769371279434) (lf 13490069641)) (node (lf 1450151) (lf 900822184887795740) (lf 1450151) (lf 1450151)) (node (lf 48933166948361) (lf 8412670166292385923136) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029942616163) (lf 7453178234893030866952) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 10805715081) (lf 94566456066059) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 8265006130714777223212) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 9150566961834990714964) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 855774098549407756) (lf 811059) (lf 811059))) (node (node (lf 10805780631) (lf 100065759117340) (lf 10805780631) (lf 10805780631)) (node (lf 1499317) (lf 918833288486420532) (lf 1499317) (lf 1499317)) (node (lf 48934106587159) (lf 1103496267042521096) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260675) (lf 104463671689238) (lf 3260675) (lf 3260675))) (node (node (lf 1008911880453079192) (lf 1008918476918358092) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 6644342851) (lf 119858981978166) (lf 6644342851) (lf 6644342851)) (node (lf 123710025162959) (lf 134702926430244) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178801) (lf 1044925280483475492) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1044939578563952682) (lf 1335429)) (node (lf 15235113123) (lf 1026940572009267290) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115943859833552900) (lf 8412580091001303466042) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123710025212065) (lf 1103492970789290026) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 112709673787525) (lf 3375481) (lf 112709673787525) (lf 112709673787525)) (node (lf 102815948431523) (lf 13690830876) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175256455500754599946) (lf 9150503904843137646664) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870068535266394278) (lf 909831587460890632) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 900822189384204346) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 9150593961442522431532) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 9150611998930776129622) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147495) (lf 855766402504769556) (lf 8121147495) (lf 8121147495))) (node (node (lf 981871590588432522) (lf 1116987275789402156) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105016045559987) (lf 1026919679543509044) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526426865737) (lf 1103473178103300116) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 104463940124698) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 8560199074089963962416) (lf 4630618117)) (node (lf 12148121765) (lf 918828887084204060) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311429) (lf 8412670162993851039802) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876195) (lf 134705745215592) (lf 1876195) (lf 1876195))) (node (node (lf 647199) (lf 1245195) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 1117012562409111580) (lf 3288703013) (lf 3288703013)) (node (lf 5436448837) (lf 1117002667207360584) (lf 5436448837) (lf 5436448837)) (node (lf 136904835899593) (lf 1044909887320686600) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108257235077) (lf 13422911560) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 7084387492795500675124) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 8486529217773582450784) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 855780696156143636) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 963870386016665654) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405487) (lf 837769594705231926) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066955) (lf 1103489670912180246) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 909831589071503392) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3277145) (lf 1044949475510779984) (lf 188423)) (node (lf 88859811120685952352403462) (lf 837769590141796380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909059) (lf 136351925076026) (lf 15503909059) (lf 15503909059)) (node (lf 57731139018789) (lf 134706147213400) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731789) (lf 229387) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580074636) (lf 98967589650476) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989720716) (lf 125358016593996) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 630829) (lf 7453160222693544607756) (lf 630829) (lf 630829))) (node (node (lf 118208171548823) (lf 119855223881739) (lf 118208171548823) (lf 118208171548823)) (node (lf 1396180759362289702) (lf 9150449850652492824628) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1531272257522515988) (lf 1103458883646619656) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884563640414) (lf 693636811892932630) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 53330676293663) (lf 1026926278358106176) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575601) (lf 9150503894947532996662) (lf 12953575601) (lf 12953575601)) (node (lf 69825498701915) (lf 1103475377931894816) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 7453232293481722200100) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106507) (lf 3359079) (lf 1071984262045827160) (lf 106507)) (node (lf 1450149) (lf 12482723868) (lf 1450149) (lf 1450149)) (node (lf 57729796874249) (lf 117660629778496) (lf 57729796874249) (lf 57729796874249)) (node (lf 13208400242012188368994) (lf 7674566185375712411656) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 14027071633) (lf 954862082686615563) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 109962706092076) (lf 16040452263) (lf 16040452263)) (node (lf 1827023) (lf 123159530176596) (lf 1827023) (lf 1827023)) (node (lf 2007267) (lf 747674509863337996) (lf 2007267) (lf 2007267))) (node (node (lf 10268876937) (lf 112160387203100) (lf 10268876937) (lf 10268876937)) (node (lf 1499289) (lf 9150539922645040398388) (lf 1499289) (lf 1499289)) (node (lf 12618104422856315822162) (lf 1103512759717183496) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3449251) (lf 7674755344256643710998) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 112160387612748) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 123157516910646) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708973774) (lf 1103503965503078436) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309873) (lf 909831589474156582) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 882796792335859750) (lf 155653)) (node (lf 3422871587) (lf 1035944472729141332) (lf 3422871587) (lf 3422871587)) (node (lf 1859779) (lf 9150611981338590085174) (lf 1859779) (lf 1859779)) (node (lf 1004422578034032798) (lf 134702926446630) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1269899) (lf 3244399) (lf 1269899) (lf 1269899)) (node (lf 1908913) (lf 954868679756480540) (lf 1908913) (lf 1908913)) (node (lf 13490495625) (lf 8412724209487914467392) (lf 13490495625) (lf 13490495625)) (node (lf 135805726957799) (lf 7231871349203642138632) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1812111379) (lf 12080021515) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 918828890439909420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750412361) (lf 126458065109076) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023603) (lf 792710506137124876) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 125354526933020) (lf 50031738724379) (lf 50031738724379)) (node (lf 2039989) (lf 8412697181293080428596) (lf 2039989) (lf 2039989)) (node (lf 14967038103) (lf 1103473177566429196) (lf 14967038103) (lf 14967038103)) (node (lf 3211529) (lf 855771900465643546) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3506497) (lf 8560199070791429079082) (lf 1335443)) (node (lf 29140078338053) (lf 1035951069798908000) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289283) (lf 8265042167208377647162) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345375905) (lf 134702926528560) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550791339) (lf 1008922871206674460) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 117661166649416) (lf 14698520779) (lf 14698520779)) (node (lf 66527500738633) (lf 7674728314962298044424) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29139004465171) (lf 1026922976333217803) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 136350985551916) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 1117010363788755030) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 693635712381304852) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236557) (lf 954862087250280500) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221082) (lf 1116991672091082804) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12691900403601495457864) (lf 1103492969312894996) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3178773) (lf 909811793030365210) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 1071953475720118320) (lf 10000343173)) (node (lf 15369281669) (lf 837768490630152220) (lf 15369281669) (lf 15369281669)) (node (lf 8412670170696942895236) (lf 8412697184591615311930) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 1103509465208782916) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433745) (lf 102263909990428) (lf 1433745) (lf 1433745)) (node (lf 103915460059301) (lf 1117015860944044060) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301387) (lf 116561923440716) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040878283) (lf 6124985642184786214924) (lf 16040878283) (lf 16040878283))) (node (node (lf 954862087250813074) (lf 13690830859) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 169328347742228) (lf 8264979113515059462196) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698602707) (lf 1035951068054077536) (lf 14698602707) (lf 14698602707)) (node (lf 17249018103) (lf 999903580813770772) (lf 17249018103) (lf 17249018103))) (node (node (lf 12819112095) (lf 900822190256619578) (lf 12819112095) (lf 12819112095)) (node (lf 864796144299327662) (lf 105565330604086) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 999920078253801626) (lf 1103472078994309146) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375389) (lf 7453367399271520305184) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205138888510980100) (lf 3490139) (lf 8191291225207982391364) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 981884780365135900) (lf 15503581351) (lf 15503581351)) (node (lf 126458200178888) (lf 7822338327135587500096) (lf 126458200178888) (lf 126458200178888)) (node (lf 128108474179749) (lf 630578720528236552) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288604689) (lf 918828891312324652) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 8264961094718503436332) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 136353133035596) (lf 6375989323) (lf 6375989323)) (node (lf 13503584176538181550126) (lf 7453178237092054122508) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 963857191877664914) (lf 15301640203) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819292327) (lf 8412616116499787612212) (lf 12819292327) (lf 12819292327)) (node (lf 121510330671253) (lf 1103472077786349576) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248821441) (lf 7453232285785140805654) (lf 17248821441) (lf 17248821441))) (node (node (lf 10625756950164884652048) (lf 963880281621315656) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115557105825) (lf 116560447045686) (lf 106115557105825) (lf 106115557105825)) (node (lf 69825364451415) (lf 1103496268653133856) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326247) (lf 104464611213348) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 8560199068592405823526) (lf 286731)) (node (lf 11476967587) (lf 981902376712224854) (lf 11476967587) (lf 11476967587)) (node (lf 46734412128323) (lf 136351656640566) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332689952801) (lf 134701315194918) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 12885426204) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 9150611986836148224064) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911075) (lf 7453250292487068925960) (lf 16040911075) (lf 16040911075))) (node (node (lf 5570224147) (lf 837769590141796363) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 116559775957036) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292496) (lf 8412697199984778100822) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1108019663920054450) (lf 7453367388276404027404) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85231410240267290920763402) (lf 10201579548) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1116998272919437464) (lf 981883683269722164) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 48934106603593) (lf 1103496267310956556) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 6272640667264605274138) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1044939578966605872) (lf 1089541)) (node (lf 10773348923200854310916) (lf 15302066276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840344261) (lf 7822338323837052616762) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564843680) (lf 134701986283568) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 1008923970718318620) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1008916276150272072) (lf 1679437) (lf 1679437)) (node (lf 1621361843598295112) (lf 909801897425715208) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 46732801187861) (lf 1116994971498381370) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 7084369478396991160372) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 125358956118106) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 720657310145576980) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279039888305635340) (lf 1026919681288339508) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559227) (lf 7822257256844736544822) (lf 12953559227) (lf 12953559227)) (node (lf 1558297154224275530) (lf 1103509461987557396) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326229) (lf 8191093047033168429088) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 936859785918808138) (lf 11074117765)) (node (lf 1368103) (lf 954862082686615580) (lf 1368103) (lf 1368103)) (node (lf 14430052547) (lf 8412724206189379584058) (lf 14430052547) (lf 14430052547)) (node (lf 7047258211) (lf 1103509465611436106) (lf 7047258211) (lf 7047258211))) (node (node (lf 1695883) (lf 116553869918215) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 1117018059967332380) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 117661435084876) (lf 121509793849485) (lf 121509793849485)) (node (lf 15973761226) (lf 7231790286609372577804) (lf 15973761226) (lf 15973761226))) (node (node (lf 1237015) (lf 116556688949259) (lf 1237015) (lf 1237015)) (node (lf 12685058197) (lf 837768495193604148) (lf 12685058197) (lf 12685058197)) (node (lf 14698569875) (lf 126459138850916) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 882786896731209748) (lf 2105589) (lf 2105589))) (node (node (lf 14966579355) (lf 1008908581313708090) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 8265042165009354391606) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832853197) (lf 1103492969715548186) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 7674755349754201849888) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10268778629) (lf 3342687) (lf 936859779073704010) (lf 10268778629)) (node (lf 11879637157) (lf 1116992771199516700) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874309) (lf 112163071557696) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099004218327990436) (lf 7453160220494521352200) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10805715085) (lf 1026915282369413164) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 102266124582956) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 117661971955796) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 720652912099065868) (lf 974947) (lf 974947))) (node (node (lf 88520954929301) (lf 16644137080) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841255) (lf 8265060178308352278580) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 134702926200840) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 7453277321781414592534) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454617) (lf 1117002668952191048) (lf 123708011454617) (lf 123708011454617)) (node (lf 1597507) (lf 117659958689846) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 1103473179177041956) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260715) (lf 8191264186018032074788) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 7453277332776530870314) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1117010365533585494) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 7527136375461634375738) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 1103478677137915946) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 81000834017446539126980612) (lf 3473779) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994520700901422022666) (lf 1026930672914726940) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1663051) (lf 1116998269160849472) (lf 1663051) (lf 1663051)) (node (lf 135805726941351) (lf 7453277314084833198088) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161191059) (lf 1026920777309929483) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 117659287601196) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573325) (lf 123159664394326) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007221) (lf 999876089399148556) (lf 2007221) (lf 2007221))) (node (node (lf 120409073901723) (lf 1008900884732313644) (lf 120409073901723) (lf 120409073901723)) (node (lf 172627285393434) (lf 8486529193584326639668) (lf 172627285393434) (lf 172627285393434)) (node (lf 66526426882121) (lf 1103512759985618956) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 7453277323980437848090) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 7674755358550294872112) (lf 4630585349)) (node (lf 15369281699) (lf 1245310) (lf 15369281699) (lf 15369281699)) (node (lf 125907571875973) (lf 7896161328929044070458) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778806339) (lf 134704134602832) (lf 6778806339) (lf 6778806339))) (node (node (lf 385035) (lf 3441023) (lf 385035) (lf 385035)) (node (lf 3020251173) (lf 1008926169741606940) (lf 3020251173) (lf 3020251173)) (node (lf 5167996997) (lf 126457259802696) (lf 5167996997) (lf 5167996997)) (node (lf 136904835915977) (lf 936823495189987336) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10182981059645083369476) (lf 12886040640) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824099) (lf 100067638165556) (lf 12550824099) (lf 12550824099)) (node (lf 5704933395) (lf 136354072559706) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 7453232284685629177876) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846491) (lf 98966248079412) (lf 2214846491) (lf 2214846491)) (node (lf 12953559213) (lf 8486340043499488362550) (lf 12953559213) (lf 12953559213)) (node (lf 122610379350219) (lf 1103475377260806166) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277079) (lf 765699903489130528) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 1071967774740168778) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 12080021532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503909065) (lf 9150611983537613340730) (lf 15503909065) (lf 15503909065)) (node (lf 55531981545509) (lf 1103512764549021776) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 927837191354318986) (lf 123151744991239) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 792728653582860428) (lf 1032220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 936861435992506508) (lf 123158993305676) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 130857051963562) (lf 8191020978444014092300) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10256777044239291965446) (lf 1026940571136852058) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 30239992635415) (lf 8043645206227906461748) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369429) (lf 136354877866086) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007229) (lf 8191291198819703324692) (lf 2007229) (lf 2007229))) (node (node (lf 8191210140627843104918) (lf 954868684320047168) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926222913568) (lf 7822338321638029361206) (lf 175926222913568) (lf 175926222913568)) (node (lf 1826911) (lf 1103509462390210586) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 999887084515426336) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13490135177) (lf 3514795) (lf 999913472794493008) (lf 13490135177)) (node (lf 15637815463) (lf 918836583665713180) (lf 15637815463) (lf 15637815463)) (node (lf 57729259970569) (lf 116561118134336) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273482279) (lf 693629115311538184) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 11879456905) (lf 819754091852234763) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 105564659515436) (lf 12819226795) (lf 12819226795)) (node (lf 1695947) (lf 981901275455766612) (lf 1695947) (lf 1695947)) (node (lf 679987) (lf 7453223273088327909388) (lf 679987) (lf 679987))) (node (node (lf 10268893321) (lf 102264782405660) (lf 10268893321) (lf 10268893321)) (node (lf 12282405017) (lf 8043735278220454035508) (lf 12282405017) (lf 12282405017)) (node (lf 65427317923927) (lf 134699301928968) (lf 65427317923927) (lf 65427317923927)) (node (lf 3293443) (lf 1044939577221775382) (lf 3293443) (lf 3293443))) (node (node (lf 1008911880453079184) (lf 1026932875427872844) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6644392003) (lf 9150566945342316298294) (lf 6644392003) (lf 6644392003)) (node (lf 123710025162911) (lf 1103489671851704356) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211569) (lf 7453250308979743342630) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 7453367404769078444074) (lf 1597573)) (node (lf 8338730055520019054755) (lf 14630977626) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115943860034904068) (lf 105565599039546) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 141302345490641) (lf 1103496269324222506) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234467) (lf 1117004865827602460) (lf 11611234467) (lf 11611234467)) (node (lf 120410416455883) (lf 8265096218100487585864) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 104462732165128) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 918836583665713163) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 1008900882987483180) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 1026938371241181270) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147479) (lf 675621313871790100) (lf 8121147479) (lf 8121147479))) (node (node (lf 981886983952621706) (lf 94568201568300) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015911276699) (lf 126455917625396) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769417) (lf 1103475377126588436) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 999903581216423962) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 8781560002974881234992) (lf 2483200005)) (node (lf 11611185285) (lf 954857684640038940) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182341) (lf 116560715481146) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 134706147868782) (lf 15369789635) (lf 15369789635))) (node (node (lf 647215) (lf 10201579531) (lf 647215) (lf 647215)) (node (lf 3288702989) (lf 119855223881756) (lf 3288702989) (lf 3288702989)) (node (lf 44535388872717) (lf 7896161338824648720460) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016101) (lf 5534689831825006821388) (lf 16712016101) (lf 16712016101))) (node (node (lf 117110136316053) (lf 109959619084299) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 7379535397975390371892) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 125359358771296) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264484952) (lf 7453277320681902964756) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6375596059) (lf 981884784526180406) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405471) (lf 7527136373262611120182) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245066907) (lf 1103496267982045206) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 936853186835775520) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3342681) (lf 122058542137432) (lf 319495)) (node (lf 11745419427) (lf 864791188308672540) (lf 11745419427) (lf 11745419427)) (node (lf 15503909071) (lf 12483280954) (lf 15503909071) (lf 15503909071)) (node (lf 6778560549) (lf 1103509466953613406) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288473613) (lf 810742494416699403) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 9150395803058917769260) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 9150611993433217990732) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 675616915825278988) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 1026943867054456843) (lf 118209782161559) (lf 118209782161559)) (node (lf 1396180759362289686) (lf 864790092957876276) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1531270608053633044) (lf 1103463281693196296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 210015244697710) (lf 7453205264187376533526) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 35736342732817) (lf 12886147136) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953575585) (lf 8043735279319965663286) (lf 12953575585) (lf 12953575585)) (node (lf 53332690001999) (lf 1103478676466827296) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211559) (lf 7453250307880231714852) (lf 3211559) (lf 3211559)))) (node (node (node (lf 221195) (lf 3457383) (lf 221195) (lf 221195)) (node (lf 15637815461) (lf 1116994970222805020) (lf 15637815461) (lf 15637815461)) (node (lf 57730333745161) (lf 8412697187890150195264) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214782563847118798886) (lf 720650713075810312) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027202705) (lf 963869282075574283) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 9150485875051465343020) (lf 16040583343) (lf 16040583343)) (node (lf 1958095) (lf 9150593983432754987092) (lf 1958095) (lf 1958095)) (node (lf 2007251) (lf 7453250294686092181516) (lf 2007251) (lf 2007251))) (node (node (lf 10805780617) (lf 116558433779740) (lf 10805780617) (lf 10805780617)) (node (lf 2039991) (lf 954862085505450036) (lf 2039991) (lf 2039991)) (node (lf 12618104419557713788950) (lf 1103463281961631756) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3514795) (lf 909809594007109654) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 963886878691082324) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 9150593966940080570422) (lf 14161584323) (lf 14161584323)) (node (lf 8265145767599913156766) (lf 1103509463061299236) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326257) (lf 104464745431078) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 7674755353052736733222) (lf 286725)) (node (lf 6644097059) (lf 14228324436) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 1026920779055136822) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 1103489671985922086) (lf 1843297) (lf 1843297))) (node (node (lf 1400971) (lf 3285391) (lf 1400971) (lf 1400971)) (node (lf 15637815433) (lf 981890277923356700) (lf 15637815433) (lf 15637815433)) (node (lf 15638077641) (lf 123158187999296) (lf 15638077641) (lf 15638077641)) (node (lf 16040927463) (lf 7453232278088559411208) (lf 16040927463) (lf 16040927463))) (node (node (lf 5570207763) (lf 12080734260) (lf 5570207763) (lf 5570207763)) (node (lf 1369121227842879504) (lf 7896161321232462676012) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750395977) (lf 136353669906516) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 909831587729326092) (lf 1859795) (lf 1859795))) (node (node (lf 32437673615379) (lf 126454038577180) (lf 32437673615379) (lf 32437673615379)) (node (lf 1581209) (lf 8486484157588052852788) (lf 1581209) (lf 1581209)) (node (lf 135804653068439) (lf 1103475376589717516) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227913) (lf 7453205266386399789082) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3522881) (lf 8781559999676346351658) (lf 1597587)) (node (lf 55528894341157) (lf 15033630816) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 8412616119798322495546) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564942032) (lf 1103489672657010736) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 918828891648401546) (lf 3539321) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12550758563) (lf 14227767324) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 119860189937736) (lf 14698537163) (lf 14698537163)) (node (lf 1621353597059760200) (lf 882780299661443080) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46732801122323) (lf 1026922978950807610) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 11543756844) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322190992) (lf 8412724223781565628506) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 855771900062990356) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 963869286505037876) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844155546) (lf 7084387493895012302902) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1794139) (lf 1103496267847827476) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 8560199061995336056858) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 909834889619652676) (lf 11074084997)) (node (lf 99517413499013) (lf 864790088797028380) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 119859250413626) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859779) (lf 1103512763743715396) (lf 1859779) (lf 1859779))) (node (node (lf 1695889) (lf 109960491499548) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 123153758814236) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 9150539935839179931724) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040878251) (lf 6272559594774731063308) (lf 16040878251) (lf 16040878251))) (node (node (lf 7822230218758660702340) (lf 112158642372619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058227) (lf 8412553066105004310580) (lf 12685058227) (lf 12685058227)) (node (lf 14430134467) (lf 136354475212896) (lf 14430134467) (lf 14430134467)) (node (lf 16712130793) (lf 1044939577087557652) (lf 16712130793) (lf 16712130793))) (node (node (lf 14966595743) (lf 918836588766134330) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299327646) (lf 9150449851752004452406) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 990912328639266970) (lf 1103478676064174106) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391773) (lf 7674728328156437577760) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188989884648439812) (lf 3539291) (lf 8560226106682844512324) (lf 1188989884648439812)) (node (lf 15503646887) (lf 1008906378532012060) (lf 15503646887) (lf 15503646887)) (node (lf 126458200178882) (lf 8265060184905422045248) (lf 126458200178882) (lf 126458200178882)) (node (lf 1099005867797004484) (lf 855765302187819016) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 5436088337) (lf 963864884028997643) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 100067101294636) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 13691240524) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 693631314334793740) (lf 16040911055) (lf 16040911055))) (node (node (lf 963870386017198226) (lf 125352782102539) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819292311) (lf 109963242962996) (lf 12819292311) (lf 12819292311)) (node (lf 1098999269653364932) (lf 1103473177297993736) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303889002688) (lf 747680007421476886) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10625756967207516225552) (lf 981894680130830408) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953460897) (lf 9150539923744552026166) (lf 12953460897) (lf 12953460897)) (node (lf 69825364451407) (lf 134700912541728) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 1044939578161299492) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3473719) (lf 8781559997477323096102) (lf 286739)) (node (lf 12013838499) (lf 1008923974476496982) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 12214845494) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 1103503965637296166) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 42334217805837) (lf 3359091) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 1116998268757737500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 126456722931776) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143526567) (lf 765686709349597192) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10134659219) (lf 918834384642424843) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 9150539918246993887276) (lf 12953460911) (lf 12953460911)) (node (lf 12396644407632502259728) (lf 119861129461846) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 7674755338759085572108) (lf 2040053) (lf 2040053))) (node (node (lf 85232590831888008332066826) (lf 900814493675225132) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 123157382692916) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 134699570364428) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 7453232287984164061210) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3227973) (lf 7453367408067613327408) (lf 872488965)) (node (lf 10773348927598900822020) (lf 125354527146084) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713432342661) (lf 8265060181606887161914) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214430625952) (lf 1103509463866605616) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 385041) (lf 3359103) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 1026938369496236060) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 8486529204579442917448) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835916005) (lf 8191264170624869285896) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801122309) (lf 102263037575179) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 7822239241346715402292) (lf 12550856883) (lf 12550856883)) (node (lf 5839167571) (lf 9150612001129799385178) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 8191075026037589147668) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279038238836817932) (lf 1035926880543096884) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107381) (lf 8043618185729653817398) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154224275482) (lf 1103512760522489876) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 7453232291282698944544) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 111063425810506) (lf 13221601413)) (node (lf 56628540137507) (lf 981883680853491740) (lf 56628540137507) (lf 56628540137507)) (node (lf 15503794371) (lf 123157785346106) (lf 15503794371) (lf 15503794371)) (node (lf 57731139264549) (lf 134704133767248) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1433759) (lf 116557561364508) (lf 1433759) (lf 1433759)) (node (lf 103915728511117) (lf 15435874332) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 9150548943038434689100) (lf 121510062301381) (lf 121510062301381)) (node (lf 15973761194) (lf 7453151215494289850380) (lf 15973761194) (lf 15973761194))) (node (node (lf 10256632915856606773254) (lf 14362001419) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148056213) (lf 7379562419573154644020) (lf 12148056213) (lf 12148056213)) (node (lf 8043744303020015894674) (lf 136354743648356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105565) (lf 7674755343157132083220) (lf 2105565) (lf 2105565))) (node (node (lf 12819095703) (lf 1026922979823222842) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 109963377180726) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1103496268250480666) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 909815091565248544) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13490004101) (lf 3408225) (lf 8560226109981379395658) (lf 13490004101)) (node (lf 1368229) (lf 100064014286876) (lf 1368229) (lf 1368229)) (node (lf 44535120437257) (lf 9150503900445091135552) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099005867796758692) (lf 675614716802023432) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 11879456909) (lf 11543085063) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 837764097147093036) (lf 12819243183) (lf 12819243183)) (node (lf 1712335) (lf 9150548947436481200212) (lf 1712335) (lf 1712335)) (node (lf 974931) (lf 8191075021639542636556) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 1032203) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 112162266251316) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653250196) (lf 1103489669972656136) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227907) (lf 792716003695263766) (lf 3227907) (lf 3227907))) (node (node (lf 864779649745617040) (lf 954875281389813836) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5033730115) (lf 9150548930943806783542) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 1103475378200330276) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 8560199067492894195748) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 909831589742592042) (lf 1138821)) (node (lf 15235080355) (lf 117657945751638) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 7822284280641524072506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401054597152) (lf 134702926479402) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 81000834017453136398098442) (lf 3539315) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10994520702000933650442) (lf 13422362652) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175202411205714526218) (lf 8412634141893413404744) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911015) (lf 7674638242969750470664) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403111059) (lf 12214255623) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 119858310889516) (lf 12953460881) (lf 12953460881)) (node (lf 123709085573321) (lf 9150593984532266614870) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 1044912086343942156) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 1026915283241828396) (lf 120409073868947) (lf 120409073868947)) (node (lf 172627285327898) (lf 125356405981236) (lf 172627285327898) (lf 172627285327898)) (node (lf 53332287332425) (lf 1103469879568367636) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326221) (lf 882809990904578074) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 909823887658270768) (lf 1409392645)) (node (lf 99517413499043) (lf 136349643423864) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 8043735281518988918842) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024067) (lf 16443228248) (lf 6913024067) (lf 6913024067))) (node (node (lf 647179) (lf 3506559) (lf 647179) (lf 647179)) (node (lf 3020251149) (lf 1026940568519524380) (lf 3020251149) (lf 3020251149)) (node (lf 42336231399437) (lf 136352864600136) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016103) (lf 8191291192222633558024) (lf 16712016103) (lf 16712016103))) (node (node (lf 117108257235091) (lf 13422362631) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 9150404814656219037748) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 14630764634) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 7453250299084138692628) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846487) (lf 900819991233364022) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 102266795671606) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350171) (lf 1103478675795738646) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293463) (lf 7453277327278972731424) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7231862348606289805445) (lf 3178841) (lf 114361960693840) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 1116991671687872540) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430101699) (lf 1026922978078392378) (lf 14430101699) (lf 14430101699)) (node (lf 7047258181) (lf 134705073340504) (lf 7047258181) (lf 7047258181))) (node (node (lf 1187857) (lf 125351036682251) (lf 1187857) (lf 1187857)) (node (lf 846773498580123788) (lf 136347898544156) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989769868) (lf 9150593979034708475980) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 827469) (lf 8559955859918876213260) (lf 827469) (lf 827469))) (node (node (lf 84023517546408279781031942) (lf 14630469643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424633159703) (lf 8265006135112823734324) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 15436071014) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 6272586621870053474326) (lf 1810621) (lf 1810621))) (node (node (lf 1318945) (lf 963875883574804544) (lf 1318945) (lf 1318945)) (node (lf 175926222913568) (lf 8265060179407863906358) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690034775) (lf 1103472079396962336) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 1044923081460219936) (lf 3195173) (lf 3195173)))) (node (node (node (lf 900803498022609028) (lf 3539297) (lf 1044949469739286608) (lf 900803498022609028)) (node (lf 1368201) (lf 954865381221548060) (lf 1368201) (lf 1368201)) (node (lf 57730333810761) (lf 9150539929242110165056) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616103) (lf 7231844327605877866504) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14026940553) (lf 837768490630152203) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 9150449846254446313516) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 8412724220483030745172) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 738667310608580620) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88520954912905) (lf 105563317338140) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581239) (lf 8265096207105371308084) (lf 1581239) (lf 1581239)) (node (lf 52232775720983) (lf 1103503963624030216) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163))) (node (node (lf 8265006124671624741008) (lf 13691453516) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11880144581317376901187) (lf 981884782781349942) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 122610245099727) (lf 1103496268921569316) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244337) (lf 765703202024013862) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 7674755355251759988778) (lf 1204363)) (node (lf 1351717) (lf 1117012564556841050) (lf 1351717) (lf 1351717)) (node (lf 112713432342723) (lf 9150449853951027707962) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025113761) (lf 134701583630378) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552835717) (lf 3424633) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550774955) (lf 112158642372636) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 8412670170690432434248) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755045) (lf 1044939576282251272) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161240211) (lf 918836587893719098) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 125355869110316) (lf 3959857203) (lf 3959857203)) (node (lf 123709085524113) (lf 126458199326806) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147447) (lf 5903651739295679725588) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983751221386) (lf 837768496938434612) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911211163) (lf 1035926878798266420) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297584173128) (lf 1103478675661520916) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3260687) (lf 1044939577490210842) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 936845485422542896) (lf 4630683653)) (node (lf 15369347237) (lf 11543085084) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167502018) (lf 9150539925943575281722) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 1103496271069052996) (lf 15369789603) (lf 15369789603))) (node (node (lf 81605370723245044590002182) (lf 100059182235655) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1026943867054456860) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448781) (lf 8043735291414593568844) (lf 5436448781) (lf 5436448781)) (node (lf 15638241481) (lf 5682263784414951669772) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136283269) (lf 981896874993221643) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347856932) (lf 7527109350565335220276) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698586323) (lf 9150612004428334268512) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161192) (lf 792714904183635988) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6375596055) (lf 12215058486) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309487) (lf 7822284278442500816950) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245001371) (lf 1103503964563554326) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 104464342777888) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122313) (lf 3359067) (lf 127556100358232) (lf 1122313)) (node (lf 12282290339) (lf 900819985864507420) (lf 12282290339) (lf 12282290339)) (node (lf 117661570236610) (lf 1116994970625966138) (lf 117661570236610) (lf 117661570236610)) (node (lf 13134550210374361710628) (lf 1103512766159634536) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 2214731785) (lf 819749693805658123) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 6863008545114027376684) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1026932873683042380) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291535) (lf 6051225687487578062860) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 118209782145171) (lf 15033171979) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512780695877238806) (lf 7822320306140008218676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1531272257522401300) (lf 1103464381204840456) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 210015244697694) (lf 720658409657204758) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 53330676293661) (lf 1116998270905679936) (lf 53330676293661) (lf 53330676293661)) (node (lf 17248559295) (lf 8265096208204882935862) (lf 17248559295) (lf 17248559295)) (node (lf 69825498701911) (lf 134702926397472) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227943) (lf 7453277329477995986980) (lf 3227943) (lf 3227943)))) (node (node (node (lf 352267) (lf 3309929) (lf 352267) (lf 352267)) (node (lf 1351817) (lf 102263037575196) (lf 1351817) (lf 1351817)) (node (lf 12101532535098593321028) (lf 119859653066816) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 13208400238713586335782) (lf 8191075019440519381000) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 7674638256168252833928) (lf 981883680853491723) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 7822338316140471222316) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 1008922873220038740) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 765688908372852748) (lf 2007219) (lf 2007219))) (node (node (lf 720660063086346376) (lf 117657945423900) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711606425) (lf 117659824472116) (lf 16711606425) (lf 16711606425)) (node (lf 14967038163) (lf 1103466580496564236) (lf 14967038163) (lf 14967038163)) (node (lf 3547567) (lf 936831191771381782) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 981901277200597076) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1008906380545622070) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708973726) (lf 1103512761596231716) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3375413) (lf 1044939578295517222) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 909818390100131878) (lf 548869)) (node (lf 6644129827) (lf 1117009266021957716) (lf 6644129827) (lf 6644129827)) (node (lf 15235375299) (lf 126456051843126) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 1103492970520854566) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1663115) (lf 3309935) (lf 1663115) (lf 1663115)) (node (lf 1908873) (lf 1008911876090232860) (lf 1908873) (lf 1908873)) (node (lf 14027399305) (lf 9150593972437638709312) (lf 14027399305) (lf 14027399305)) (node (lf 16577798375) (lf 7674593206973476683784) (lf 16577798375) (lf 16577798375))) (node (node (lf 1812127763) (lf 1116991671687872519) (lf 1812127763) (lf 1812127763)) (node (lf 1369129474381430800) (lf 8265096202707324796972) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 101553310987325458780586000) (lf 14228111444) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 104463000600588) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 1245212) (lf 50031738740763) (lf 50031738740763)) (node (lf 2040001) (lf 119858847760436) (lf 2040001) (lf 2040001)) (node (lf 1108007568553951382) (lf 1103478675124649996) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260681) (lf 720660608680460314) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3547567) (lf 909831590145245232) (lf 1597603)) (node (lf 55528894275589) (lf 1117015863091724384) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377182403) (lf 109963645616186) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714698912) (lf 1103492971191943216) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 918828891447050372) (lf 3187075) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6862972516324592599178) (lf 1117009263874179100) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 8412724213885960978504) (lf 14698504387) (lf 14698504387)) (node (lf 13282196222757368004680) (lf 8560172030501967134728) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 29139004465157) (lf 12482723851) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550840499) (lf 1116987274044571692) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322158224) (lf 123159932829786) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 7453205263087864905748) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 981883685014552628) (lf 18143888187405) (lf 18143888187405)) (node (lf 846779546229620890) (lf 7379535399074901999670) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 52232909905947) (lf 134700107235348) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227925) (lf 7453223284083444187168) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 107764890927172) (lf 13221568645)) (node (lf 125905692565637) (lf 900818886352863260) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 9150566947541339553850) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859747) (lf 1103496271471706186) (lf 1859747) (lf 1859747))) (node (node (lf 1302667) (lf 112155286536203) (lf 1302667) (lf 1302667)) (node (lf 103915460059277) (lf 1035953265466703900) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849541) (lf 954875279644983372) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040681643) (lf 6493920523659648335884) (lf 16040681643) (lf 16040681643))) (node (node (lf 954862087049461892) (lf 14227767303) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170901) (lf 102266661453876) (lf 12148170901) (lf 12148170901)) (node (lf 14430134419) (lf 15033417824) (lf 14430134419) (lf 14430134419)) (node (lf 17249018089) (lf 1071961174851829780) (lf 17249018089) (lf 17249018089))) (node (node (lf 10671579287) (lf 954865385785163834) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299262110) (lf 864791192469504054) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101305051) (lf 134702926348314) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 882793493800976416) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188989885118226438) (lf 3211615) (lf 999906875724726340) (lf 1188989885118226438)) (node (lf 127005875298467) (lf 1026920777309929500) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 8412634137495366893632) (lf 1646665) (lf 1646665)) (node (lf 1099005867797004452) (lf 7453151213295266594824) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 5436219409) (lf 981879282806915083) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 819749698637578284) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 1117004866230616140) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 855771899526119436) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386419859607) (lf 15435874315) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16577454263) (lf 9150485879449511854132) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269653364884) (lf 1103475376321282056) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162371) (lf 8560036930209727168534) (lf 3162371) (lf 3162371))) (node (node (lf 123705863954585) (lf 1008916277895102536) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197630113) (lf 954863185017077814) (lf 141300197630113) (lf 141300197630113)) (node (lf 69825364451359) (lf 1103503965234642976) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195179) (lf 7674755351953225105444) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 936839987864404006) (lf 548883)) (node (lf 15235063971) (lf 1026938372986011734) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 1116992771602710582) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 1103509463195516966) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994466657705893576714) (lf 105561572507676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128106595131529) (lf 136352327729216) (lf 128106595131529) (lf 128106595131529)) (node (lf 15504007335) (lf 855780695350837256) (lf 15504007335) (lf 15504007335))) (node (node (lf 10403094675) (lf 954863182198259723) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 954857687458938924) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632368042000) (lf 9150566962934502342742) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007269) (lf 909804096448970764) (lf 2007269) (lf 2007269))) (node (node (lf 85232590957989897410068490) (lf 918828892184739884) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 9150593965840568942644) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287348809) (lf 1103503963892465676) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 6494019610548032061466) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 7674728336952530599984) (lf 1409359877)) (node (lf 11611185315) (lf 15436284006) (lf 11611185315) (lf 11611185315)) (node (lf 125908377215173) (lf 112162668904506) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 1103512762401538096) (lf 1859683) (lf 1859683))) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 14362001436) (lf 3288703019) (lf 3288703019)) (node (lf 5436448843) (lf 125357748158536) (lf 5436448843) (lf 5436448843)) (node (lf 128108608659657) (lf 8560199052099731406856) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10182836931262867980292) (lf 918839886428602432) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388643) (lf 8043600170231632674868) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 1026940570264436826) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 7453223277486374420500) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279039888305586188) (lf 12080840756) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685107373) (lf 8264979114614571089974) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224209946) (lf 1103472078725873686) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 8191102054232423186464) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 999910180702109770) (lf 11074183301)) (node (lf 56628540203047) (lf 1008905279020367900) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430101705) (lf 9150593969139103825978) (lf 14430101705) (lf 14430101705)) (node (lf 6778806341) (lf 1103503968455868496) (lf 6778806341) (lf 6778806341))) (node (node (lf 1695903) (lf 119852807454727) (lf 1695903) (lf 1695903)) (node (lf 103915460010125) (lf 126452293746716) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 119860458373196) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973564586) (lf 7674512144379207122956) (lf 15973564586) (lf 15973564586))) (node (node (lf 10256777031044682629126) (lf 117656200593419) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 7527136372163099492404) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 15301853284) (lf 1744981) (lf 1744981)) (node (lf 2105533) (lf 909808494495481876) (lf 2105533) (lf 2105533))) (node (node (lf 14966579351) (lf 12483493946) (lf 14966579351) (lf 14966579351)) (node (lf 21475369008) (lf 9150485880549023481910) (lf 21475369008) (lf 21475369008)) (node (lf 15101305037) (lf 134700509888538) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 8560199065293870940192) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10268844169) (lf 3440993) (lf 1044946171204403274) (lf 10268844169)) (node (lf 15637733541) (lf 864793387331960860) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745221) (lf 8043735284817523802176) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 6272586614173472079880) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 11543085067) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 7822284272944942678060) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 119860995244116) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 6272631652368769122316) (lf 974899) (lf 974899))) (node (node (lf 88520954929289) (lf 98966247473180) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 9150503893848021368884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 1103492968507588616) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 909831588400414742) (lf 3252619) (lf 3252619))) (node (node (lf 1008894837821472912) (lf 963882480644571212) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5570601027) (lf 963870384271835190) (lf 5570601027) (lf 5570601027)) (node (lf 123710025195679) (lf 1103478676735262756) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326251) (lf 999889283538681892) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 104465013866538) (lf 1204357)) (node (lf 12013887651) (lf 1008926173499752538) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 8043645209526441345082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212113) (lf 1103489672254357546) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745468587) (lf 109959619084316) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500821782538) (lf 112163608428616) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16577781927) (lf 792708307113869320) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 12214255627) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 123156845821996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556937) (lf 125358687682646) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523817079) (lf 1071933684510818316) (lf 8523817079) (lf 8523817079))) (node (node (lf 837756402512576650) (lf 11543969836) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1414162721943142426) (lf 9150611980239078457396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769429) (lf 1103472078591655956) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 909831588668850202) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 8191264192615101841456) (lf 2483134469)) (node (lf 125905692565667) (lf 819749693805658140) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 8265096210403906191418) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 134705074126942) (lf 15504023779) (lf 15504023779))) (node (node (lf 385055) (lf 3539327) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 14630469660) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996941) (lf 13422805064) (lf 5167996941) (lf 5167996941)) (node (lf 15638257865) (lf 8560226073697495678984) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283283) (lf 13422362635) (lf 117110136283283) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 819754096684089396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839151171) (lf 1117012562812010586) (lf 5839151171) (lf 5839151171)) (node (lf 1117028512710705334) (lf 765693306419363860) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375612447) (lf 954863186761908278) (lf 6375612447) (lf 6375612447)) (node (lf 864795044787683500) (lf 9150422830154240180278) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 121510733373595) (lf 134702926315542) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 792721501253402656) (lf 3326231) (lf 3326231)))) (node (node (node (lf 73735) (lf 3227993) (lf 999913479236993104) (lf 73735)) (node (lf 10847144912193109417990) (lf 98964502642716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503843523) (lf 126456320278586) (lf 15503843523) (lf 15503843523)) (node (lf 7047258149) (lf 134705744511064) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140957193) (lf 125353654517788) (lf 1140957193) (lf 1140957193)) (node (lf 846771849111306380) (lf 7822230229749414133804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 1008918475173527628) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 827437) (lf 8781316788803793485836) (lf 827437) (lf 827437))) (node (node (lf 118207768879251) (lf 14630871130) (lf 118207768879251) (lf 118207768879251)) (node (lf 1396146124410372118) (lf 105565196386356) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1531272257522516036) (lf 16644030584) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140753864720572) (lf 7453178242589612261398) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 35736342749213) (lf 981890282084319296) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691421857) (lf 112162400469046) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690034767) (lf 1103473178908606496) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 1071944679627096096) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3391845) (lf 8560289163674697580624) (lf 1138699)) (node (lf 1908903) (lf 1026922976333217820) (lf 1908903) (lf 1908903)) (node (lf 48933703852041) (lf 954868682575216704) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808365607) (lf 7453205256490795139080) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11879587985) (lf 918833285130780683) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 8265042159511796252716) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 8486511196778003169364) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 7453232280287582666764) (lf 2023669) (lf 2023669))) (node (node (lf 10805780629) (lf 109961363914780) (lf 10805780629) (lf 10805780629)) (node (lf 12953510041) (lf 116560312827956) (lf 12953510041) (lf 12953510041)) (node (lf 52232641470487) (lf 1103509461182251016) (lf 52232641470487) (lf 52232641470487)) (node (lf 3350935) (lf 882787996242837526) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453030032) (lf 1117004867975446604) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1614019) (lf 8412724203990356328502) (lf 1614019) (lf 1614019)) (node (lf 122610245099679) (lf 134701180977188) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260721) (lf 7453277330577507614758) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 909820589123387434) (lf 1335435)) (node (lf 29140078338083) (lf 119856969007194) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111478853827) (lf 864793391492759610) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345490593) (lf 1103503965905731626) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 774698310208405636) (lf 3449251) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816082649251) (lf 963886874261880860) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 116561655005256) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273498697) (lf 1071961174046523400) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7748434236364146507923) (lf 954865381221548043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 9150611975841031946284) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322191048) (lf 136353804124246) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523800679) (lf 855768601528057876) (lf 8523800679) (lf 8523800679))) (node (node (lf 8043618172539877081226) (lf 864790094702706740) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 136351522422836) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691792317210438565960) (lf 134702926299156) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293455) (lf 8191237158922709663770) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 999895880608448560) (lf 4630814725)) (node (lf 12148056197) (lf 1116987273641295900) (lf 12148056197) (lf 12148056197)) (node (lf 7822338331541218279556) (lf 954865384040333370) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892579) (lf 134703328460868) (lf 1892579) (lf 1892579))) (node (node (lf 1187979) (lf 100059182235659) (lf 1187979) (lf 1187979)) (node (lf 103915728511147) (lf 1035951066443415580) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167947789) (lf 8265096220299510841420) (lf 5167947789) (lf 5167947789)) (node (lf 16712016073) (lf 5903624713299868942348) (lf 16712016073) (lf 16712016073))) (node (node (lf 810731505810817156) (lf 1026932871938015243) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347856916) (lf 7822257255745224917044) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916739) (lf 1026943868799320160) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161176) (lf 909831588266197012) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805829787) (lf 1116992773347541046) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309471) (lf 8043645207327418089526) (lf 105015911309471) (lf 105015911309471)) (node (lf 999920078253867210) (lf 1103509462121775126) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 999903581619077152) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188959098322862084) (lf 3391835) (lf 130854635290712) (lf 1188959098322862084)) (node (lf 15503515811) (lf 918834384642424860) (lf 15503515811) (lf 15503515811)) (node (lf 126457663258818) (lf 8043681241621995257920) (lf 126457663258818) (lf 126457663258818)) (node (lf 128108474425541) (lf 5460866824533992112136) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 3288473609) (lf 900814488306286603) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 7084369473998944649260) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 126457528238156) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 6272586616372495335436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118209782210711) (lf 1117015862219309152) (lf 118209782210711) (lf 118209782210711)) (node (lf 1396180759362191382) (lf 8043681235024925491252) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 121510330785989) (lf 1103466580228128776) (lf 121510330785989) (lf 121510330785989)) (node (lf 210015244632158) (lf 7453223278585886048278) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 53330676293649) (lf 105563317846080) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691323553) (lf 8412670160794827784246) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825498701903) (lf 1103489671583268896) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260711) (lf 792723700276658212) (lf 3260711) (lf 3260711)))) (node (node (node (lf 614411) (lf 3342697) (lf 614411) (lf 614411)) (node (lf 1908901) (lf 900825483422728220) (lf 1908901) (lf 1908901)) (node (lf 14027399365) (lf 9150566950839874437184) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777123) (lf 7453223270889304653832) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1204243) (lf 1026919677798285323) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 112161729380396) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 125358553464916) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 8560054939110678544396) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 119856968712220) (lf 1269787) (lf 1269787)) (node (lf 1581237) (lf 9150548929844295155764) (lf 1581237) (lf 1581237)) (node (lf 14430134423) (lf 1103469879031496716) (lf 14430134423) (lf 14430134423)) (node (lf 3383707) (lf 1044917583902081046) (lf 3383707) (lf 3383707))) (node (node (lf 6644080675) (lf 1008922874964869204) (lf 6644080675) (lf 6644080675)) (node (lf 1663171) (lf 8486529194683838267446) (lf 1663171) (lf 1663171)) (node (lf 1008928926708908190) (lf 1103475378334548006) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 7453367402570055188518) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p38090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f2914c2a90609456e8ad8252911f22ac44786f4a44f19bc23152258552455290cc0572431488e8e687f4a443133c050521f87ee117290ec0dd2437015c03352198062017a90bc0dd05be1f8290ac057230d484e02b803308e601828b5c60b0a191f8602b919910d21f84128800d000a45aa8ccc0570f121ed48cc518fa31e095a908c7b10f79483e43487ec905b225c416520d821a475a3c6c78d0179482e3cc80bca15f02f428690af0f2d48268e781e0a40f015c06b808f00c248168e68790a40714d42ea85aca403175469f51ff85da0f1a146c07d051947f645888139156204a8fdc7b10fa147e644287eaa3ef0a3c04791f58fda21a43c951f3810203b4165916ea3e3227441047778eee210a8f7c7ed002621a43b9477b8ef6212a294c5290c2147b638b873ca24b22c442fc8ab10bd20468928810913b227c44e479f8f3e02f2423c8ab108d47ae18e833ea1bf1f9486f8302a3d303ac0f651e781aa07b2896c3cf225a20428f2d13f0679478e39085dd0eb9478618e833ca3bf0c8c1c951dd81d64632456c8af115a450a3d2c7a511521e0a8edc31d0726204445788990e79476627880d2a34703a48d151558182031c8aa51d7839a0d940b051d582f60f6c07881eca3930c748e45173851e02f48b987e6a3a7229c3f251d1912e1f728e7c7d1239b225c3c251b180b646c28e5c059017a46440aa4769817a1e5c3b487f1060d472619e91c7842a0e4a8e2c8af1021470e06181eca383120c03a476f8fba1dbc44186e0a37f0abc14751bd86f20f0a8ddd13f0e7946e61bc81eca36f0aac8dac28f23671f9c8ca8304a1a7010c86951b1805e017a8a0d1410e791e3e454878ea35f1e5c3f280bd030e0a528cfc07d00b608048cf828f0fb646b645487e6a35701048b0518fa31e1f728d4c05b233d469e04080ef013d1e363cb88a70f19469606d82b70609468e0408041013d1dde05e87770f411e6e3cd80bc8fb31f648cf51a18eea0c128cfc20104a546761ed81eca33702f43cb87690fe20c128ccc05f000605328cbc78f232b22a43f95193810e13ac06947f98ff202f23d8c8970f6146463d8918f912e1e6a3fcc79d21a205323bac7750ff146360409154a317229c3d6518980b200c406e918780be455e05e91570f0146161e68306a30722143df518188fe11028bfc3510785459e8b387d8a2fb06e40a6517b914e1f628bcc3d9078d45de45487baa2eb02f43dd917391521e628b8c7cd03c545be025809ea2db04340b047b38f6622143ef516b829a017c8b4c7ad22cf229c3c051658f9e458e45487a4a2c3121c03a515f89da034a8aec7750fc1456e3f080bd0eea1e7a0cdc083033545661008250a2af229c3cb51558092027a8a9c0c101860f2a8a8c7170eb6423c39d419f8106067a88ac4f90c05424e38b9092878b13e431243c3878a03341e1480f8e2210a42e885648efb1df44074215a22a2042109c213042a1c2a8a7c70d0d661d228a6c5592277212c39f877b8ef6228a891d12710bb44ec456477fa2461dfc408885d22970e4c37985aca2931c64350873aa28f060c0d4514590960c743bd8803067d450e38b875ca20f441c4085141867e44fe44d87ff91561ffa89ec89b0e7d1de644e877910420f3a89dc77f11321cfa89cc2fd079d44de3928578a26b048419f51338de60cfa898c7170e7d44be8618028a25b1dfc40e512b90921562894c52f0b59449e391875ca24b1dfc891c81d07a144861e8835b223f2074403c8af100d447642388ab10d9446e0ee83d0a233052c0be480190020f443bc8820a22f22b488ac8af0ff9444e18d833ea223172c3ab489191221bd2424c89f1091443e08e910d82361c2a885c8af10b9442642e9107915e2262882c77910160d6a881c579108a213e457884ea203227c40050ff85e60a9a87ec5d1086a134287dc5cb0946134287cc73b21ef183c294c89d113e21ba28fc51f018a14a2332c70f0cc943d63918358a1e7162c878c52d0aad43be00b8025087d43b610582c3054d43ae2c1857d023d43a61a48111027d18861ff8620a1cf05ac086813ea1cb1a0438550e399c61a7466f50e1860a1f6486fc8a70fe143761d783a6a1b7030406285fe8bf713e40e785830bf543661d98756a1af031406781eea1ab117c398845ca1a703c40ba8074a1a322143d950cf89e6433622f90cb8d024326343870aa18f07142ff50c5819600a2861c20d041e1c2a860c73109e6117a85fc4f308b942f60bb90bb869a04fa85cc7490e561cb423250b789fa034a2a6c1130a9942d62e784d4983b1bfc382858683ef173c26c41f183ee03040f84af595ea0ebc60e50b38c3a13bc29350b181ee0c5a857c8a71079188e17786e88c43021c27984a88c37188c31087568c2f186c30b87568c3318643ab50ad8b0e1cc485550a3810e0fe485150ab89da11fc2fec3f708bd17e62fe80cf0bf1427e276909ea153071430e84ef0bfd429e276848708bd429607a848d00e9428e26084eb09514286276848708b9427e2438526a13b08441534877915621da84dc6fb2133173c3ab50978d2a41fa84ac5150a3a034a849c73d21231d6c847c899211b22bc456508b823a0662844d08919f2163468950898b22165c67550878e3a1cfa842c53f0a8200a2841c6ef067942061918390a0ff08441788268a0fb175483dc5350b55) (ReplayFast.packedGroup 6 0x462244fd0c10b0d225e1ff90ce912b137c8b5489380f2481a448c70d217122360da9268911706d49174889836a485a443c079246d2216171919e80cb015c032406180ae01820c5c07b0315094602d8250812701e4049429380fa0a4a147c07d051d063603d818c831f01ec0c7408f80f2023a24ac07f0929095602d825484b3016c12c425780b6095a0aac05902a9053e02c814e82a301640a8415380b2054a0a6c0590299125e03f8496812301e4048409580f2025214ac07d0529126603f8498852301f414848818e1a46fa43fc89f1121214644f88509017227c40547c591561f123b6c8970ed9215e44b88568faf225c3eb47a7912e1e9a439c8a724551d9e4538766904f229c4404825904e209240cc8271031201641388048f97209c3e5487190e621c2431c87310c5214e4398852909721cc42547c990e61f221fac88b07e921ee445887a9063222c4184773915e1dca43cc8af10f1206e40d888890fb206c43f486b903621aa42dc81b10b5210e40d8842905f206c417486990d2221a42cc86910f920ee44288588fa722143e9476b91521daa415c8a910551f5645487d48deb225437a482991261bd23b9c88d0de913a641d84e887eb20a41fa40138ee6004a3b8c77100251db63b680128ed71dac00947678ece004a02fc0dd00ae017a876c0570366037c01781a100bd43a602d9158a1bf041c02c917ca17f06cc93e50b3809a488284fc1c323a94276395914ea117021487f47ed809e43a23f3c08521d91f9607a909e8fbb03e485944a9810e12a2053c081014d028e04080a28ccf1c3c333434f8e260d3a153c085054d1f66042909c8e931c343a445678e22159a050c0810141027e040809e814b0204052466d8e1e19b2334c70f0cd119ae387866a8adb1c442b645698e2215a22b2c7110ac915ae388856a8f33020c8454199810606620cbc083032d0676041819c82eb05b4906416f87fe42fa05ec04102ea4262031c0bd1ff2409c7cb901505be01ec100816f1f72038c0318f05055a068c14787ed10d21e4c047802d006e1f9474c4063a04e05bc7dc8f970366405403d87d91d321eec79f816d00c51e1686f828e80c704340718161039e413c912820105be016c147919f0fd21f9c337889711521e143cc925b209642ac822806320991eee07187ba8fb305bc7dc9015204e45bc7cb80e3040201ec3ee416fa02a08047cb807b204e0b7c93f8f3f02de3c1406d82ad006a06948fb416fa4fe3cfc7cb816f1d32409c80a80df0f77080403d82df0f7646c20b7c0eb00f64054813816f00821f62904c1c12505017e904805ea50b1fa444b878524e14a0e0b88160a503399c0d28e60a4ff07040b5916ca4fb01ec08181a1031548f63068477247949ee3228028a4f309fc81152738f0a225c3fa830680c700cc2388062a4e3037c8d8509981d6020404f81ed21320ecc168509981d60204050809f03de07b416787632131491e13e8fdca37f1cb43a451b7a36e068c0d08ecca36f3ba40d28f26a36b09f477951af855a0aac77951958c16402285ed1950fcd02f605e87ad9ff2409c80a8f970f5a3ee403d916f01c642f28b7c2ab0fc942f610087dd85be46d23d6c07b0fba1eb478247e584fa3f823d6c2df00f60804156828f0fce22a43f987ac8fbb03c4020817b0fb31f6403a80e7090e412a3ecc20105be09f48db8fe08f5b036c1824253855609f47c440bda4e63fe48138f97202a3a647b780bd020e06e406f820100f60b7c3d682528f771e0445387e5237d1eb608381b901be080403d82df00b600bc8d88781114e1d9c3d691af0026053c26d83eb0ade140a05ec1070372037c100807b05be42f47dc80bd0342094e79f91b501be0b7c02d808105520aac7f0804b013e029c06280ef069a412c12985030ade053c82687ad08ee229c923450380b6019c23287810cde229c3ec4253804e009412490fd028d019e02f80670066119c90f9044817b041c0dc807b00b606343de87bb112e22a43c287dd0f321f3c02f806704a602f40f180330cde140c93850bd8372037c100807b05be016c8b7919f051e19bc3f487e7112e22a43c287992362486402f8067017a3cfc7f0802b08ce136c85e802508bd45be075808105520aac8b78fe0a4df01ec937527780ae017a93ac3eb0ade19bc26d8464a4e73fe48138f97202a3a6478282df00f6080406f82ad236949c682290ab209549be0c787bf052949b62ff860123f3150c2e247bfa3f21efa41cc81b10711ee645387b8a4d701e406d82b7006e023a934c1010299499e0128444a4cb043c014526386d20582930c1c101a5497e0138444a14b011c852525d80b6094a92dc0e709be02f292cc04101f205ec8b0479d8f3a02f292bc0fb22bd495607d92408f1b1e34049430d861a034a3d4c8850f51494e18880d2a4a30bec8ec524f85061a62926c17103d9492e27d80d2a49307b431452478f02019a8c7d18f017945661719158a48b03ec9214833915220ca921c08505d2034a3cbc057017a1e5c453878100c600148ad524189de034a8c8c0bd2322053a91fc2eb01a548f603391cf03c948ee2558508a473021c27580fb01a548de0168092a46b47343f45233907a14228f7c057006207f48f782948f431e8405e5231817a1e5c453878100c548be02b814ea44303040639220a45b182c857522b8f2e)) (q (ReplayFast.packedGroup 6 0x18c87e80c301f2070c06f82dd07b64a643c09277243600b478684771e1d4a66100917b23a64a5e128829506a20e341e050fd80c643f40bb919ca52b11ec787529381be466287ecf49235602f487e80df0402016c16e807d02e2454c1568ecd1db2040c017927103724a463c08873231645ec3b384db029e46a4946c3eb2515454e10082dd110a0a3c33787e9239a4a3287ed19d00c53d267a491ab017a018c94891591f4e012c06f820105ba05d47ad81b9020e481c1a88fcd21fa0aa404f80ef1f9611dc90d878123a6454c14a50fd8402016c03e8885051e19bc3f491ad239a1ec4905921b029e136c23380668fdb062c3df829487bb0d3402590fd01421fb40a482cf074e17441ee8756a5233d248d591591f4e012c05e820105ba018c79392710f0245ec8e98251051e0a541a882a922a70e348a9809e9e9346ac05e8f4900c548ae8e68060a2df13ec2fe4f499e9245ba8c4c0df08ee46228f3c12f245604c27a4d1e7009603ac06f820105ba05dc94887db22ba46b43c4828f24e2486c7a482a91e9e11dc05184cf1e994a46075820105ba46a4337928d0f02474c947d289051d4a3606f927124363d247a7847721563d328f3d15901d6037c02d82dd00fa05dc0b891e71e5e3d7c154810324e206e404f878110e6006c8c5917b09b6053c8d4928b8ade19bc2324f4981be49c493b80331e9146760e1919ca50b1c4c386838aa46b080402d82dd00fa479c1558f2f020649c401787810f0645ec8e9876722c609448d482950c6a04bc0988727071e48ae8f0853124431dcc3fe51e781be080416e914f051e4a1479751b3855a036c80551af85f61ba28d5d1b301b646ac7748e6104fa0b4c8d7817b132d46ae8d980e70156035405e91e71cee3f2c915820105ba01f4155828f0fd21ec402d91ab02f205cc7938f5b020600ec0a7876d0ade0fac85051e781aa02f4031923523ce012c91092898552027a910c063017a48d48f380e71d5202ac06a820105ba0a3c3f487b11ade070c1ed87ad1cce040c91081711cd63aac0a785751d5a4a1e30e81f2a443488430d81f4a3cf35bc0e1820100b639fc155888523ce1eb473351e785ba39fc155828f0fd21ec433780e71d5202ac03e810300761db41f591e702e239ac0a7856f250713b423251e787b6070c8f35235a13e018a8d9c0bd040246cc91a927da4d23ba291ec1cd22d948d6100805b05ba01f491e8e61055a2214147866f0fd2483c3d891d10f2609441a8923524fe39ac0dc8107029e1e7c2b784db08ca0fac1fb801300723a8291ace61250248d4733523d84fa48f2934c2ad2015496e17d924aa47b080491bd1af201548d601a808ea45f044c40751b3817a46cc73b9217245709f47d35217840243fe16e82ab23611e1603e83cd21fe1e128d9c0bd2366485a912c3f70902110a910c04b01d60b3c04f521781d6466415482ab1cfe012c04f51b3a1fe46ca903d0e90f66437a8edc2fb01a546ce05e91998402402e16e91b0840f0e341e683c0817b02f47d680e300c646cc74282071dee0ab40d1802d200f023c81387909fff06cc0d0802f00bd081e07182dd23b63ccc02481751ec6401c10382ab1fb23ffc903921a9fff0aa4071878b1086027c05380ef0956401423b860d0a1d081e0d9914f23323f64103878124ee486c019846708f611dc7ff900b200a198c267829187ee1102103c1072316474c4458291051e1ca42b8838f040e0d643be86f4a41b0fdc22150fd8092052409f809f014e008c07790fd0491481e13f847b20150f761ee83c2a29f07f4018914ea3b7038c0d981a1005e49dc02f8781079a462c3dc91db23ef42fc1c683c2a3eb0abc18251b3817a46ca8f7c03703fa475604791f5051d46ce7d680e305ba09f47ec82ab236502f603180bd23a9476e1a8836521be3d8a8eacef701b60ab48ea8fd923b63ccc0d28035011e1e448e6827d24ee3a128edcef723aa3f6406d82ad03860b741ed817502ee09f47b18e85005a07b406180f9200a476c1a8918ea3b709fc80583c1071a11e4148923500c1475606d82ad237f0b748d9c1fd236346cc147519f904a0f421fec3fd07f61c2a8ccd19921be483c868828f0f0e001493b518fa4ee45a486f518989c214228bec2fb079102f605e8e8501be018c0e18e0722b245f479987ad82ee1eb28becfd900960f6c07581c31c0e040c017916f02e249dc7b190070f0206e48c5814f013e02840f98575059e173c804861f0ead45be1ed80eb22d7070c0f6515b900e1ff28acc0df05ba00c415581fd229f0a3c3f49027a39a49da05ec0630386381c05e90271e65433e3eb87e8a04f0b740bd827d050e3f6480582ab03fa00ec14787e9235a1f5c3f9822b060a19640738fff214a4012031d02700c6405285dd15724e1426693b87830f1e0aec04740678ade118a031cff900ce018c1a8820105be433c14782ad1e09019e813806720291eb6024909880cf3fe416f87ad00b6018c1a8807d0402453c74c8f971f72037c44481b30f7643a47b78f3f0fb645748d687890f3e0a3c26d82ab1fc242ec0ad8066a177043402590baa29f080416f83511d3243a43ed915d235a1e2414782a923ba49c479f50ff8552468a867c7e923a20942860c05724791e1616e87848f1b01e43c650b980b6456a457c05b231d22ae38e91da915301f48f748a7836a) (q (ReplayFast.packedGroup 6 0x30c94c4fa5820e01ec713803100663f748168fa50f02486c23c827f20713e96171805b231645ec439814f2352136c2b78f758cde43f2713c2e30402016c94892768f5749d48d447859f26404c71383dd0f0a3dac79d802f0f553cbe0a787bba1a21dc23d5c07b03721eac08383db03860b8c100805b0f7601943c0918b22f64a643b3814f2352034494647bb9e5e01343dd4f2f81d6028426787bba06a11c4816452189da14823d5c0eb010240cc20dc0e105c6016c93b8781254e21ca033c01300c6019c7f98e191f223a2c02d82df00f6037c20d8f3502ea3da40dc81070f0a3ec444483510f5640743dd8fdb24f20d3402481751ed2037c16f805b1e5e1e043c18789231621cc4158775029e3d440fc8011000a48a407780a3049212ac2678649203611cc20b4f518ade136c8bd805b24ba19bc23290ab07d6406c01987669e5f486c23d901e8f77016c0fd92190062229c3c087830ed6136c8c5917b07d6053c3d6d28b24b91eae0ba8f691f2206e403d80810f564a9406180c107920f34860901e8f5721cc3c0921b08ee407a3c2c1c30f59106e06f8f9100f60b7c02d8103005e106c7d881b3034249c43c087830f0e1ee443991630fa642fc0c6812f0262078c18e83910a5e175c40b88630b55106e20d901d01de00bc7c880df00f60b7c02d81c307b60f747b481b9231e49c41a8878110e645f481284e7250e408220dc0df1f2201ec16f805b0102106c7d881b321da49c41e687810f7221cc85f92a5071a13a606180c1078d106e06f8f9100f60b7c02d808101d64a941ee8f69037242ea1eec3db01d6070c92641e18fd207843d8835121bd019e1ee80ef22e2004c031841b09d239c481b8f2102ea3d5c0da82af00cd13a61ee80ef083645c4031878509d205d402481b301de4a24033c0e301de080402d82dd00fa0a3c44287e9235a19bc8e687b1241649dc90d84db000600cc2338523099e3dd4033888a8ae30abc94944e99e5e012c07787aa8837408c20d43dd87ba45c4009806309d239c47d09159233a3e947c444e987ba03ac7a880d50182030c8b882dd00c61e140d991590f7605d4274919d0ae2402c90d847704fe3fa22b8c0d50182030c837916123f64302274d15903660b747f38f7920d6041c444835506a613a413f906c89d3016c03e847b24361e048c5917b10e6222c8d485750ae219d4339887f09d147ee1e6921b25321e02417c02708811eee3dd8f2f233a09fc417519d81aa030406182dd08f2486c805c78124fa1e227a8cf0d1f090f761ee91710402004c81180e3201639c481b8f2100923d42805c3dd2016408a8b0c47908ee41ba8a9c47b243543fe23b921a8f771eec7a65023a2e2004c7868e711f0a45640bb8f8922a6012c94443dda2e2004c031841b2046372c73890371e4205d47ab888922b20d441ee8f889f4b09fc7d2503784020b7493891590f023e248e9804b251d408e20d900ba2e21e143d5804900963cba7a8d28920153cbe8ac923503423cba417c7bb1ea11eae94492928837018c786919d1f09004e03190ff00263fdc809828720723e4c81181791e76040c84f8fb5034205cc7b59035036601040748081206e0aa405184ab099e40b4237803d0aaa09f40988fdd0f561964417841aa06f0b8c100828f110a1fa495187b103a2053c2ba9036a04701040749160802743fc02080e90102018c0098ff31f22427c7d881b301c645840bc81731e6a407c7b481a1020609f47ed828703f600ec81191fb2042074427780d305f6409433a82df04a6497415487db0146458c26781310aaa406a8fdc6090aea078c8fd814e84a70b7c33a90e124b9004e87f804101d201f416e917100b6080494f92591f0a45840bc81731e42094c7ab8101051e06d43f4920f0f62053c2b790a104fa0fac7c4803b002545c605e8f8ca1ff03a4040806321fe3fdc7c990132066016c171807b254e4aa40bd81791f6a3cec81a81b301ca45c2954c08101d24a9c7c9807b20260b8c100805b008201d414384672072427c7da81b301ca4aa415480a3095642e443992a3107a0744283860b206d4a9e26f92a703a240da954c2e30402016c1478885235a4a8c90581d109be40da953c4db09c2034c17d903aa54719d492d903aa1ff03a4040806321fe3fcc7c8901d00b60b7c03d80e7254a4a8c0bd81791f623cd480f81b322e30684306887322e14a9626f92a4a547039c02080e900ea0a1c13e90231fb64a2495152a5a54a0744810523390e648ca952c4db09c2034c17d9024a54707ec16f83050fea1f5c241901b007e196411550ffa53e3e347d0820101ce09f487f8f88a53f01743c251998aaa04c23c2cf0d017a018c3c2919901860304074929f25364a861c283c8a53f012494d83cb07920eac1d391db864e0cd409f519980c602f4786878501c6012494491989d63136c26f84e11d5a3ac40e891daa53b07448be45db8bb6175c8d5c14f242206320f0c1b30fd61f4c8d581e0a5370d441b292071cd549f63ba918525311e1610082dd0f0a0abc14751f78da218e432382488f0b080416e87e923a209441a880e303661fac3e991830f0a399c0d090bf03c20e348d5c3cd07851e1610082dd0fd2474412883510fd6460c071878504fa402c15591f71e5d43f61fb84649e9305dc0f64f0d817a08048d580df1e9249f47a491ab017a) (ReplayFast.packedGroup 6 0x3a14171820100fa016c80691dd1e7e040c01792770f021e0c8bd91d30ece458c87491a9052a18d4393838f030204c429886f50efa0d6a205c01300be078477b82e3040201f402d85030bfa0a541c78f05005a49dc3c087830f0e45ec439878f22c61f4c87491a909b60d44393840b1e7e49fc7dc81a30122078c25586050a021494825440b8f72102a2fec2e300fa016c3f491ad239a47449059277243646a426d8033005a119c33785fd1e15140e009805f03c2140c77b502d85de0c5a281c2e3201a140c7dc902d231a3cfa81cd11f079d40b6171820100fa016c081802f034249dc3f687810f060e3c8bd876722c643a48d486350e4e40e48f3450381020b8c100807d00b607048ee8f3f020600bc93b878110e61d9c26d83eb01a60bbc28190530b06139c827440b820606943b3818d012204c431a853907eb102c1fa4ef79ede3bdc083902d1fc309e47f0502d85c6080403e805b00624a4490c500d85520b2c8a78fe083c3017c0098e991f1a0b8c10081e1018203cc07680f71cc239dc0d181b3201a39ac0ba8ff31cce0e3408187eca01b06cc17682e30402041c3f6838d22f14016176920706a20f641e041e185c6080414081e11e9339ac3f5c1cd07b205d47f98e67071a0a543f59183217e493473b41e185c607847308eaf1cee068c2b882791cfd3abe1ec81c31f5a3d2494041e187b2041c0dc82ed05c608048028e771d5e1fb41c681e120130a3c758c2a9062d3abe1ec90051cee02040dc82e3040201f402d82b5034247cc1548e671cfe0a3c02491ad0142482c7588ea9099e3a8401f82832026195c757500583720bb40e18fd90386020417684db01a53fe631c86649fe7073417683d906ca0f027ecc2e3040201f402d879b0f3e474490792969f5b070c1ef82ed05c608040dc81070fda0e341e08351240d3e361408e709e67016c44687b522ba43a20b5c16b03d93a667b58e989def06e47b74e8583663ee215ad1a3013e39dc02481a11ccd017e0098f8d1fe63dac742805f1dee3fe479980d7005a49dc3c1878f056a023a7b1c0d7005a49da799c1a3034a3eb479980f71c330f7c149c1c31e91017e00980ed01023dac7428f8d1fe640b47d682931ff20bb402f803123e63f6202fc0dd0366015c03d805f24ee0f343c08787239a462c3dc87d303c638647b181071116437c0c5818d0baa0d441c6900903a20f0270cc1cd01a6136c3cd82e5201a3d4470c9195200940e6159914ea06f17443ab429381ba03b40d091f31e663f6402481fd0062027c93b82a90f02453c8c591d305b60a4c7fc838d061e0f1c0e68f6322fe437a819c3df05da03b41658316a05b004c7c68f6b1ff20f7c0e182ed1d0a47cc7ec803101020f747b1902d01c2495c802502da31e40961a883c887770eec069502185da074492a501f83a23862809c1fd051e433c1154fff83c61f4c3b84ff78dd23ed631f86d09f4b14ec4074f6b8502004a7a8c1cd24a13cee171888523520aa48ae809f0f1200ac0324f0d86a243a2780c1e301221f3e3c787ce9d270ff42214e2789fa46ba414c2df0cea1b821fac3f51051386617d90b68f5718e436841f58f66095a05ec4770c1a486c033d1cf03c5018e27c845c8027018c00980671fee3e4c8098f0100f607d47da81b301b21eac749802d017a3cec0ba8e271ed51eae7808ff705c63e4c7da81a301b2491c2b8c2b123dd07d68098f931e02427c74980d7005a02f479d81751ed606e47ff40bd834a040c01680d7040201ec171805b24ee1e043c1917b23a61d9c8b190e923520a3c14a87270c6a0ac41c791e680cf004c0318067017a07d40718f9104020b7c77182ad236107d60fa85711df600b40d180e321311e4e18e83908f0b080402d92770f02462c8bd88730ece1eac44541f581c607d477d8e8b034609f43c280371fb51e1616f827d1fb60adc04791a10f25106e2e8856683eb080416f878503ea106c7308e6b006a05d4733441b81c6106c0ba8ed9055a068c8f7827d1ebd106e07181d508351e1610082df0f0a041c0d980e31cc20ab40d1828f0fda0e340f047858402038c13e9236883746dc20d8785006a46d23c2c0e324d23b3220dc2ab23de00ec76641f58402038c16f81f51cc2485c8da41f581c6068c15691d4817b019c00980bd1f223b8c10091b2817b019c00980631e1a3bec7d8909f1d1600b41ed81c301b6386416f92770f061e3c8b180bd1ed20d940b881752412059c79a8023002e03fc08c8117034a04bc047833905520adc1c58fdb0e5a092431c870a817b00b493b878322c61e048c583db038601ec02d81b9020e463c0a7887306a20d541a980bd203a03e47a8820503f6106c79a817703ea187480f85752041106e0d2812f02620cf42969220817b13848be902480cf3e3405e8ff28027018c00980671fee3e4c8098e930f0a3ed420d8fa52065408e276845ca0370cf4805c7ff103e0f3a7d2c0ef01ba06cc03d82e30402016c0408fa524ee1e043c187b922f6474c439916321d246a414a84db06461c9c7ff8f6b06b607340ba880901a63cec42f82fb02060684098903b0ece063429884e70b553ffe03d8e27820e389a7d2c0ef005600cc81684cf01460aa4442866f2155106e06e81b301023e947b581cd02ea106c79d4fdd8c1a078a20dc02f01ba06cc03d82e31ffe49dc1e687810836)))) (q (q (ReplayFast.packedGroup 6 0x174c3ac4fcf86360d6a7e5c53b0acd0ec61d887569f8710d43354fb9902a3ec688091ea9f5b0a7486e4fa78b1a45327d0c6390d953e362e584a30b7d3e1639a815b0b0d3de621786649edf17642d74f6b80e612427b4c52f225621827afc2f3078d21be436886f108e22742ac86ed0e7d3d267a4833e9eb718f431d80289e931bbc39f4f3f8a7a16fa79dc70f0ead3cce1d787569e4f47c41e84f11825606b2785d1c50f853c1614e86cc9df718e43334ef3853a0e82774c31d072d3b6603d8079035707740d54eafa4062184756c89d0e7d3aa629785b09d4301fc27288729d3f020407580d29d33172c2e24e8f809a0282745c1bf0c5539867308e8e9cff071407c92409cef069c0474e6b8066037c23980609ccf18fc365403981b612d401c80929cc30b8474f4e1980820282454c5f50a8616fa3f6c1c7022a065a315c5bb0f31189e315874d0c4d1f3e04787cf03c51fae1bc81688c6b150c2e385eb0b7d18ce08781bf032d186e1fb858300c517f60cb819b023a16fa1f7c2ab237d0f9e3c0806087bf00c403043dd8c8e49ea15ac68b0d221c2a097c0cd03d902a6176831680bf100c200870a8027004c097805f1ed63a2c06e80e101ae3ec480e8efb010202a480a4185a2ce497202fc12f0026061406e80e101ae017c7c28fa11dc602047cb80a985da070c92b405f825e061406b80dd015a035402f801301523ba415a8e191e090ad67668f0503860f7c176802f25321e040328283252a3c42054c12f030a038406e80a9015602b406a805f00260ad41ee8e191f9605d413c8f5b1f4e041c01883e687bb0ad4097818501c2037402f80ad00263ee410091dd05520b3414787e923a243a41a8904b07ca05dc0f892850c350ad6097818500be004c15a80e101ba02a405580ad01aa0f747938fcb005e040c1f3c2ed07b20a0c7e783ef00ca0f9c3c08f5b039a4a621f7c08108e63f0c859925687cf080402d80651e761e04337918b0ece4a640a783eb019e15bc23243dd81c202ac05683df05da070c94c878101020f9c081802f00ca495c23383dd03860f7c17682010bfa3de4903835107820e3414a88a90fd20fac3d891d1029e46a42b7866f08c10f9e0e182ed24ae3d3215ac12f030a03747dc812f030a017c15a801287c70f9c1f18756856b03541fa80e120963cfc081802f1ede3f8405580ad0506414415a801b009a411423980650f02462c8bd814f235215bc3379282856b02b406a809f01420aa426790130cb241120c5c4ed08bd06160098f8d025e035402f80131d3206140c582811cc2036473b81751d5e39aa149c53b0ac9062e0c282810092048406a83d902ea39ac1498e7701ca3aa408382ed07b209e473f8201015202ac05680d500b64a6c903835506a6062c3f6838d0c69062e15a80a10552133c1478ea10fd200fc3eb876d07de062a0c2c201015a03540c282812502398406c8e771f5a3d220c2c0a9015602b41408e670c66061406a80ad015602a43198e77020608043f6838d05da0f643f58e6b1e660d4431ac3c103a23ab431a87b1029e15d47554635815a03543f490088c6740cc73f803b0386040c1ee8e6b1d56080402d9207200a0d541a9838d052a49bc3f487b123a21db40a791a90c6a14e42ba887f10c216aa0f0c66f214d061673381a11ced04be02f8013030a07840978ed8881714bc2d5412f9f2204bc79a840b1df600b493b87830f1e18cc04786d9012118ce1ec81a31f6203dc149440b9e6a05d47b48107037201ec02d80ed04f201247ed81fb006248648c787810f060d541a9918b0ece1f540a785370317027c154822904560cfc3199220825f0f641768f91005e04bc77d81a508163da48c783530315102e1ec82ed039a0d941e4412f805e49dc3c191630f021ee47c8810307b20bb413c8fdb081604bc19d818b1ed20f747f98fb1071a42fa0c5c02f24ee1e1c3e987810f72462c08181b9231e053c0c5818d06a20e341c883c1102e070c4318fb120fa078a205c02f07b20bb420581a11ed23ec48c781c320493b660c290149d6307ec90c8571a2ce0942205c0ed23e60fd47ed8fb103f600c490c81a10f063cd43ea804902da043404f813f05520ce411441e1830a004c1408e8a830b017c00981e1030a102c7588ee3005a0b8c10092770f02474c2b84eb1881603b41ec82791f120bb41718eb1229d1e1627c84648bfb40cc7f3440b881606c417682e307b24a643c08f0a8bb7120422f440b9fd2080417185fd052a0e3417683d91fe640ec13c820105c617f4147878500fa016c77987810f0e21cc94c87d303a23e9c2058f5f0bb63faa3c2c2e300fa00c41588ed91dd2041c3c24ef3a43249dc0168ef2a0773fcc1ec82ed05c6070c94c83c104f21e041a89219240e3d7a806c0ed23193fb60e680d29fd33c2c3c082e30402474c14782a901da0bb41ec83168bb7078c08385da9e17486490d827905063fb423d8fe8830b06147cb4571851e0ac413c8f88830b017c009818501da03dc7828fb903460b8c2b88fe09def018490280909d0b210c2864503809e04341a6850182da04fa205cef303463e9a1fac1c107ca49320c2c1e100be0b8c100807d00b6004c77b814b08163a142808f05005a49dc3c0878322f6474c3c7916321d246a414a83510e4e0e3c0c0818524fe02443b38f3f0c6a04c429883f48a03) (ReplayFast.packedGroup 6 0x51a792cf251f314d3e4bd89770b322622492d34f124a3e1a9bac5cd0acd2d8e07d80f70c4d2a4e5b18c9d02562a4a656ccb1245232b2803c02d200d44562be91148b7704742dd4e1981d238629b9c53d0b814dc60e58148a6df1c2c1fe936d8c8600a29b5c3f720454da634292f4a00f035c803416b838203ac0b5536789ea16f42ff53658c8a128436551b7805e46da9b1c29d05a14d8636c8508a42348440c7535f809a027a0f7c1ef21b207b2991c6310d3a4c8c39e535d8ba215aa9adc52f0aad217642e87589e0300d478053598fb649729abc7790e814d562de8198a6a706d40719190a6a30d448b0534f834e0684772534da06610fa9a5c1bd02994d262e584d4a687069c9a15347858a027a9a2c07d04021daa9a1c0d901213c060d38f00a6831c142b54093856e024a99fc5e910d61eda3bbc7770a154cf60fd82508ef71dec3a0533b8e361cfa99cc1dd0c294cde06f82df10e646443c0800324ed4cd610090b8a66719d497e51a985c646a2998c28b21014cbe90791eca65b1f543f9532ba3a24972994c71d264f46ec88952b5a56a47aa033c06724314c9644d82058ffe444a101c20504061dca991c77311314c8631b8666a63f1ffc1a1531d8ba23f2a98dcebf036a3aea7f9c53b0ba23fca98cc7170eb14c5e25186caa62b07ec9815279837249e2989c7ff067923ae4758740a62320048f5530f882e20ac3c1424fa4321e041278872a0370c6c80d5221a4420cf2986d2230609055612c87b302a94c2e8939309879e4c1e41288b6a60b0eb43ab530385be42e2890c1b922414c06382870904354bfe1d783a2a5fb07ec173925c8a0f141c915d22b107d010602080e900e94bee00d8021004e4be68428568905b20b441a52f7a18a117a97ac4fb08bd4bce31f86d2a5e31324977c3f9095116ee2dd819e906f12543708869106d4bb62d4818ea5d706e40838154a5d301640de879ea5cf02fc1fc805100514b962de8620a5c704642bf8168a35706e408381a123554b8621d804f0cd54b7e84a862499bf337c36c8b20a5bb03e431452dba5b6205a4d5c9ab130604ac50052db90c616b296cc3ab0ead4b5e29d92d58e6a1c2a86cc76321b14a0e9418490a5a71cd42c352ad8dda1bbc95652d18386473a967c7170e751f9e31c87ab0fce1b2a966c4a309ad4afe31b92bea08b199c332805320894b2e1958137069d4b2601490850ace04d40f652c78bb216aa219c421086600a2933c01724cd4b1602680a6a587021c0428fb4a583035c016878c830b061403052bf8d5e199294ac0cb017e021c0409294a57b145c31652b9810e02143d580810042005495c49418db2250295dc6db0eb523ae44d87ff23d5238e47588e2a573135c26a8517088523ae043808511d54ade19f92b5900a229439f48eb8daa1eac47552b38b9a3f2a958c89b0ffe47824a0c087010a1b5c4a052af8a5e1562952c0870106172495252ad8ab24aae19f92a9900a2132953c081010a0b52952c53d0b894a8e040808505ad19fe33f870a9f070ed47c1529f81960324043808525373fdc36749418f5625027c1c23905ad3b9e7738f82a5331c7494c4f259e8206947834ee7a50e3c940d28ee6a51344144594f83a5123e0a94bd29706b54a661ad873f252f1df445243b18e260ec294ac52709a94a4e2ec85aca5231c74191833f22b60d6a947c71d06464482946c6db0d9d4a2e43f88b2a5133c7c0d38ee0a50f06840d18ec8924b0694775491d923a1b544925281842e0864385486d90be21b4308527d8c020304292527b81f614923b3c05b03f61d9a2edc3f70bb549e60839190a0cf01fc2718872997b15542568cbc9f93419c303860d1f91419e833860b1f8d49d60e4839d032d49c638f875aa4df03dc934c1c301a5496607b81c501a5494627d8462a49b13b4291524785d20af491bc20b054d0e3e1c7888e808b011403a4cb38d4632ca91ac6d71a9d48a6350869d195d485e6a686d71645483e4568898a41341fc1445207a39e034c04183a6a40b12c42568ecaa3f73c9c8435125a24a16b28f7c85b0f150d7e07c80eb1d9d0d5e1ab86ef06bd479e23b846d1eed1fbe40d87ee828b013c0a251d58d2a09a21ccc3510732470e1ed81c323860f228ccc03d2331473e04282f301a546de06f92768c3311c42aa861900c146ce08081071d791e9617683c88c331e94098439986a246cc1ed83c307321c0c38481710b0e0f6c0e186fd03e6187c30c51b587da1dac3c151b387b6070c1a880c30791464602c9190a363014c014519d8c821ccc385519586260ecc04d82d4a17b0b7418190bd051945fe16e81fd05560a3a8bcc1c7022a05a28b8c4f908c5412e279904aa2c307241ce82f3078145661ce908aa29f4404410514d89fa188a895c52d0b121562876c52d0b12478c2ac88491165433e2e68564a177150c2e04149821e065a0a1c149002e050a859c42b0cc9427e2048556a13315943828664a0df14f4407506d85e60f22829c53d0ac91f9e17a87e6a09f03bc292504b87fe117a223c6bb0e9110f621e801b088d028e07780a2a08b0fe421f503b8bb21842819c5c90a7a159a812c4a30c69407619383a6a02b14b44238556a01314f42b54fe18b961c5c31c84a30b7e3f8436550058db61d627f9c4350ad53fae29d85689fd317742c886109fcf1d8c3124fe18db6)) (q (ReplayFast.packedGroup 6 0x8945cf54ed8a2e3daa5f6c7210e462fb2983d3070eb553aea159406a24b1c842f18535224a1d62a74c0c50c05539e28d851301a553962c88a0e99d316446744b698daa2da2a71c70529c314fca3d54df8e621c2c9b6c64126d9537684685e30eb9536e2f1920ea9b3108c2b554d7969e3e945a653cf8e2e4f3a756d1e31d5a22ca582c5910b2e2c12757c5911d5d5356118823f0051534e8859128a9a3039ca67c2e1233544f638e913ca99b163450654cba552156aa54d4a90ff953262098411192d488618d9220a98f1c8429a85e3224a1d72a62c5e31991530e2ec85dd1a19530669a92031a4152fe89391172895282e2ec85dd141552f618b8288a81b1444a0654bb8d7e2202a5cc5d50c2152de02f8464a96b13e42ff54b3818a1802848d0910e7d3abe38d8eaea9631ae444054afa11a4aeaa56c0c120d952ae2a2870aa953442c2d654a788661992836c3a720da0e8aa52c2e9074143ce20690f28c1f13fc2e9860ea9471c7489d935aa1ef43dc39f54a18032009c21f52938a5e4a4aa4fc2430cd949fe2cb859913cd2f8638e871917c133f667e859b19413d4e5fd8595179d2dd61258b6786361c741ac4b61a4fe42b25aecb5d16ce2e3c2ca8b7896bb2d847a9859b16b92d865b0859916e92f765ee85991795527651389eb0b2a281aa4dc4ef09361342a4cd48d07410a7e10d829f01a5302638b871d0e323022a4bc63d046619aaa4ac083010a0e92a49c5910b36278aa48c9e70b2628327ddcfbb20ae18347df4fbb8c12181c7dd548f9f7a4154305905aa91b0ccc19a8028a91703bc29354898d7a1992a43c70f066618f438554858a0a166c30754838e66099431b86b10d3144d629586f3226952063808748a6134c243ad547f8c7a18dc97b53898bc64e22a3ec5e3263151ee34c947989f61172a3bc42f257d44d689a856aa83f14d4a0f54758572512a9b7c02906664dba829c5c920a551ce0ee86109a17176468554718e66190c3854d158bc6176468a546f8a0a183aa36c32d25ad51ae2f18d10a8d31c1c1d054678a521cfaa32c5c90a7a159481983f900a21102a31c63d0466199a670c7170e323382a30c7310e15517e2e4853d00a6013c2b547798ef21cf2a2ec3c90741516e0298442a27b0c6c447913ca8b307749f554578b2e2fda955d2ab0ab951562ee875890f321e444c472786361c9c3b95453a8960ae41e754518a5a17742bc544f844a47968f29086a8671c64a19544d8096029aa25c31b067951262c685971a21511e2958558a88b165ca21c12b27e1510602580a0a87f0bf4168543d8b2e4fc2a1dc4eb0c494fc695693f0a87304ac95693dea86f05fc85d54358a9606542e054338d3a1cf2899d1330ab550c669e85891a3150be20990f0a85b1a6c997542ba33e22da555c58d155550a619683bf0741509e86e9425874207240cc51e586364792a11d1eb067e0c6c5d8542183ba28829e5c3b327954f7e9ef873ea83f178c2d5541d8d462d92a0dc6a31529506606783c8a82f1bb43ae5265810e15942b383f924c9342e2ee8d0aa82b2054756c7171d59504e087813e8c6718cc314541183063ba2a07c31b0681503628c80d2a81707541e854098a8a00a2a03c7230eb5501645a8758a80704ac9fe5063a0c61e4aa00c2150f254ffe8f691070f254ff68f5913fa27e47b2203c40707f219929e0d3c1116532a62cb859919514fee88993f9a22e1d6a9fbc42b257d4fd60e393f3822a06629f8c73f1e5b226c3ff88471e594fbe3798558a7db47943a053eb9002444a9f4c6bb27613da67b493dca7cf212c2ca8558a7cb09f49f1c28105b14f86095898aa7bf4c7c44d53dd8a5e4b1a9edc029066a4f662a3870aa7af04ac4ba53d58bb24cba8a7d113229e0f52919c0e724653e9e2968fa6a7a7165c2ae53d19dd208548f053cfa41e1cfa9e6c41121e54f2e18782d8a793145c3124fa782563e9a9e3c6b10ccd3e9e38d8fa6a78b146421684d8a64b4c94843443988724f0e123866aa78322748f653bf95a204ac68253bd837e034a9ddd10122254ee602982d8a76f1a8469c53b5825626029d9c23d0cd54ec611e866ca75f16542cb8cb0a75b08f433353ab83ba06a29d4c07302f94e9e0ee8c8ea74b16444fd53a386220b629cfd1df20c747f43ad4fc9a73e181c3068de69e5b44cc2ac4f299e52181c3068fc90aaa3cb2794cf2920c618247e253a18e2e1c7459b539f9bca182c72a4f538b2a165c5b34f298aaa3d4c3048f28a73b165c4d8450781c2141a41bc4e5106d448e39191228f9f03643e740bd81c202f2860c0e121814e1601e93849e030364780539b81ce0c1a9ccc0dd03c549f6277927ca70303dc9c04093806e024a9a2c05b26894bb60dd92eca59b172c96652d78e224b5a659c69d1965493607d924ca4df0bb49374e77806a39da9cbc0e511294e562728498912700b4449536783964d9a9aac1cb26a94d0e01a9342a573173c95c51d585f247529c9c0ef01410fd607b83f4911b0164446488781ae221a9c3c327270d16ee0e585ba8c57072c31547d985e21f629c8c04b0491248e491938f80f601f4774538d89fa4e2e17a80d2a7131c843ac5387875a0e829c2c55502654e0e0868017004a110c98e8440a7030f940f9537f867a1bcc2ab537d864e0eb41d140a581de02929bdc4fd26f307442ff5377809e) (q (ReplayFast.packedGroup 6 0x587e2e884350ac95586ab08028a59f13f4967561d851201cc1c544058a861012b0dc2dd0f390c0e1819218ab1b1c44ac656198bb24c6287cc71b0baa43e2047c1a7006a036404786d9268520b62e38198882f0fb424a882d082d140629d8fcb0aca014428056178a763e12a51c5972945585695985cd2c2701442b25103a1e214b488150e1856e036c8705611821e044c2e0560f810a0bd4ab9530f80660fb425a930f01ae0182b06c4ed08c544b68969080ac1717442b652dda5ba1892b04d6091b82069c6be5609834a06846bf4f239da23c8c0d18f2aac0f008c09f560580421102b01c107029d57fe31c95feac03544409f55ffaa724952afed281054d57ee0e4839d0bf913d627a92eea44716940cc4303a4460c0aafcc4eb0a4557de23f936a8a03043428055f58182033c29155ef802e57baaf9c1cb032d3b7e03e807b1dbd57c633095da8ed30b843b450bd83fa0aac85e534585c64d12af7c025088157b60138025066e0ff2a47c4c10a453f760728fdc9f773eeca475537822a54daaf5c4f307fe11929acc67525fa1f8c43e86a493ab27540ee897c93bf277c51481dd13150d7602c805b06b94d169a293588edb1a7433e45378f621db429b8bdcabd3128c74c55e782da57960868164abc707340b3543b8bda50ec2df55e181be4c3403055df8a5a44f432691e4a4bf014c92f8248abbb137428455db80a60922aecc7611101575e13180d29d5b164475655d5875a0d3aae9c4930db60a2c367528ba5161d72ae8c4f50951264e38487030b0d26464c985971321219e2f4818d22ee219aae7c5d109b157361879362a78f18e49e34653894e16fa20cc6530831572e0298c22a09f1314827558b8ec21d22a33c58d2b1644c25e5c723179531c6641946718e14a263919289224d572607385088ee30fb401f8770ab8f16042be9280a463015c91855c581ce0c1428495c390861feaae0c1bd0aea2f72adfc0f52483074492055bd88fe186aaddc1030366063277bc471096a3bdaadcc2a704321b2aadbc609036e4e62adac11526a956ce26280a50142012c9b14619805e18621f0c1b9029d0f5e1f083d70ead56c607784eb098a028400d84a8ab5f1af477d55ad8d7a56ae31c93acab5318e4366559bab36207a9b9c5c926e544ae8f592a92255569e06f8060ab4b1e1c03055a38c7e3c12102c2051161568688b91eaab3f50ac893559d89261b2aacdc8132b2d480e0c19202ab3304ac8895597863a0e4aacac5d10ac9519e2cb9466ab27000c0a7559182561572ac7c31d0ee50f9e018876707cd56362e48756ab17405444d4ef3875e3bcaac4cf05053a51a29e4c5cf27914e6e170939aa6c70ebc9b1409381b6024aac3c485249939de06c8e76aa97171caa5424f80b6093a3fcc0590ff144860d9912080cf03740335585836a2f72ac1c46d00660182ac0c7df0f0e49dc002925ca4f301ec93c557f8b9a18b2abec04300e955ee3329463086555e609591eaaaef0ed43ab557580a210faab9c0f923b155c6793873ca59f0bbc92c520fa41e4b3aab7c5d9224d55b6040808709ad55ae04180870b8955a6825818b09a1559e0ae9565a022161aab1c26d06dd558658c9522aabf1c04381811eaabb10d4332555b8c6e5566399826528f5555e31d84270cc9555631e823304ba0cbc10d555384e20dbaaa8c25d0435553e8bb87828d271a4c3854f538ba618a25e4cbc91ea5553629e8541033d345631e82370ccd343e68a8d0f1a5130869ff8c20a9571cd4a5553f9a7f24782aa5c5eb217545968b28130aa930aac1e755478bd618a2aa2c4272a8714fc2b555418dde1d729ecc2ab0f2540fe39893d89fdf020c04283a69847021c6114f139fde3c4c15b903eaa7f2c6496ac54325a954f6a80845caa7749b42e1553985d20bbc3665537838e058aa9ac0530cc930de0e3811502c1308e1fc8028984330846118599186d30862cb8c20aa6703441535531829e00244394bdd8202053a202c40509512f265ee859b17912006400833ca9d30304a74552f8db61b322d3c813111e169c1c9501189f2117a7bfcfd51d7241047bf8889202154b63918fce864b0c9496a552b894e3e825e7c10726a52f2ea25915b1f9d2f265e48bcb0b2e2f3a94bc717252e44c2a94c73316321c2aa93c2eb0d3154961fb92f6a9270fdca8f5491a9265242610c59b1841548e39a93d8aa3f0ca4195802896330cbca8f4afb95f62c642ca8b0caa43033c22f551f866200a24f3c9e10b2e279a848c7172121217638b885ca66f016c99b551d8dda155a687c5dd1a1d546e3ae91fd07295466965834f065200a2a84d50913b9545e39a854706621c2a67ec5350bc644da65cc5d3278132ae65c8cab19f93d4e7a98be4997332e468485951a9132ae2cc85971955282e5058a170bc62832a8aca1f142b175450a4c8798fe17646434c359866178c61a5513901622caa88c11102261c2a5f6c71717d9543e0e28600aa1b50048f04baf863a0c6c5d7550ba56247b29e0d3c126310eee1dc83baaa13274c2c689d4aa0f2df42c98b64a9ff53fc503498d932216644c655058b3227eaa81c33b0ab554063988698a9ff27ac2c58a12a9fb1c5ca7dc71b1a4153e638b871d181953de34e8b9aa9eb030c06083c8a9e712b428354f187ee118234fc69f1aa5537639094dc87631d8c1d854ef9646) (ReplayFast.packedGroup 6 0x1b043378711087a12ac13b82831aca35a416f81fb24ba1f6c3c780931ab2013491240bd952609fc6bb40a795261c3c388802b005e00f46bb92251ad9019e03981a5024205f41bc80bd038e09fc053848515261adc4668066897334ec36a8cd280cf1d443a5862d090212e43d48ddf1be6390414f81b700cd23363a8874b0c5a04840be87110aaa12e4455ccf9053f3f244558de2814f01cc0d280bd038e0a0c13f86b706f204840be84670ea21d2c24084850c5a12e405384ab053e379c6ef8d611bc600f47e484df0a0d12e63a886fb0b0617ec8bc95eb0b89029e3a886fb014e16fc9fa84b9034222ac6af8dcb1b9a37446e4802f09be53ca25cc7510df616fc3888de71bbe37846e08de30b5232f2053c7510df618842e087ed26c6029c015829f1bce377c6b08de31f92137c25c8506853f1d443a5862d0e220a7c67c88ab8c121834727429f8ea21d2c31681210e2604ac7948b8c838f01cc090837902fa2a4c3a8870f0e961c4437d8de9053e06846e981c722f24fcc2278583089618a42df904f0922013442bc4c908890a7e2338a9300e635dc01780650f0e1f4c090817d10ae160c14f459f899e3a3a14fca931bd235dc090837902fa1c448bc8b7f153e374c2cb81b3273102f603981a508ce2a4c14f802f00ca02f43c1878f0b3e37a46c88e4b01ba4d0c0d38ef7096220ec728459f88ce2a4c03981a502420de414f802f00ca1e0c3c780bd0ea205f437d827f0506167cb0481c722f24fcc2c185be8b3f1c442cf85551549167e455859f090236222cfd26b0b3d22ae2408df28b3f1204712429f8ea635dc6b08d5904fe0a0c0d38d6305b235a415b8a3c817b01cc09081a506f205f42338a93005e01943c187870f1e458c3e9829f2c12167c0819199115623346f4883b036602f472848cd8d6e160caf548ab805e119c032878322c6040c8cc87870fa6215c24088aa853f048494f81c722f256d43f68115089e112c14f8de91b22069c42b429f8df21bf4240827704fe0a0c02a848501fa0a7c01448ab9c8256dc6ef48579cb656dc6f4483b88fe58ca2cfcdc11ba635f413f82831cee370c15b8dc4834b215c2cf837900e6119c54984f90b0606942aa87a9005e01943c0878923161dd441d8dbf02022f741f080b70156374c71c808322c249bc71091f51c5920ee233802f00ca1e048c591d3090209fc1418db91be6389408083e11b9238c48b0917f1c2d1ea66bb84811ad906963d4802f0e221c4c5bb80730242167c42b85830e22114c1bc84670f5201943c3883b0b462f840d28a930e7a22944128899100e226c3ff878322c61e048c588cd0ba658dc577810111560542577c70f0e2236fc240827f1b7236bc32d8cfe91570c6c0ea870f0ea61c441ad81010262446c0f99381067a31c4075821d044a0b6457747a980e6167c42b858306f207542338a931aee3574240848504ee09fc14181011ada35c46b28d631ad2039ca8a87a921a220ec9c283e102a2168c6b588ab1abe59548b090bd1acd545607382df0e1e1c4438987f719fe2ddc1128304919b1c4467c48578b3e1bdc37d81710b0d167ea8a81a588ce1814466861d034a597c2cf885510ae20ec8c5883f0f0e58c403984670b0659846dc8dbb1aba598e0709582acc32f7405580b9243614346b8565f80e6233430e81a50c0a119c2aa8d6d1c7a00bc07080650f021e2c8c588432c62160c6dc8bdd017214320d2c8cd0c3a06940f3860500e6119c549870f0e2212046bb8e51005e01943c0918b2cbe17ac2c18dbf02022f741f080b91ba6141c0cc84ab24cd597e06886f90dee43f413186e70d312dfe386871316fd23363a8874b0c4a11fc3a8874b0c4a2a4c46685552c67121472148cd8ea21d2c312860500e6119c549859f10761e1c2428e431aee00f403241a583ce2a4c3a8874b0e2258ccb2f86250a2a42542428e9f0106390c6c88dd30aaa0694466565f83ce27ec37c84f901a6597604280870da158ce0f389fb0ea21d2c23f83f70c4a13e474f963301a5596e3a8874b2cb3079cb2bc5f30c5133b63a8874b03ce07443144b7f96fe1c343888ced02562ac2b2ac71d2ae1594eb23915eaca31c4c386871116ba1c3c57d8225275f34049d78d3c994f1664b284ac7994e4ebc64e4a93958e2a4ab28c59b19e9593e023920cac6b1c3c388920c952758d438787111526592cb26c6a319fd2a4e38787110e2616645498713283a04ac54a564b8e22327ab24c70d0e223412b23c6f70df607140e08586ac8b17c496f56438e1e5906515869d145d58f62cb8a24958f58c4229870d2c7a354c38787132c7659045c9812b158d5906b1d871329ee04ac566563dac7a58d25ecc6d517b12e5e387870d0e221c4c5cb563d8d3a58ecb1e870f159158fe2c18628ac7b1c3c389812b172958ee38787112c7333fc34e8d02ac6f1bdc37d81590b0e07140be4b979a022e5c0958acaac6b1c34568870d0e221c4c682812b173d58ce3a8870f0e22005404384d5088958c6b18871316fa04ac55756318e2233aa4fdc7510e9614740f4862c934b1c4438989a512fa04ac4fd55158e1a1c448448d1e9417282ca8a8a288ed3039c3b4562f8e660dbab16c63f0d9950fe84083cf051650fab15d511005158a674c9627a6e216fab12c29921b920be00c882eac47037c90c503188da40c2b10c1211f95))))) (q (q (q (ReplayFast.packedGroup 6 0x5772afcc4e11dad57760708060ab7f0a0476355b781ce1432adac2ab06091fbe172828f0fde1b82acdc0c505e60af418b533580fa4cd2abecec52a77458475e54f3855622128c2c1d109de03d48e782fb203e021c7fb51158cea4a7c16f882909c2139c7678ed303a253cc00282011d8a0bccadf8e5f222a018412b878906a21dd48c283c8a9e719d416f825324ba1f8c43e93e08edf19d416f934300161dbc92e534385be016c3cf88690dc1210633a81852685058e05c8ecf1082058c76448418c4212ac28488290b7321a442041639d9e0ffc0d8929f05be35eca798ebd036606e40dd8ebf1d763b4c2c185b92bd605c40b18167002e545631f9528a9e719d405c85bd1da606f475d811524ea3b148d487e31086206c28685e10dc539fe07e83d7a03e3b220c2c001001606121ccc66f038a13e434a86851d863b5416f929f0dce39fc0698ecf01e2397c23c949d1d9a0f5c1cc549d80fe13743cb5115a2f61e0490d43d781e21a141eb8490873313e40e2929f0dce034c0788e5f0d2a3b0c16f8d7b02de160c2be8ebb056a1f841cc8ec889eb486c72f43d789ea1a2c3488d7b1d92071417d83d707920f1c196870b0b7244529f9c50d0c0e3b429f0c6d70d49470e9f08ebf02e2470c76453e1836606dc75e8ed324ff160c8bc4fb983fa0aac114828d0d073ee4acb467f8d0619fa602c48126d1279ea4e89e724fe166c4ff49f392f626042cb8988932b01b4248498f931e265436c89f2931f1b5c36a898e8edb50cc43c876c964f15f42c082129637421c602476d8c621db2587cb271636165c58750dd875e43725aac59716aa165c0958a86a69f31d4546812b16b12c0636a8b00932326444cc4f4da626282225dc15f25a512b62568f4d096a3b3a256c4bb095a3b32915c0e124564d3a9e1c0df231d4e6607183eea70b014c22253818092051a42bc04d0e1e1c441fc8856a69f12b4aee534385ce1e5a9a0c04d2c69437686e81c907414c8e0f386288b6b072c2da819aa6274f844d9501d8bfe407406953078236065a979c0f52af925e64c186d512f116ce0d187ce89eb131c2d984f4a44307748a351f58a7651828dbc47f0cc946be38e92208fd71fac0be518984824f1a883c52d0b1a15627c1d087220e4202791c081010a3e0a492c9251e4545c62e884352ad942f62178292a03b032c0638087010654ea794c081010a1d3c16b4f01810e02149794ef7865a3fba73bc08501060cb486e4e4f819202fc18b4e4585563b1a720cec10cb23b2a6f0c6010b8e17126efc1a303c537363a688809b97021404183ad20393716825818b09a9370e0138025066d37062e8843526823f0a6dcc0250a923a64af985be9b5f0ebc16082ed074e0724069449b893617b42df4d938c72009414e83351e0a1eac86e84f7032a12a26c7c085010e1eaa6bfc43b278535f614e83af26c6357616b8cbd81da028264dc63d046e3f0a1cfc39f0e150c8698383d082470c84091833e98e3566c1e84be18ea21d2c3164b7f89ee46ba577c70d146101ae236806a952745a40a84a91a9ee2e524d2c87726261bc432e48cd87b64a723eec0e101be38a23d4d23f0d3109560fd8254817b1c748dd944a80df131407795f880cf019c05e806e8aa71bdc37d85f702be161a05eca9300ce269405e87110256281205ec7110e261c3c4d5870d12f626249a7896f0aaa154c22989850c621c6439e932311360cec43b865c81231d443a5964501a501be38989ae80cf0e14033406b9c86014cb1a40678122019c0359635012201ac037806715261d443a587a9050e0a040bd827504fa05cc7218e2d1bd2383c6fd8dbf08d20b7c0fd95851ca21ebc3da87e509da148c3c7915d0c5212ac049925d1b2219bc04f80bd22e11ea60488a930f520a1c72147a980ce1c443ee40bd80de1bdc3a986fb050e0a040b982d10b0e13e471c81d1239d029e23884771c79024603380bd01222a4c387870d014e11c472186c10d121a1413f82830cde38147228df31c4a4bf48b391b6814f019c05e809115261c4405387dd1c85029e05e8067014e01943c0917b01221c3c38687110d821a24342827f050619bc3d487dd1c091ea638887a924ba07ec6f987dd8aaa327a3d4c2e705be38ba0e3c1fb034b0b7c92e4091814e1bdc37d81a5012205c43ee858726d50246388870f087a133c090875102fa1304255874b0df613b49b5861b2c6e18a42df852727e60354b0492770f061e1c3c787d3012235fcadb8d8e834b1c44387843d0956029c09087510e961c34389963500320054026805309aa05bc82581a502fa18b430d8b5d053e071c23b8de31b16393c0db8f00838f326c0958a90834b0de454986f70df605c42c381a508ee01943c087830f16462c8bd878f1086071c6d78dfb17ba0a0c05c95c91bdd071e3d482710d1247540e38e2c8f531be437b87a905124b3c34c47a98cde1a1414181c71c024bf471741c7812646246c941a58cde39446fa8d8b0d121a141418e091ca638a417390e125f902f603380bd034a35b42aa8d630e1e1c345498d770d8219bc05387530e220de413b82831aca35a402d82df03f649743ed878f2c9611a46b881c71ab20b6415b8093081e2c220e3c4ed0ea21d2c07785270a4613146b7807f07da1dac08081031aba357c0b8963f22f1069605e8d6300ce1c3c3868a931aee) (ReplayFast.packedGroup 6 0x8c0228d7b03c2327475d816925c6116c39884532502430c109953d1d8a3b0476182851cbe3904b1f4c9d8cde327412f8ec2993b32740f081f9003e01141738cb100fa01fc7628ecd05d2082c2798ec101e6397c92e8e41a2f61e0490c4cb185ce13840f081f92171327600f81bd036a3b4c75f8ec909f249ba44ac4e109ca3b3c91c8ecc8cd3119c33487dfa72e3b4a334c4670c1a56dc2708ed7253e19a494f8ec900e2407a334c1d509fe0bf473f45bd89f60114177929f01e512b617791d884f703740304069ac6601a41ff83f71d9609ec26984ad1d9e11ac64b427b80d2006c07a807504f605cc75d427b80d20fdc76580451da211bc97d84f9004203d406982db003601d434d840304fa0e24720866919623274764858d230a3b5c7228ebf036a09d413e8ec31d821f7c999406989f2391475f8045202211742b785831da23aec0348ec30d2a1a2476b8ed5253e09ec0568ecf01ea575a056c4e1015909ee02282db05c216f2056c1b500b207843068475107a1432034c069015a3b3c27c8e451d7e011494f827b05b60b7c2dec0f31d8d09ee808866f09f211742b785831d7606d476481e1266a49e476285bd1d7901a60568ecf1c8a3afc27c845d0b063aec0da857d0ade404433780451af602ec27084dd1dae3b3415a80871d92407c17d81f506a20f2c034948c815b13e422e8583015a3b5c8c28ec8815b391475f8ebb036a3ee2022d669008a3aec0e68ec8808b59e413d8e5f015a3b0c02282df2b7d011675e80451d9e137c0f0925a84f709ec0228ecf07c311dc768427b808a3b3c0f081b12cce3afc76481cd0392074475d91b31da63b442ba814f0f6e210c44a426f803601d20f0c0e101ca09ba022c0451d8e09ec1408e5e808b09ec72f848707c2033c06085272bea173c0568ec305be59bc76a827b1cbe429403a80451c8219b400d802b1d8207ec0f0925d0fb61f5411582ab1d8a135c36386c92a7a352a1f0c0ad1d8609ec72f827d1d8207ec7228ebf01c60b7c02d81b1019e03040b98ed11d760f8476481c903a23af4769807b0aea1e6c3ef84e324ba3b34337904a87c302b476182df019e1ec48e8925d0cde3b240e484631d7a46cc2b783e0acdf09ec1438e5e84f702b4761805b036259bc76a8ec9038607340e481d11d7e3aec75e91b31da6037403d84852cfa09ec868888b0ade0a0c9b58ec71d960b7c019918684f759bc76a8ec903a23b4c0e481c31d7e0374242967d1d7a01ec0568ec300b606c43c392191d8209ec3ce567d89ce138c76b967d1d9909ee0568ec305be09eab3ec3ff26d109ee13d8ec6acdf59bc06e96671d7d59ee8b4921aacdf3b44b378ed308f6486c3c0918b1d9207340e48ebb1d7a15d48d983e0acf30724764484185ce2102b3bc63f0d8e1a62b34d66f1da5485607180df04df3afc7228e5e815b3b24137918b242a06c40e681c91d7646cc056814f1dae59a48ea426f8f0209bcb36427385c20c1a137d6771daa09cc1378ec72c463b02b3bd32d01be59d690d967388f63b4290ac26d1d824cb413a8e5f00620d4406f92770f02462c76481cd0392485475d567186c63b22b37c1d11d9102b676481c3015a3afab36c2751cbd4cb61388ec6815b09d40e88ed309ce072475e8e5f01ba02b492d5215a1be3af2135d32d242902b606780c11cbe02b417282e11d8a3b2476392d1039a07240e88ebf1d7646cc769826b1d8200c493b8781231620a4445525ba4f220a62ba8ed08dc74a7c06991cf05b60bdc1768ec51d863b1c100925b24ba1f8c40d88288bc30b9c26d84f909da13cc3718ed31d9e3b3423c80e1293a1784286566b81c248c2b34c6950ade009cb32c4fb08c9592e0e68168a65b00c4886526181ee49828e0c4891da9391613a91c11d9e121c72251c1a382599494f80f109f6592c762932d01a6599e0e18ec8a65b599476182871daa0bbc76380e704fa08041718ecb1d82390401f82ab2b6a4cb41154e459d865994b258ec504020a1c76a91c101e205ec02280751d82390400d802b25ea19bc8d487db0faa08ac1408e44accb59948e0c17b008e03c48e05665850e3b547618ed71d963b44237827d2cc33b04720935883eb07d40a9565f88ce11cc22f83f71d95592e27d80f125a23b2292dd29f0cea496c76b41558012002c0aa530380fa0804981436d9d760db4764564585ba56d2b1fc1fd05c649728b3d16700c10c0e1ec929c840f0b741558303040e0a32916c4df245916e684a85b909c23b3a2dcc2e108ce181484a8ecf0a1a16e437055c783a21b1c6f0cde10c05086627c80850032009c10c95c72a521192986d30d243544361368ec08b7b0e742dd81d11af658fc766816f0b7a16040cf86c9221958feb1f839d0b7613e40e891cf1af63b4406a805909ba01fc3ce87d3010a18340f283cd24ea458400b80252a2958fe808802524e93ee62b782e701ea13b43ef963f0cea58ca3efc7db0fbe46b43ea90d1029e000c08391b31d92020c13e81c9239e3b040698ec505da3ee4763563fa5fa004613e8ec0801f003c008814f0f664972a98c00d24b920f641f883d0f6254c2967c66f0dd103ce07980d2873302bc05c84dd09be13847668ed31dae021caf592cf07323b1ab1bd16704ad491616f82e31d8e4914762563586ca3b22850c3ff214146c61fe91b0ac670a1c76a56318062)) (q (ReplayFast.packedGroup 6 0x39142448ebf1daa06d4056814f1dae1edc2de88430cd23b1a0aac02502a2117c23384650ade004475d800701fe053c8c890d1000256920a8c0111d76001c07f84db09f213cc2768ed31d9a3b3c0de807f03c246440088ebb09f220a476940f380223aec00380ff01e6136c27c84f309da3b4c7668ecf037a01fc0f08829239503ce0088ebb000e009402285b908ba117c2b7866f01e63b3c0a88e5f1c8a1a3475f81b504c607d4761415182aa3b1c90a80250b72117c337845d000e3b440a890d10f0e5604761868922a63b520aac0f31d9e00942dc845f003a011407d84ad248658b2079c0250b72117c337845d000e07840aa8ed31da201a472f87f902a211dc76387b521a203cc8ae87871d86018400282588ff300942dc845d1da2054486884770f0e37820aac1e1004a16e422f866f08ba151c2b780111d76001c07f8d7b037a137c8e5807b02aa3af4761811b0b0916e623385b921a21e1c8508e5f0ff23b0c0798ec71bc3485490d4a93890a11fc76a92131d951a4e6bd84e10d263b5a079c01d008a35ec07982eb24ae22546f08ece8ff3428472f85b921a21e1c3da915d08ce001c54987f91d8e02bc07950a18b721edc4218e45090e3afc7678ed10cd23b1c07985bd2bf11fe623380070ff20182549d5a70ff3001412845b988ce004475d8025008a35ec76485b9015602e40de81b503723b4c75f8ebd023604743fc8ec302a2119454982b51d9e0d7c76b84850dc63b520a8c0111d7603fc2b781509527001c012804508ca19bc12b87e31086143430286008ff302ac54945b980223aec07f814c81e716e40088ebb000e03fc012801d008a35ec069925701e6035407b8ecf1cbe3afc0da814d0ff2434403d80010f0e3af4030811b023a119c23c90cd1da92a4e0088ebb01fe00946bd81bd036a06e47698ebf1d7a3914745811b1cbe1614232845f0ade119c549921aa11709c47614de189ba3b5c3498ecc996309b41f78ec0915f13e42798ed30b523b32420c66f0dc1058e134846506a215bc975401182c6004476b883985f63b22008c16300221f0676385b985da3b22142d1cd243500460b1801102333b0c08bc2f71d91004690a85b902c6034408a8ebd00f600941428ed309ce045c72f80110cde19d48e0845e8023485498a8010822f16e408a8ebd00f6001c0b180d10232045c0128d7b09321e7623390cd0c1759cc76a44998f2e48c4420866f00663b542ed8eca850b48540038025002e008c022849909c213943e08ecf1d9a19bc2c190232b7a428414284671d96397c76a8e6b2cc21e043c4917b0eea216412b83050d4a0d44154864902ce0e04124449982c6046408b80251d92034406184988b73058c06880c3022a3af408c8117004a007405c81bb1da63b2480f8ed7093301146bd86e30b063b54865846482c7045475e8119022e009400e80451af6182c761849901a6035441c8ed70f3a3b342dc8ebf01f2498476388af03763b4c2c1846508ba119c0b190cb1da922be00e80450932034c2dc8ebf06be20e476b92611d8e138406a860b1d86045475e807b19624d0a2dcc8391dae0074022849901a6035408a8ebd004a06cc65888af09ce138444a8ed31d9e3b1c2c190230b72503493e4cb18f3a3b3441c8ed70932182c76181151d7a01ec08b8007004a19bc33a95eb08be3b5487585db090a12247698ecb1d9e32c472f48af822a3af40d9807b000e0074022849901a603543058ec300b61e84421879d1d9a20e476b8117004a22bc33786752bd6117c76a90eb08ce121476993971d9d22be3058ec300b6045475e807b000e0074022849901a603543cf886910721b8476b479d90723b5c272801d008a126406980d51d92182c761805b022a3af403d8117000e03fc3ce815d21d60f2c769838d037645d4976479d90723b5c2728493003a011424c80d301aa3b243058ec3022a3af408c800701fe0094232866f0f3a3784769483989321ba46bd811702320ad23cec05b00f606ec457879d06a2460c1e5838d25d912663058ec31072045475e84f909e613ec76981bb093120e60f0908a89333b3426d807b000e016c3d088390f3647347d084990b5213e4769449989b6009400b8499092e0fb42558ecb0882119c24184f4a2bf03540f080d3211713b476747c1822e045427384e51da63b3487595ea8d1f18fc385460b86d2046408b80231af609a42c2c68f0d2e1c2a003c0071af6182c76686930b0a3b5a349c0250046475434a86c306621a4a2c2c585000d182e00396710c151a4ea9196648d1b007407a915e8c17124c00382db004609a48ea8e668b0b0b8499643138d1a1a4a003cec305c63b147648313073a009400e8017291a46141738ed7004601146bd86c5000e3b4c305854727b6161408f460bab8e152c30140079d860b8c76282e71dae1b1c7668ec906260e7475e838d05be3b1c022801d05b646140798e5f24de3afc7dc8ecf017602dc07f80250c1616a497687bd0f82473441c886b093217a4003856f28f2119c13d43139d860b7c7638045003a0b6c8c28ec901a60b8c762802321160c4c7af51859d860b9c27d8ed69f730b9c76b804509e2491273fd63523853906233860709be210cadb4cb180ae137c0f0879b239a560a64ec1b72459178633a82e724ba1f8c421881b0bc10a1624290228427190c33786db004e) (q (ReplayFast.packedGroup 6 0x3b5a0cfc2550062459a0c2c2531dae4a7c0348e5f008a0784761819f2486034c7628185235245ec3c0967483c30bcc1298ed7253e011491f84db05d64a7c003804524ae13e422b8ecf1da6078401590c504ce084a0f0c0691cbe0bac94f804524ae3b3c23c81e12bba1e2c42193f285e7422c1298ed7253e01140cf924301a63b140c291a922f61e040348e5f2cbe01a427a419f85ce4a7c0348e5f008a03440cf925709f213cc7678ed31d9a11e4a4e85e10376080475e8ec91d8a0e7492381fb1d81094e94f804502a30bbc9254069ab7e09f41eb8ed7253e01a476780f5008a13b40698ec102a20a1c76a921503f6094c1558ec505e63b221ebd29f00d23b3c07a804509da0db641c80d280d305440348ebb000e3b240b991d680d30db476885b91c8a3afc0da82df00b60a1c76a9215253e11d49168ed300d201c430584e107ae3b5a305c2df00b642ba2dcce451d7e06d416f805b242a0a1c76a807f016a002c76683ff09e63b4423a95b7107e20f48e887ac86db391475f860d1da10826763921506da08241088ec107de3b121b6c4f31d9a13e476984fb1dae4854003826906da59b40b1c47902c50db60de836c82c7015c03f82e109b648cc918920500560fdc862411784e23b4423b84f9008a35ec763860b08ca160c5938ebb1bc21e048c5811702c63af404185b901a5182e1fb8ecb00660ffc7668ed108ee48aa2dcc5b91d8e1e048e98ec9018609b476080d5008a0d8c134907f03f2081c76245b9a21a00c406a8060850b485414244ada42a14321e5cecb006611dc27f805d24563b341e5849120950f2e3c588430f02462c23b800709e6412caf585db0ade3b2c7208ed30b063aec1e5814f26aa46ca1e5c0b9037216f475e43c188e23b2c27685da873718e43354399880619aa176c3f718090ba61418ed484b3148c2e78526833f4a7c90a8ec703c23b3c0229257030b48543e04155a4ea3af208cc19f1d7902be2428ed5253e11fc7658e5f00ae01147618fb9015e3b3408c8ed701563b1c73587811d92011494f80ab1d8e485417d9573281a425475f811f1da6389c229927c823f06dc8334119815e3b3403f8ec31f72397c242929f08ce13b427f804509ca046406980d506be126475f81b7036a06cc7648ed31d763af41b2927e82333b542728045018603ce3718ec8815f3b0c7dc8e5f08fe3b2c01984851daa119c0578ed70cea03cc08c8ec705d23b148d4917b0f02019208cced51d8619d472f92151cd61e243ba885927c20c12079c47f1d9600cc2428ed5253e119c276804501a6495c06a8ec700c21e0441391151d9102be2428ed5253e11fc7658e5f09da01140558ec71cd61e048bd88390d8e3b1496791a8815703ec2564011a53e011400882ef24a9004675f8e5f1d8e0044761883909b61a543744011907202bc05c80bb008a22241a88ec9253a0f2c1e6838d002246cc75e80ab0c0a079471380ad8fa619bcac040ab8172136c300937b0ade1694908888a802335ec1cd8e270c560ad2003c0111d76016408c8d7b015a02ac76180f31d7a06e4003807b023e1e7c434869510823b5a08fc0ad01563b0c131801d008a457a079c11b023a1612055c1551cbe02b433780f306a2004475d80251af6047c76480ab037a06d40dc8ed31d7e3af427c83db023604748b08ec5235245ec3c0879d2435047e012801d002e00440798ec9000e02b4337811902aa397c12c8351008a061476383d90782523492b8ecf03c24cd476291611d7a047c03d854721721e5c0fd84671d82566c22e418580223aec0aa8e5f023202b4337800701fe009490a82ed09f65604868814f0ade117423381850f2d0bb60039215023202b433793351d8a03cc76483511dae4d0c176807b079a54ea176d21526860c1c005932b0fe9096617682f31d8e3b1490a933482ab3b240a88045015a04640088ebb1c8a3afc0da81550d1a3b3c0f0866f1af60a0413e82871d8e3b0476a93150ede01ec76b8ebd0d221a2c88741558cde0bb413182f31d8e3b0c76292152605046608c8ec882a309d476141198232397c26d80ad003a01140a880d3239e0becb16415180e203d40348ecf09be3b4a08cc119015e02e426d80ad0cde004475d800701fe009490d846708ba15bc0a790d12b023b0c344860a8233017405c84db01e60d440088ebb01fe1e048c5917b029e15bc08c8ecf09ba138426f83991d9a3b5c76986931d860544764830301f9046601284db01fe02e40088ebb0f02462c0a7856f08ba011476885751da6046428e860082331e048bd84db003a0114069811902a302b4337804523523b248e78ec4815b004475d80ff004a0544232845f0ade02b476784871cbe055405c80af029e45a45494155804a054422f80ad1d9e121c72f847f1d9600cc008846708ca15bc75d80ff02aa3b4c0de814f21a21e1c0324155815a3b3c00e81551d8e40847644155804a054422f80ad1d9e121c72f84851daa004475d801d008a48540aa81b51d7e3b241af901f0dc63b5a056c02502a2117c0088ebb000e00740568259017206d475f8ec924de16e476345bd8066078491585091d9a12ac97245b99cbe0784233921b0f121e2c3ba884326c20c1212cc02502a2119400880ad1cbe078422f84670ade3aec07f81f5acf6053a056c02502a21194768845f0ade004475d800701fe) (ReplayFast.packedGroup 6 0x2a4c0018ecb21564dac337856f2b0243444454045a21a01a472f80b91d8e004407980d50186011490c878123a6045c76281851d91045e3c4877501723b1c00880f301aa425c76b8273079a53d476440b98022000407980c3008a03ec44a8ecf1dae137c76983031d91004600083512ce23b0c05c80ad1d7603cc06a80690fc2397a003ced700223b4a002c3272ba900060568ebb02aa0a540aa8ec900023b0c002836b01e60d7c0568ebb037a3b4c0dc8ebd00d2397c6bd81171d161612002c0f302aa05a43c091d3015a3aec0dc8ebd1d920004761800502c63b1c06a80c300d2397c003804524ea3b14886818583fa081a0aacec900023b0c00280f301aa01a41358e5e800b001c03e807b02aa3b12000cec9015a3aec07980d5018601a472f8007008a001476081fb00021e048e9917b04a20d440c28ec7040e3b140f083db1d7e229c03d815483c301a472f8045000a3b040fd80f301aa030c76480010f0245ec128835123a6061476382071d8a49740568ebb03c2458412781b91d79001607980d5030a3b1c0f283cd24e6000607980d500d2397c93b8169000200120f2cec903c200140b487810f1645ec42180f3015a3aec0da8ebf06be06f476981b91d7a031405f80691cbe001c6bd8e8b03ca094c2de8eca84a7014c1fb802903f2430c92e85811ee9079607980ad1d7606d475f835f00d20f8472f416981e602b475d81b51d7e05a41af4005830a3b1c0568ebb01e6035406280691cbe015c439879b230e4cdc3c091d1000a15bc90d925d08ce489a0f0c0ad1d7603cc06a80691cbe01f403d80b11d8a3af49a887e0830b3b240568ebb01e603540348e5f01ee3afc0da87e106a20f640b1807d00f655f20b1c0ad1d7603cc07b8ebf036a03ec76780d500d2397c02b887305e505460348e5f006603cc06a806924ee397a08cc14d22d24862056c18522f603cc05681191af605441a8873502c63b0c18a90e903c23b1419681e505ce3b5c362857f0e1507960b18ec302a20d4407980ad01aa01a472f8eb104f23b020f0c0f309d23b220a8c045000e058407980c302a106163c080f3015a03ec767816981aa01a41758e5e815b3b4476381631d860b7c0348e5f01e603540c2847708f63b3c76a8169015a0f020c2c1190b063b4c76880691cbe3b1c07980d5050a1f4441f81691d9e137c303850c82d304642c18ed31da203cc06a80f91d7e06dc30481e5079a3b241b294f482c7001c0229263023203cc061804502b605469508ec88233001c022963502d103ce08c80f309f2094c76940f382a2058c761811901e63aec76482e9008a06e475e8083037a3b4c80f8ed70dc63b548e78ec505be48541b687890eea56d413f8ec081e707840798ecf02a2058c76182df00d2397c003804502d20d441b6878122f6094412b80050cde57ac87e8ecd030a3b2a1b6c1e101e63b3c0348e5f02a24854b31921b1d96119c90f41e181e63b3c0348e5f02a2058c7619215008a3b248e78ec503c219bc8d4917b05e71e04175d0ff1da10786764811901e63b3c17480691cbe054490a804503c23aec0dc81bd1d7a3b4c041901f1da23b5c23b86e324363b542ed83ca83c303cc76782e902a201a472f85831da23b4c23b8607050a20fc256411982323b14174815102c63b0c16f80691cbe485402b804503c21e6c03f8ecd09e60baa0f0c1191d8a01140f082eba39e3b220f0d1d100d2397c02b8151242a0ba40b18ec305be13cc766807f241645dc27c8ed320ce1fc418383cd01a2046476280451d920f247af8351071a0e741288ebd001a22bc0c7411981e63b3c174815102c63b0c16f80691cbe485402b804500fa4cd43cd866f239a598c76583f702324bd422f8ed701a21da41e68fd91d9104660348e5f02a2119c14240f381e613b4022929f06d903ce0348e5f02a2485408c866f21563b2c01980f3204e20d2079c2eb09da0464337845f07d658340f08ecd1dae011407982e9000e4e5424a85a5095614841798ed30376066475e42f38b06187498d4295836a3afa08cc1e11d9a13b402282eb01e63b248e78ec502c63b0c10082e902a20b7c00391a90fb646b44198295071a148c25584970b4a061c08c40f383c23b3403f82f302a2058c76182df242a0784766807f00d2397c1748ed709da12640798ed50cde0f0476842f385d205440b18ec305be01a472f921500ae42e4002918681e73b5c27682e9008a03ca175ced709da0ba4022848501e63b520f0ced71d9213b417480691cbe05440b18ec3008a473c3718ec51daa1214825866f03c246a4765917b00661e04ad384711da10ba60a881631d8601a472f9215008a136c76491cf1d8a0ba476782eb05e63b5c85584e51d963b34019904b24ee12143c08ed522f60f5e33a91a885d30ba47698ec909c2137476b8ecd010e407a179c04505d6136c76491cf2c590bae1748ed31d924a7c80f42e99d92011426f84e709c63b3c76b8ecd05f6464a109c03100c21e243ba964482c7058c1788ec502a24854658420987ee00a20b1c1631d9e0114276929f01a5058e0a882fd008a09dc76a929f01a608240348e5f1daa054490a8007008a1a5427c84f308b63b5c7698ecd04ca097c0b4821302c5094e73f8213837a3aea0a8c1511d8d0786245948e82a30544174418588da48aa0a8d08b030a4a7c022867502a2)))) (q (q (ReplayFast.packedGroup 6 0xed45cf8985076a56b45c88b76a2eb477c5994b91930a0ed431c84ab075e0ecc3aa87e70d361d0444d88991146204c423908d10e208f433584090aae1bcc5a38b91286e0e4a5c8c5d30bd62e44a378611169a07745234b91a2862e423f3c6390cce41143f3511da23a56428b9cac9172a33fca218d4c9897103412a4c3983ba4c424c2c3b3076a1b5462589850bd62b246448b9519fe34ec0ee944502564fac6a68c0106fa28aa4c2cc4b0daa12ac2a187552ad60ed41d790bb0b7e1fb460e89930b0e4b4c1ff84f3130a1c5486a8c390db62b245ca8d4f180233fc09593fa98730ebc3f68c1d02fe0ed41d987550e9e1b3414b917325be30e28b9c17f037e18a461ccc39159232245ca8d3b03ba31c2625c74f0eaa0ebc8198c4b0c67552c2f5863298971b5469d8ac9206604841da83b31912312c5ca51698c8e54fa625c3af03ba4c446284c39968a30e46258a77288a314a10bc7070882308c10682170cce4da43665167a8362b228afd1df07223b443d991a8a2a71384283514ba25e4dd2607c1970b89046e08d819c8af314d42f1857897df1c7438b8bee8e532fb43948c0e9a6f343c69b512f826a04e401440d983660362656c5cd195932c607c8cb082a706d40a9511f8e4251526dcc71123e9127e24f8db8a22f037c90d511581de56ca887c5c72875443627095c8a1ff11e4b1844db8df2136a0f4c51d03d103ce1da80f2a05b03ec81650eb8ba2536224dc5c7093543a631c9488841f083caf850b9ac765922827c4eb209d42be0d095ba9e7f172479f4edf80f23b7a850c53b2c29167e077859ea12f17342b6508b89c25342192c7130649229e45394fea04f173c95e50218c7651fa7ecc5cb29353ee61979470813302649e24f8587ee550a7bcd33f17b93dd60b7936b09a93b5e36586d109f64e2a76ac0eb1d1d377e027912e81b303646ef4ed3827e050c02890529da306e4b014ecf890e3b360bc92f29d97013c09f4ec9809a0fe426484409d8f13aca474ec58392473a761c5cd0ec2189226dc6ff0e0e136a760c5cf0a2e10ac2684ebf87ee460275ec80b06b13aee2ee8e5e8a5314a499d4eb18d6e1242745d0fd092139fe36d93c09cbf0774acf4e45827210c42b4426784ce086a1f0c6bd07c1390620f85649bc31af49d84d7b847a35267e187052c3d344635a8880996717343124cb189e202b2656d617180b4acc29d8b6190e6433a429c7210a5a15e44299404964f4b742918624952704ac0d44a03887a110c02690b493ef34d40c18ad293e334dc0c18ad493c713c429349e1836e483a4d6cc7702562a3a4c2c70d0e5a101438548cd894658a42a5814100a2012496648af8da21b2c17a86e8914f229c2c99504914f27842c689e2912b01f48b948738c4a2d84314486d854a086a1a0c31d068121062e98f84907f0bdc134483d84024d1241cc5d326e520d602882909053447c1ac48278646223a3fcc5431f191fc64239503111d05a619d839302061e4c1c9816922fd1bae31786eb25761b323f0c0fd0e0a57a23efd289116222dc3ff8813104a47ac1e891ab07251f067d28c128f7f4ac489847ad98ea0df44e9479d8b3644c23cbc59126751dbe1ee86d0881f532464f840f19851bd631887250de902e631c80fd07364b3402582c501711da68a186e39162204c42f914a832f065c0ce81cb0b7d011627280448d3f017c22e46938032008c0a0412f818604ba0a2c34d02891a364c28a03025626b2345c04d1d2519a6a8e873e8c171d8c96c45e1820618622dec113281116e61d7829d1b26509a2bfd62723f1157602493928a4303ac27ac0490141136e02f8460895b1c4ca8f870a8933176443685ac892f1b4416b84f725e112566878d488023004424a86a30d42352a24ac69f1a99122e01382a705ea4d9222bc29d075e0b5a1f0d57b28c63d6c219949e87b3512c88b9406879710dc9ae43c18e9a13621b6c74f0eaa59621b5c7171a6907a60f4862686cf009400d813e86bf145c0fb4303999e1b5469542f38baa3482175cd27298634d2174c7332bd50a565188295299a27fa14ac59727490a164f689f10b2e27da139c63f0c721b02135c2e32669095e29d961e84ab04ac8a2855c84a7172c3899576849f10a4b0542078dfe3de20f2ccc90daa34420f0c35b0aea449a0c2d08123be0a3c0b4c7bf0319059e204946682c7059caaf415583a218020a8c29d0da1045e96684230052191c15280fd89461b42079c245027a0d3a05cc09f01de43ea05bc74d09a2469c26b40af847a4f1a056c2fb24d101a60878198808b0fb424a4011995a32cc65a40078dd213dc3684003893a399a000c0011d8609c4001400180023b241738ed701e63ee476782df1d8e01a472f80071d7e03540088ec124321e2c42182831daa11e402283030fbd011600080ad1d7601a472f80f301aa004476092190f0245ec8c58ec9016e03146bd835106ce0d840a982550ade19bca5b401180020b7c13c8ec6800f03cc07b80039d8e000476482dd1d8a0b8476b82df1d860d8c84b400181e60004008800306be137c2708ed31dae23347644003800201a405c80f301fa001c7668ebf015a3aec72f80451d86000c3c0918b22f602bc0b7904b0ade19bca98888a800f02b475d806909ca138c00340039d7e011476180ad1d7601a472f80b901e603f406a927702a2) (q (ReplayFast.packedGroup 6 0x66c1da8143130e0ecc3aa874f01d613a41e38f5f03da0bec31689252b621b3a075c3af02d23d242f9819b076a050c4c387550ea61d3c7aa862d03de03ac79249a1934226727aac3af02d2066c1da814321523d047cc8f5383423ef27a4c3b50286261c0b4856f07661d543a781bf0c4a18a464c81c103863e6403d8f711e4a01640838ed12b620b1c167859f21a2413480b8fe3208e07f43b84e6f83063e62670c53b219d337644587af0f1e12dc4434cd18306287a655c75309ca3f5c15a90aa897b12f426e878c99334b749244c958a7642b48674c2b83aa3d4a5b7c0e316dd2e461e8881f10421ffc44e8f4896e345149574b6f87260e440c381fd1ffd06fe3aa87530e9e4b7431481bf03dd2a7659c91df16552a1e27382e1036e076c8cd47e7a2021f9a44fd14323fa565a442d54107251f9e9a791eb16b11f967fe8885203115fea0e8b9e888f29fc2ca8a8684c3005c19b42178a86227a0b4c57f06f605a485d85eb0ba60ebc2bf8447042e0ed41d98379050a2a745c88c2b16e105a60b490bb0bee17d42f583af0afe1d543a98ce109461f9c5b7826109a24d2424182c7059e026c367828905f24072130c57f0a861d54ab590bb0bd617d42fb816909461f9c5b790ab281a1f941304c219f1e3e047c58f55111239ba5b7c4a316dd09869668261059e0a225b7c7550bb6121426847e7857e188c36741698afe150c8d0875507660ebc22390bb236647e482587e70d0a1a6c1da85d30bd60df410b87532bd258b41458c2102d247046158b6e98432d746558c2119aa33142ca8c988fcf15fc2a191a1075e111c85d91b306fa0ed42f585d3042e57a43f391751982325466d8cd119ba16549e75175a2ea334c661859719c546ce2fb87350ea64c1c96a805f0c7e40428d0c217234227d254eca9d279e2a6a8d0d0bb075e15fc2fb875319c21d541d7849f217617d422f511d88220952670c5430c7e57a498392d496df336c66a8a9b198a31b45b78c9908224474a394c2ba79e470a5b8d3cf16e105a62f5816915362e466628b6f02562e420b4d1a102d230ac59e41698bd6174c0b4863719c21cfc44c88a3211a21c48a18cd728e62a720b4c5eb0ba6150c2d2951725aa303c18c90450d3647043a091b311362264452821d0ffe204c423908d104a19ac19f816908122a74ac88cc6985730aca218a72a387335c54e9445198d47065b8920f16dd46ce18c91b319aa2a6c63681dd100146ce18c93eca343318c5a794431501461ea0a9596a3031d4c2c2836ea2eb103c5b68cc3185e095454c50bb8afe150c1d7875521761fb4969516989ce3de2793cf272261443e35d93aca02729f461f944518b926864b9812b138d261661d8a7902562d1a44fc89f0b7d1f7e19187df224d15fe2238217076a0ebc1d987550afd18d60958c388aff15fc6488ce50a864094af48d071a8e2b4c62d8ba102fe07740d4c12b2b2e3c2c0d4457f8a8615fc60d8c6b178657a47c6817f0ba6477c8fe91268aff150c2bf85d3217616fc0bf87ed0b0e307438a86350ffa268231ad08d238a1d6c4c286db262e30ba2bfc57f11621ffc40986351343128c4d04c31863654b498583d121ea0cfc5d4d58501c60b7c4fcd1a10f6926865eb8cc3153256645b646358a86171431a817f130a2d1c61d8bb514f231340959458930b565c8ba457fa24e2f5c3ae875f09461c7c36d8e67180d111e223931d088e150c1d78755094615fa319c09d027d111e1d78755130a40cc090874f0c660a4c218841f1862220410b83b50766268422382170a861d54ab583b5075e0ecc3a98b9113f2404c5398c13185a51648b48ba8a027085c4fc91eb0ffa423410b864705361b3436d8ce518971c5c3ad49f9876a0ecc5b88a49169e2dac38b81dd0642191c14d952e934340cc0908ed32c22174c5c889a113f243bc4e24985930a0ebc3aa94650a8615fc60795ef0ad530c64c283af0eaa150c2b290330afe1204a324b9196de2a6c6188c6d187233524c2c75520a6109c4c284471a2a0a6c17695a8930b1d541da90331da6584431c8581076a1d4c6bf9600888f150cab5912f1f95085e4c295ab088e085c8194897944a276c0ee89868cbf35149d38ad0842f150c1d787550afe261422384ab217a1d4c2b2843b0cbe109c44b9511042e1c2a44fc54321761fb444f4897875e1d542238985217a150c2bf87530e06225a223c985088e2e421b0c3610785111e3a7872d088d2e464c283af1722404c6258c3b18b21664ad68c26a0270ed41d787550e9e150c5cf8b770b32165c5b28b8d2a9617ac31287ed215a12147fc4c4b9722261425583b30eaa1d3c6258ad11a0a323c095931103aa0774aa38d449897150c3aa874f2026165c88795ad189632a2887c5d30bd62b046a3812b21df56848a15013ab5a150c3aa874f193e166c67c85eb1897443c5934b91930a12ac2d283af07662e448c08c4b1a0a31cc61d87e7063a1a6c3a08d0727da226c44c88a527fa204c846882502d1312e5c883af18963164a218a78989746045c89013196a312c5685013a3022e444c286d509560ebc1d98755055208f49e386390fce1a6c18e85430cd643bca508c0f184600aca2193ed15162b34569871927fe1de416e901282d30c741c98169230b06841e84169863a0e4c1e79143037605a28c0d5ad130945fe20482549723) (ReplayFast.packedGroup 6 0xb3c27189d68d1f52ec62f44e393a625d427189c08b5352ec60844e38a5e138a25ec1830d1d0b3e1d98c91076605a463e82cf097a0df42e983b30b5214bc63a82cd150516a616783b5097a0df42e983b30b5231d45a88a830e2e0c740c185ad10c22194431887f103222d43178ee926321dc6145952e8b530b3c1da83b30ba616a23b3ca8d0b3229fa2d4ca8b09c72d5c0c185a8897b05a41d785d3076a0ecc25e838909c51b160c1852f0d1f52a48f545b3830614bc1e344e3875e0ed41d982cf151616cc5df84e3177916ce2d98c75059a31ba2d9c72309c62d4c3ae812b040916a62d6812b1f622182271c52f030616b443288192b2e2a7225ecbc7151e307c5ad8c8118ee26b429781830b5a4eec43043c7a5b6477a1b0cba52b322ce2167c3af0766306a166c1830ed10b2604e842d06bd0b0e3e4914718f903ae3d68b5918fe4d3c5b8401380260de407541b9825630f201ac3b5075e2612009c0eb0eaa1d3c009862d0c4a17c41d7816906da066c1da83b30ea60aa41e180352bb205dc0b8817b256606e2130cb2914b204ac5d541b98ade3d047cc90551ee23a6c76880e1005e43443c380612cc6119c823857d0bb60fdc35690cd08860064130415b966e29b40958be6825f014c3319224806b1d3c1b683c30eaa18b40ea86250ba6066c01a812f15ea4f3c60f412f976a567c8fd8c5c806b075401a812f23f63e64acf89f0825f04bc5fa8e6f14d904be9e78a6b1cde2fca01ac035178e4f3c5e2403582ee4acc01a9123269e3d0201acc8116b631dc4d68b70802703ac1bc80eb075e05a41b6819b00260ecc1e18f98802703ac3a78755006a4c8c31492dd02fe05a41d783b3025e056c60e81b909da017496883c705ee004a0adc15b078506e627692d1183a124c368412f81d61d3c3aa8035264618a496e860502d215bc82d81bb02e23dc460e8ed100ba1edc826886b0b52138c2f440d9845e08ec014405d8e9e464c1ff862127920a5c36686e7031500d601a861d00f604bc0758169076a036402b81b900ba3bac79595b1058e0b3c16693810b3e3f347d98fa91f6e03fc7e381fd006246d4b11405d81d6187401a80d9037215bc06e836100ba3b6c76887b521a245743c382c31e060b2490c8ef485870ebc1d996231dea3c1c161826d07863bf47868ef880bb187407580d900ba06e41b0817d025e05a42b783b5075e0eccad882c7059e4e042cf80ff237a015c03d8f71209a405c7f190471da20fb40fe80310f750d861d783b302b605b41e18f4083730174090858302f9036601a861d01d618142b78361097a06e48688ed101b112f630280eb0c3a00d41b0810300f605a42b783af07661f443e687b11da212f40ad817307863a6a25ece6d1db656c4167859f1ef63d847bb83ed00761d9c13a8f6483731814075861d006a0d840dc80d9897a06cc0d081e301c603640b98edb059a3db225ece7b02e63d720dcc103024200d430e85f300f603ac3028169075e0ecc02c81b9097a16ccad882cf059a167c1bc83c31ea61a3c7e68fa90ee23f1a347c1e301c640a22d9c17f075e0ecc775892503c6038c78191ff1e0d12f60dc812102fe181425e8eeb124a078c0718f03057e0b2477e81fd1de912f6090814b02fa06e430283af07660b1c16782cd06f209d41e18f53097a3ea43628fde897b07f40fd8ff486c305a42b784bd1da21ec486887d106c216cc0bc8e63058e0b3c74681fd1d0116ce00082c7059e3cdc0fe8f3086c30d8425e81b9020e016403d868f02f23cac2d986c581c6078a347ce632b620b3c2cf8eab1d021dc475245b380f605fc49295b1059e167c7a78f310ee23d2a1b0c0d902f200041668f3c81b3398c1668e96806b03ac302856f05520d840d181b301b21f3c3e88035005a1ec476884bd897a05b40bc8e6c897b3c6c0b98e6886c318742b78605011205fc1b08ed11eba05cc0b68e7b124a401a1b0c08902fe1ebc25e878f02f20a0413e89251f6e49ac7d4412f81d60ed41d783b30eaa0aa42808ce10e9e32b430e92b3214218140bc859f0ea60d8409744e98346401a25ec7b121a21f443c380d91ec639ea1b0c53b0ade1604855868f06c23c1c75f84bd1cda3d7401685b2897b3b443d887d101b23ef2097d371026a42ac09783611f3104be29d8753253e537a075c1690ade0ed41d783b30eaa1d3c15480eb21424acc670813f01fe043408784bd1eb204bc85190a50b3e13a47d18e731dca33747c3412f8c4a18b42f9812f078e3e62272c6811b7112f61d982a9076a05a44c380eb25661394097874f0eaa428409f810d09d218942f885f31d3e0ebc1e38ebf00460d9c00e92c901e2496403d811119c214ec30284bd19561ddc9778fa508be142e31f8db8897b035424984bd1fee1ba43628db8897b3c1c25e80bb1cc2415425888870f2a210c2854777a06a3aac838906b00ae422a25ecebf0eee137425e4ebf83723dc225ecf7d1d6606e425e4cab8ea60ad4374477780f612f47598e6d096201643bb44bd80ae00b425e905489d342a464a44e5a566428409f8111021a03fc00e8ce10a7615bc3aa87530e9e18a431685f3214642942cf85812156544415a86371d7e12aca7382db09ca3d747e68e7b1dd601640dc8cab2581139603d81a303663b6c7878f171cc6139406e919083df27f409589a681d70ebc0b48f490be6))) (q (ReplayFast.packedGroup 6 0xf441e782df2242041c07189f9029d017609283af0e9e1d5401583b502b60174959853b19c221cc2e981b880bb1d3c3aa83b500ba050c0e085d302ee18a20e0c12502b6070202ec15b024a01742e981c1876a0ebc0dccc5b168e0814893405d87660fb41da802b0e9e1d541c5836d03721b6c0b4862525ba070460e805d0d9506e61f683b5075e05a40ad874f0eaa0ecc015812507860e547a381b90716174c1b6862525ba18a40e0960f183a0174368439598ba2d24102940683730ed41d7816902b60b0c09282a90e3a06e46248b4b187e0c6c889852f22821ff43b9869b0c5e192c9d68c54837315bca0388b1116622dc3ff880b104a30c45a3415b875e0ed409092b3130904b65a481b914f5049616183b5005605a41f68125075e2ed2092c15b072a174c096812521de29ac5f981830f9a565a092c12d0c0a04849598124825b2cbc52082cd16690496092812b09c62f940d0889e824b0c7453188bf117a29ac5308717228614bc092812d116222cc45b887f0ffe204c42f8825067a16ac1e883cf07e62dba1cac74f0eaa18a40ea839502424acc5998a6909c704ac5ed818318e10e569888b2f14822cd40c191470e2e1f0c846910b238a1d6c1c983950db61bcc14585b109261b3a1f6c02b02d20ed41d783ed09c62ee40adc76d02424acc0ad476d966e0c745368bf50306471c8f544e387da05a41da84e3071226cc3af91eb0ffa47143b691de8ebf04849598f4c8b430c8c3ff8813067e477c090818325661a32271c3ed075e316a1f6c3b30eaa1d4c3a783ed0ba6138a1f6c02b2bb21d543a783ed19c230142f886b50bb50fb61d782c30e72004c30281690ade0ed41f691270e46567c98588b101c61ffc409875f0646477c94491211da21edc3d8885b0fa216840f185b32af22e1a3afd12711621ffc1c489a1222626721f6c3af005605a41da875f07da0e240a1475f84c21d7c5978a41165a060c29785ad10ca218c40c88b511091d7e18e875f14c22f6c0c183930f9b205c40c8863116e505c2d6475f82560e244b843ed875e00ac1d983c3058605a41da87550e9e3d0c2f9819b1e3e0fb45d68b2914b22eac297875f0ffa2074422834307a2156c32d81d5250e2ec431695b1058e1eaa3afd08d22161d7c3ae85ab0db61c7c2498e6717650fb6161802b02d20ed43e68a63148247ac3fe88030ffe4234885884b103e1d7c3ae83cf0e3e2984170852f0b56156c1f684b3106d1f361d7802b07660f0c0b48f430be6066c78f8183071226ea3e0c5f309751db6668898a878b1d543a784ed07891da60c18cf102562e22362c3d123e247b2346ccf302562e2a272caa90b322a5a0e1d31107a2207c40e87c5211a450c0df402b86f200aa0dfcb89228e2952015c4e50e6a05a41da83b30eaa1d3c1bd87c1028600ac0df868d0c4a18a464c80c7019e057c0e184bb132630741b785470a8a09d4ab1825d04ca00a485580552b6222ba346c5d31316287c50486c5136506fe1da8f4c80570ed40b482c309ca0dec3e0802b14621c5c0df85d3228622dc41283d1130e07bc0d08768837f0ed4518873507661d543a786291932057c0e18993183a0dbc125827704ca4eb4346876d135500ae27283b5076605a41bd87c102861cd41a887550e9e1f342e98629037e3264063815f038612ec4c98f1f1e320dbc2a3854504ea09c412e80291cca3ce401593c28f9b1f348778a07131228740c1852f25b6565a3e0c7350a7642849598121027e04342c385d30f821f348778a308f9b26c44b782cd134d1f065d092b3024247ac3fe91c513161eec50f47b5803a04fa271c4e30c4913961bc84e48ecf009400d81468a2b3d6c49244e5875e273a167cc2f0daa3142161c3b3075e0b3c28a82c30f6a1d3c3a98755076a05a427292b302420aa43b3833f0ffa20148e288a50f821f344d68a8c8f9b0cfc40288a510061f243fe910b23da2a3c64091470306075431485d30b5a1bb48a047c1983e47b457a47b586320c6c18e92d717491d9e1d9874f0ea61d541d783b502d20b3c27282a90ece2bd43da8c190d461b543e08c108ecf0ecc1d78169059e4acc090874f0ea61d541da84e50a2a0b0c8f587fd238a1d9c3e689ad8f7631fa492d2d7110f0fdc58c47cd859e4acc090874f0ea61d541d983af076a05a4272851505861d9c8f587fd238a1ed43e68fa519121f3e36a8c6a8f9b31843518c7b0f77060cacb47b58d360b0c9d647678d360ecc5468767275a2a223b3c6a30daa29fc7d28a80858718fc1678ce10a2a1d3c3aa83b3075e05a49598121215618b40ea8c1b23d6200c1618a8a8a2b0ed41d98b5689cb338495990a10a761cb4aec850109020fdc2c390110d021394a88813f06fa05dc19b862d2502428c36844e38e5a57640e089930ecd0706314817103823262167c3b318e60b3c3aa874f0c5218940b483b507661d4c28a8c99019e07040e18993183a1ed43dd851709c51eee1c5873529560dbc132818a8f6b1cb4aec876780be121435a818a8a2b0e241d983af076a05a400982cf18fa1d543a7862903aa0aa428a87670f6a2bd45ac934f228e1f1c88095788f6b16646088b4d0353060c0d4451582d20b3c3aa874f0c524f240b885148f5b1b9c73347959a2a529a3bbc485236d14563a787550c4a145460e84e388a6188445742cf82d20ed41d783b30ba6) (q (ReplayFast.packedGroup 6 0x77406d828f0ba6070c5c5428f8a76585c597928f2caa47ec1e8814b0d36166c410858716be22743988207170a50cc5c140db838205a41da83b3040a2d4c0ee801301b63c9c5c5420587660ed401a81c1040a0a3c0ee83b3076a07041668b5a851f077414742058306451c3e387c30f961f24424910b10ea208c0ef83d116a20814147c5d916b5081630885af0c26166c25794d683df07040098169076a0ecc01a83af133a269c4d4899f03064eac3e48823223506360c68f1c83bf165c95741c180260ed43aa8a4f0382166c2cb8a4714963e9485e828e83830ed40098a4f075e290c1d98a450ade0aa40e08a410646421c8fd9299113622940ef8813104a42048ef83cf05ba08120e0c3b506f225ba0c6c19d023a009416d4035825206340b483b5006a0b8c0e081ef14990b8e1da818d025200d44d141c1876a004c0c6803513521ce49ce81c1136500d61bc803481b72e042cb8b72806b063406d83b5148204a45968169165e0ecc0098b2b1662077401a81830b2e14bc24c8b3685b71cd408d819b27ea033c0e4918108bd0b0e58c80290c8e4b5a147ca510daa2922100c0152c0906ce1cb81ff036616ba0ffc49305161eaa0d9c5d918ed06360c680db076606cc0958a5b06f225d20d9c129076631cc0c6c18d0242036c3aa8fcb02562f8c0c681210eaa3f2c0958379140906360c681210eaa3f2c06d81b30b2e29841bc897a8367004c09087551f96036c5328aa306f24ed20c6c035063a004c0b482a9031a08044698ac50e2e3c9c9e791310bca1efc8c381b31136229440985a7104a0e440ff83cf05ba038c44a4201806a05a4009818d03822b4a0c6c31d119e23445598abb1e4e4f3c89885df230e07640ef889b114a040c0c68813104a460c1c8961b079d078e0579166838317649e741b98d461a8455e80af157d00d609087551f9600d20c2d03b1695036e3aa81211f960ebc1da80db1309056e0908a6f167204ac7e58c1481b7004c1d980db02420ed43aa815b1f962d54639415b82d20ecc06d871d076a056c0c28a85148a14bc8f2913d0e7e0874328862f11362a24423909f0cd506160958b5682b70ecc06d8c7302531d54b104125a1461b2a06dc3230e3a15bc1548125210e47ec94c889b1132561440988070f5e036c840412586461c7409080130ade0ed43aa82a91f9604a4409908123be0494191871d0252204c8ef9121020642043ff8739034227cc0ad835b101620841e780e305ba0c143fa87f30fee1e9c8bb87d3233242bc0f194a3149604c401d944a82b706840ea810300fa1ffc0908059029656148d5817d0f5e458c3ea807323322d74a25803b03fa08ac3b581310ca214e43f8412986461c74404881f06b20d6c1e88ba9079d04961e8928f10423b4440587af01b70d648d6805d85c60804147402b85ba0c12009c1690ade0ed41d783b30552181400982c300560fb4092805d0646056c09092b301b61c740dc82db03821ffc409944b2102477c0fe8103224204a41b687df10ce02ec0c2436d8382204c8ef81030ffe512c84081fd00761c74191838f072a567c1b685a6872b1d543a781d50c5204c42e987a32512462cac2438f83821ffca258813210207f438e87550e9e14bc2aa87f106da075431485d327324c2a1b6c71d06425954acf84e70ce21fba16dc74f0eaa048495980db07860b6c55d84e515524c4c297855506da066c4fb83c71f2a174c23f862485b715bc3a7875502424acc0dc871d078616843af812b0d1a202440f889b06da0f440c18b67079e1cf40cd81d52392092c17e869b0c5a3b9c10e961d0b3e32842378f9483731d543a781b905b6295c5c58b7b030616cc8ef85d3102618a440f940a85b71a6c38e86050382204c84091df051604a45258a4d0b3214bc523838f0c5e192c52886650f5656a4210842b037f13dc254412986461c74890818303420c84acf9169251d036e09092b30e9e1d541e1856f14620db40cd81bf17462e2452a890716f21c8c09481830b6615548ef85d30bce17947ca88191026189431490a30b3e22dc40f81d51f2e3b843ad83d3096e036c170878c837f06fc684812b15a906fe1918723037e0f44638959f103e20743b48813211a2ae484085a705161baa0dfc3230c0a075431485d3224e4c2c94488b101c606d4ac288130f62477c3e8876903c5056e09282c300ba0c8c3a7875507da05a42b783b502b606fc19f87fd0ffe423440391c5103e42048ef938f13e21c8c988875b224e54b41e784e705ca2f3a0dfcba3171229540c191df102e20643e488b7037e30ac893415b824a0b0c02e832302d21d3c3aa83ed0ade0ed4154871d020e06e40ad8ba10382204c8ef82db03aa0f4419081c3251e20842e9814b1016189460e835908a61ddc33a94f717250b6e94f83230ade18a431685d30be642540e1930b25120b6c071820593f23b420e0c7550e9e207c45883d11856450a0dcc71d2caa1cf40ea889b113218a4409908d0ba6477c8a18a5703062e2a0adc2a90ade0b0c092805d020e056c38e83230e9e1d541da81b90d46070410291430ba618a40ea83d1251e207c41088131016457c1ac4205973202bc5ce41c1864622c4459881310160d648af835a83730aa42b782c3024a017408383b516c9056e1da86a116c9041e38e832325220cfc3fe87ff100e471440f8b6723be) (ReplayFast.packedGroup 6 0x1d4c3a781b303de0b8c0c68360835320a41e8418d871207c40a1874f071252ec0ee81a9059a04ac1b689c3136a060c0c6436d8a5e16542ac884d0f9648844e742cd871228120d4c1dd063606a416689c6835314bc09581a9067e270c9f3880286c30e244c342e382d20b8c1c4897e85c71d3c3a98755075e0ed406d81b302d20b8c1c489fc85c71d3c0b494bb071227941da874f0ea61d541d780db03660e240a18129025607bc07581dd0766004c0f885951e5507be0b48013075e0ed406d812903de0e2450b41ef8e9e1d4c3aa81b303de0e244e541ef83de0e244c041ef82b60e244ff415b830604b6abc87fd238a565a075c013076632140b483b30252036c01a83b5075e1d543a9874f01d631fc5428c17036631bc0968c7b0d1e165488e412d81d605a41d9874f0ea61d541d783b501b600d463f81b318de305c54281292962317c2ca917f27d103ae01a83b3191e1d3c3a9875507660ebc1da80db01d606cc63940eb80260ecc09483af0e9e03ac2ca812d0e5a1d242d4815b0d7e111a0adc183035255e430494d30ff904b62a78035002605a41da83b305522bd45468183025a44a43f3886081d704a401a8169076a0ebc1d982a90a9e1d540ad81ef06fa03ac57a41ef83de213440293d723d627020f7d3d7255d056e2a7815b16e207bc9a7415b94de056c1b082dba5524aba0f7c12b071225d2094c3b5076604a40f78389133d07be1d783b50252004c0b481ef168e2e345c381dd030626bc1be81c1166506ce44081b305b50b360c181c083670df43968293036657b416642db9f960a4c0d98367059b120480841ef876a294a0d9c72d0a7607ba094c3b5006a2e7a06dc035002605a41da81b302522e3c5c480db0bb22e8a06dc3b5006a06cc1d781291692036c0b48b8903060ecc5ac8013171e07743bf412d990e324a094c3b3006a06cc6478013006a06cc06d83af02520b34627812d037351645db412d875e06cc01a82cd125604b40dc89d0859b04b40948013006a05a40d980db1872257c6948183042a2fec0dc8a24842b444c10a91de851f14bc95791291d52156c2ca85d70966196c01f8416825b04a4009803502d206cc06d83af025a313c6238c3d03ba0a3c40f83d0851f14bc3ff884706864abc2ad85950812196c61492bf18a504b68f587fd0ffe471440f95970306446c6944129802600d40b481b301b60ed41d78755024204ac10c81dd025204b43b48c7084333f2c67d41ef8a02161a0e0c81123bd06e63aa87530a763ee40f740db806a036c4c481b38e9e344206dc03507122b4201ac1b90366036c0e080350432166c14788ea83c714ec0f1428f8d421a8c14783b319190a3e1d980af1911078e2b282052c2d06e60d980db03820c7401a801302d247ac3fe910b238a06e40f1828f27fa4504376871906d6060c77485b10516124c7da8d42851f05a401a80db038206cc0dc81e300261d5434d929f0d421a8c1478599059a34e467b8a231a2a07ba166c0af1a750a3e0b4803501b607040dc91eb0ffa471495a87bb06d5078e8f58805114a200c3e4879d13ee4eaa0dcc0db006a07040d9801303c606e49fe8ac483c7036c01a81c123d6201445281b308ce166c3ce87412292078c56741b381b6070401a856f0eaa1d4c15482190366041c1668c39051e42f41498fcb1f4a0b6c17182c312f10b8e46b86d511910b6e52f86d514cd0b0e20f8431026a0b0a147c53b118a29741478976859b036c01a81c1036647ac40187c9043205a416d922105990b6e01a80db043250f455242cda87a47ac3ff881f22362a820d9c21901b600d41d981b3287a318463980db006a07048f58805114a1ff48e2816907660c743aa829308623e9416d82cd05c62a2463d818307250b8e36a9433125e31a431f892485b747ac40187c90ffa442c18e83b30e3a4adc3e78a8918f6319c0c19147035a182425b85ae859b2f0436a8bba851f585c0f7856507ee3ee480841b382d20ecc10c80db038200d43aa81b3217a31820d9d43d23d61ff48e2910b063a31bc54181830365086606d8035038247ac3fe91c5002605a456095970306349a0e1c093232e46920e0c3af0026313410c83af038200d406d81c30b2e30ea0e1c3af27e2070c53a421983820ebc06d8035076650f460a420587ee40420e0c3b3075e070460d41ef8a763f2c89783f70ac907061d780db006a1d543a981c103de166c5388fa5217a29cc36a8a7683df230c29d89731f9604d409c856503de226c3ff833f06320c6c52c873507fa0b0a0f7d13114f9070606d80350382070e0ee8b908383166c0e087551f960ebc2cd81c3026a14ec2b281dd01b600d40f782fd229e0f5440f88210ffe227419f83430dde1cf432b8205217a3142102c051040907be3aa8fcb075e166c0e181350a76159402881dd01b600d43a9911b103e20843e287ff113a06bc889833f06860224377821d0e7a0b4c32b81ef040b2e9c28a8c2483df14ec85e841f284644bc10c96168387270c7d290bd138a1b544e641c1875e1d5448c8fa5217a24720c2c6d5185d036e01a801302d20ed41d783b30eaa07040f780db16862ce45a08185167e070c2cd8b3b1f4a42f459e86d51689070e0ee83d123f6208c59488712c2e174ca39418583ba165c437818481b70ed40098b8d03de07040b483b507661ce401a820516a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33a467a43bd877a0efc06949fdaa6e4df24fcc9cd24c926fe09e89be93e317444f285670aca108c89749e58ba214fc842912f086e15b2320c5cd0e0a19044e68441219d1a2e268868b09a92736b098566936b42842208ce0930f13b434f45ad926a261c49a86a30b5a0de44f445ad88a624d42d689878d3a0de4517464d8a5a163499d864d113516b61bc85ad13992466087819c8b5b16b41bc8a108b5b24d41bc83390e6653f44c38501136a286c4f289cf14660cb429a85e313e2217c36b85ad1232265a4f8c5e311621d724f2c535126a53f432688b11466275e2f19142930f261c1bc83390e66275c4da933b1132286ca6e8a3293af0de47d38a048c9b1ffc18e91e10c9a223a4e9c52b26e927361b889ae930f0de44c349cb944a164450849c58dae28f24e1c6d7164912f629a84bc9383107426849bf826e00a24ddd085229526e62c68a00936f107c89741e9a9d207a24dac71120663b4c31f95109367402c8f0493586f228aa469c3af2b110ee64bf857f07560ee494f801111a6235c1878934936316f4a3045458a8a537a4bcc10f028125de25080b68773235c5e68cb712ee226c3ff857f12fe234c1dc8b65063624dc19e43b9853a46541d58327270e43741dc9207212612749464937843a573249ac29d26c6568c31f86d1232a08ec37284a10f8f0eeca4c457f92fe2f344bc8cb7126a0044657857f0dae2be432b87c72b4524d68f68899114a42344038825195e24dc49a8c6116ca2a54a0391270dae54b41e883cf09ce06f40ed94ce935b1b6c10e83d88dc755bc2ec81830dc526a629794cb23d5269e29d85cd16c24aca4cec5cf0c5925fe4bf8cb49317178c29a898a930342348e291270ba6477c0bf937292ff25fc4bc8981184e32bc2bf8a9513d2268c4ce8ca49347060c4d0c6572391267e2e690d8933b14f42e49033026a303c251946493174a2c32694be93032f34613897f196e2a548f6932f1136174c40991df02fe060c9b98ca492ff32d464f8c2712f232dc6578bcd0646262c2bf9229152a260409591130b1a4a443fe8807238a25fa4c5cc2712f232dc5e683230e2e2a545b2812b2281260619187170e7e4a5c44d88991026201caef897fa2be2d9a135c3230e2e0fb484391fb113622644529123036e204c403882509ce42041ac83cf01c609aa4bcc38113d125de39e91ed0e3a2f424bac6e50dce034a4b9c6e509e6399a4b8c16f1ccd25be17e936292bf14eca6f492fa10a159a495c30b24a507b606280cf03d9249612f9300862b1a4c1a7430d862a0c3248ec3dd1e0924660bf8fac920f0d94af145fd8bfa170a10ac1830429235e65786d715f1234e64b86d5195d234614e946902a1045e08b84372599233ea9c80ed062d232650190fa918b23141ce95e8918b128c07e86cf0c7e389a461cf8d0e0a172c25180fd2bf6170a45fc6b12089194e3198653005122f604093810052421444fc4232b292216290813f245e050a08cc0df02312206283829d02a21b3c38390dd01550ec62e783b090eb164487c4873869e1c249ba486f8b924022433d17b0f02569a42dc5a50951213603f807b1ead212612095ae906f552484045298b2214a2414c42b21d1208e21790e8902f4c5c3828f8c9023163487847f7854a0e9a3f3c53d0f311f7e58e86d919b11f4636586d105ea57f23e6c6d519a91f2e35c842f0e921d3484c47c78db60f623e1c70f290e4f6a3ddc7112a2215846ef47a7960a2c442c68b068f47004c168479d81064ef23c6c74b0ea21892202c4f3080a05ba3bfcd45195233e23bbc01305b11db603c807f1dc51dae69e8d191a0243b46a847698306531a3afc3af07411bb638d8bee8dd742142b5468fa9565582346d12f0ad119c638586338a961524014461389c21432307c62d038a18922efc6390baf1eb445745bb82a213dc78245b58c724eca2d7c593142116a6abc8cfe8b4f42246a28d1f0b1234122d0cba1288a341a2adc3b515a22b4c53c93ff14a51566857954f05c5149e323829b0d99145683f86cc8a0f0ebc14e82d48a03163450244e5810a4e32271c0310a0d12de2ba8ed0896703040678526893351ac69f44478c8a191c8974417a1f6183c7c643f38e2240da1f6d087211e501a1e9d01118390f1e57d8b0b0b32165c57b439580b2016c7b34393808658aa1c7c5430b0d0df64c3812b135d0db64db89bf0b1a26e21b0c3c3291a41b2171c02f01ba49da166c0fb0a4d0b0ea4889ea851f0a74ad442198b764dc42da856683df1c0c3838698837313549af84d0836706cc66d86d9163d06ce36b8b00831b1b5c36a8afe82d308748f041298536191caa840eb8536086a06dc541027d00d62a086328027063401a8ad1002600d40b4818d0252036c1d780eb189e1d540dc8cfb0366048410c41b39a52060c4af821517f606cc51341b982b634a2075c169031a00d4699818d006a0ebc075818318b103ae09481b90256153c07581dd006a05a40c683af15261f1c3e191011092442c0f7929320260a3c1a041efaaf2311a0dcc0eb03ba00d40b4818d075e06e46788c3d03060ebc01a818d01d630f46388128837303ac0948755037207747e58121262106e61d7818d006a27443aa8fcb02420ebc0c68035125603ac09480db037206ce29d81e31f960b0c2b2418d81d604a406d801302d20ed41d783b30eaa) (ReplayFast.packedGroup 6 0x151681f8545005132c682592f51f4132b697788ae99570a442b4499998be266423884691d6d2666753847720c926364c689989953033c8b64ca1a096134264dc0250885326662f8c8499273df48f38e6c990b0ee465a4c5f98be3214235846d1d713216759847320e9320697e925d05be410a61ed069187a3ae2512c7090a7e26fc1a745058a0a2892369c16f0da531fe0b792511f41163e5098a1d0bc628d2161c58f0585141628289f48b1f52442c74c778ba2135a63ac6851ccd27ae1dc89ea98e3494436546d3a4a21b4a637cc6f1d0e11c48004c6f88ee11a47414c69800e1b32633c16f0d0a3e824fec90713f90a9e17a82a698c31b34367808707b9317e834906108f23a9262ec05115413156028844298a740c481e4c4f9d12400c236900e989341a475c846d2c1a41d2623c0250036050261ec46d204641d25c0c71302420d1c5c04c3989da0b32618c4ef0c5130a627c921e984f09b4a3d4c259a3e34cc2f18d568b1f289c2c78a12983f10d428f42f383f62ec40d242eb85e6344c6a385e305d50bcea6182f305d51dfe654877f193d19b635e842f0cd921e643c873c983353a43134c178c1e47a260ac593141d2ffe28b8bfe98232b240c18d2a981f565c8c291ea980b1664a214bff9ed61adc5fdd5eb09a12fd68b88dc11f8604d409c8f5a97bf515c5ef4bef9b8210d464d82470dd52f9629d959497b730ec2c68c4097ab32fc2c88cba97a333ac2c98c9e979f040c41e4a8fa7ee2a3a5c1c3af1fde2e0c8974bc7a3be0684b2a4bc5a2e210d4b0f949713c92efe1d78b8386660a641d390dd00d121ce54193c6846b425c5c1823510e525f65c889e892f725ec2c6897c977b08dc3354bbb8c6e36e21bec37d140908ae3ea822a9773421414c9300976f1c1c0794983930650844ec4b8b88c21006200856496bb1c245c54a5b8d7a2d724dbc63714b5234639c897e8c27039c30947298e361ca22bcc7210af101ae233806a87e300fc1f846b9a54a26da31dc3af11a1081e35c8206893f172c24f44258c7610923b6c07b0ed92ece29f90ea83c31c840f04537821614da5d8c2df21c1125e24b86cc919b172c4664bad810236ba08bd2a5022d01ae23c806a9757172cb14441981f2594a1f8c3f108312e966c795fe95ff5254a4c4a9f8d622bfa535c3af1749272653585970b222a7a4e3c9c70b1a27225d4c09b27452e9e44f89be974b4374a2e4ba38e0253821fec70b07fa1584aba4b9d9706433a256c7130a764acc850813729bd107620e842d09592e4e39c8a4b0dae26423bfc7390efd2e462cc8a04971f1c4ca4994de97170ca44df83cb2a3d2e163168294970710c420f89bf210a4dd25c0d4470e152dcea728a2096bb145c5ae4b719a9e1a746aa4b6f99121a746464925924a42125b0c4530a012d7e3b181eb204d14062808a1096bb10ac7b54b5b97f2165c5f14b59959a1a745644b5582ce300434e8c0696a704ac8834a85950a53da5a8ccff0b1a345a5a6c31b16112d2e5c6859716ed2d2638d871d17d12d1629f90ce96870c6c5da4925853224925a0c16717c52cfe16f95e0967b07248be4b3b878607c40e94b398cb24d6259ac4311663013c2b64b2fa10a2cb409f8029083e1baa596c5671c8244ba24ccd0b09312cae38e871917fd2ca68f0944b17610efea2483be96232ff42cb8be6862b0ca418a47c787561f1a530ca6105a12c2609592aa950b340c5428d4087731ce41dc4b07948240ca582c6d9132d2c064fb8c5a95ff18dcaae4afb8b36289257bc427065226fa4afc71112bd2bd636c8bd495ab4d6c5c34acf8ffa201c87a4ac18c66064474c4abf8d46353a55dc40d19b12ace0b38c00955733fca228ac8954b53540024a018b322802551c0c5062d2a86a888140953b026c26a4a9786c60a2253fd091174116b6842856482cf16b434d8639275a3fe40b38435085e29fc3508af90db2325a53fc5ad0d3618e49d6929f1ff2059caab946314fe10d466f466da19e19b429f86718a822a0a1fdc6d916d9059e2d6869b1ff218e49d6867102ce340c58586a1193e10ac36c8cc282cf16b434d8639275a3fe41fd8a9d0d422a5c2d6869b1ff218e49d68aa10856214c0b38ff8954316b434d8ff90812519c6514a9d8ce216b434d8ff9081235541fd94671a392a5e65b8b2508562a4e36c8ce490a72c4c36c8cca8ce316b434d8ff91df6090ca31863907f61c3c94f873329061b6c1fb8b190ce20de450d8a11140a28cc2f1858d10a52a3eaf58ec0951b18cc2df43fb87f616b2544d63d14092a16a228acc87f71cd4387929f0d3618e477d8ff914fa4eb4a318a832b9646c41fd832d0fa12a0e1218233005129fe31b843b14051dfe2cd877e94fb1c3c31c951694f71b646634a758b2e16346644a71a53e1a6c2198f5b0cc9297e2178a5e94df44ec2ab4a6b95562a8a531c7352acd2986a2082d494bf1a6caab929f0cca1c1431e868c884b10943324a5d9fb2180252dc63b07a507ce06280cf03e52966658817c94af44c445288251136204c3df93d9079d26e64dc8a0e949f2c2436c8cc0949b1a8c9db49b7a06626dc8294a4b9442165c5004a478b8e1d5a522c08905a9126624c8d24948756e43674a418a7a1724607810f0b89288e38285be943f0304a594a1788620152503c9cd0051280e38890852a5127fe80a88b0877f)) (q (ReplayFast.packedGroup 6 0x40dc96181f704360a6c05b85612191096651a898913a228742c781832a3502de0b780b683ef28945d3411b86960d1c34d8713062a096434086850d0e2a8438580150092046c34086871542012416c921682370b0c4bf8e9305b2046c12984ff03ed09661a58315068e1c4c6e5825926c6485a12cc69b26c609643ef42c3880a1b2a12cc63f1d26046c27f93630afe07dc129cce9131907de3a088a11062332423e411b8b9e07dc26880490a8a05ba079c38107060dfc079811b050209f413a84cd0d82094c02080110e260964161834f25961c243818707065215a40238c2305b21f42161c3c30eaa3f2c161905c84b31b04020801100863b3403a80c1194e45b41ca82591461133636082530eca0eb419380052596010c03a80c12b1a34a212cc57f00221b0457d81f11fe241e478a90411faa41d403c82b713be2784845425384b20eb41938005008601d44bc94ac82370e0c079837f0702046c27482530d8224942e884cd105e157c825916f148632ac5db86ca84a70d2c12944e987060dfc3b2811b075a03cc274800504723452274c3ad04a511564ee898884a704f436084550522133208dc37f070207c41c180f300221b044f388971fa903ce1bf8383070203cc143827d04ea046c12c82530eaa0d2c1f9c5671f961c04a71425386fe0e0c1c080f3050e09f408d825904a60d3c38485670ad217440238c6e84a7046c12c92cb12fe010c1a38075017e4db46dc87e282371d941d68327000a010c03a80c120da043c06081992b1a25e2079c37f07060fcc129838101e61d545c740f386fe0e041c183f304a603cc0f8897f0eca1c4c31f9037099a20bc10095ef11ae0fdc01487310a7636e44df804d2066046c31087d105520f0c73184e891af25fc3f1c2c31d110fce12980f307060fcc266882f2bde0fdc6e589bf1549133628f847519090fce1d6838306fe0e3e3b283f284a703cc1c1837f0702094c12cc9e71d1225fa129c3830702279c0798c9906fe1d943898dcb075a0c9c1298231047e1d5c12c84cd19b6321212cc76513ce32648888cbb190a317c2599023004a34a2129c38306fe0e044f380f30e260c9c1d68005188e3a4c61b8c8518be30e425984ed20460a2483690d50b0a043c0cc862b071d080e034906c81e719bc1c1837f0eca0e04389828304fe09dc0798cbf13ce3a5c1d68327000a311c749820304a60b644f580491d0e330422e42038eca1c4c3378cbf1d2e001474983ad064e30dc4f384ab0eae444431f89eb29ea3a1c12c88d703e23a4c62389e70d3619bc3898c53189e324c16f8687219a14ac101865f07e33f1c7e8846d1cf5080e0f88741113622644238b8117c60d4c1aa888f040649743ed87e31056206c1f889df265e454427386e087e33f1c1f88fa893d70e8c08781990966331c4f54e9793ce0f0c7fd90291fc63a6c69cc2df03f649748bd87812c4532fe3b28cbf075a0fca65fc5d108aa2e3e1a589259f9640cc1618d2488ab17443b287130ead03ce13f828306fe0e0c1c0851f01e6279c21e8d3908aa4d8c3ef44558786331a079c4550fbe09fc965828307060dfc1c08713171e372c19380f3124a4db48644b8f8a3e0f0c4bf8b8f0586141482a4b8fa59614ec65f8e9704020b640268b8e9d2f21bc34286211ccd32fe29d8713068e32fa74ac58b154d3a4e6238c549d2334ec58bc6d7162d34667a08e9b20be41540179152973b04f45ce49418c8e2502513d539062d16b609e85ac84b73a4c68c843c800f001c12d821a8fcb289c3f24d1988861bfc2454a439486100c3228d189a4b0f0c692494192820f7222ac3b50fbd100e8258a43080611544574e8d8c661702744c3c31577398c82e440f881e2aea743c0d128313a0ea608d46848309041cd4449889a1122245c48b19f5329e06180c50dd12bf6391875b1d7a22ca563cac7194e4eba527ca4f0daa1b5c57e4c2589f61ba22d9cc250b6511261ff8449115d3a0636a8ce289d33e747e08e9d09d23c226aecd5d05a139ce224844d115d39be7f190470cb2417210bc5eb042d3186b1c8d04928302140648c6091c7250447142a78da20a9c3654e6d99d2265a5b8cb711aad2a265448a309cd359045184b3babca24642fc8b3a973b42145ce4e658c06189a513d01920560ab478449dd944e07744ee4e639b5e28c2730d0471d3611cc82e4e4193ea1b545154daf8d4628aa6a1c6d517ad2bde3838af70cd52a8e0688aa2998f331c74d4a4388be4bd482580d1148534e62bf8cb492ef108c4bb83f2822f045c3ef4d37819a030418b4d29833241b261bcc37247a0e8a692c5f91416416a68cc4632a661b4a68ac3f30fbd343e9008d2e8b6734146058ad11a6616cc62c4d0b8dae3002684d65d0d1d31863228c61218a1ba267dc4a10da133de67186d51a99339e36a8ce68827104c6824cf5a346120c26c47df831a1f7a679c6d71a99125668784951a6e17546914cf1964a2c5c5858f69162933a636b8a2a99bf07442c34cdd98121cf266dd20d08e92aee55d8cfe936b33841fb89b499a312843d54ca99952161a637c2012925313e6378c4e98a7314c668847108ee40ba668ce9508d23a42629cc531d2d332651584111409331e82a846d208d33063988681154132fe39890e493330fdc86a44759332317c23d846f08ea3a8a65dc63f0a89326628f843d1931) (q (ReplayFast.packedGroup 6 0x7ba118c4870a32085e513828883df33d40a0c2892a7242c44ce8d24823710b44ca40eb874202fc1e44005800a1f7a05fc3a103920e9a002c3810e2618fc19380a5000a08fc6e582310a8a0e0c05b83810e2618fc19380a5000a08fc6e582310a8a27f4136827d075a00f435b846706fe0e0c05f86050a2e173c22694d501d60ad408e906d074e030436381b881d712ac31f86991a321b348b0955e817f1d940f891110bf2282c44b8fd281531b1c10d40a5807a02940548383069a0d1c1a580eb1c320a0405f40eb86fe1c4c21485d10282134426c92c3094203ac8d140a9814a0a041a680a91c3202fe0f787de81530294767803d014a120c38983810c7e00f4052806d15421c044bc95e90e620a04038834d0d6e0e0c1bf80a9023602fc101c5010b6502fe1e18e6f145502a6090809f06be134c14a85f9092633c41758f12814b0d2c1a3834d007a0e0c1bf8713015202940a080be81d703ac4df40bf8d6e0dfc2268451017e147496189bf01d618fc12f821b054252f205fd27b0a4a0a2405f825f137d050628b8765206d045e3b28756814b02a4389837f07060e0401e834b014a045c720863f0a2e233428c876525861d5c59d84c31dad045e229803c81530d1c01e8713022e04dc09e80a9083e10a42b082b51e0200a429387de822f0dfc052834b069a18fc01e838307021c4c62380a900a2317422281410956233400e81171752125c14582970e620f0c35b846708a21a4434b80d305122cec17e860504060db4a84912d138e085a101ce9b20aa3f8c82f84e109c5045e0528381188e014422288cd0e2618fc62e87310e021a4c1c1834b068e0d3401e86b706fe0a9c12c84c7093a0a243ab8d37144e1d943018b6281533ac401e40a5868e0d3401e8dcb014a045c054841f137d045e31f825281530294028811b1b960d1c31f803d0d6e0e043898c470d2631744bc844513621c04af480a881e71b5c58540b78a0228c2054c34b068e0d341bf87130a9a16141448d370405029608d834b068e0d3401e86b706fe1244054828904be372c31f8713089a114c8ea8585137e153498b87de807b0e0c05b80110d820e041bf833904d20294020828104fa09d400281ef022e0f0c7f28f451e1240ac7fe9049007a0adc0fd82290fae1e4425f8092814b0e0c05b8269190a02940798239076a0d3c383825ba09645bc36540f3870602dc1348c85014a03cc12d823f29e24acc906425b800a045e20194f0814b09a41c180b700221b041bf80a504720ed4002834f07861c1c148904b09da22ba052c117016e03cc12d80a5234e144c00d845e84b71f7c2e78ca0822f0e0c6428383016e1b0407982c304720ed408b825b05b10b0e08b87de85233a74824846d20b109a61c180b701e60e04389834d068e0d2c13480410086434c7668075017e03141488e930ac24b2c1ee86270e16160439b4291a096117c23184d3136a311a134c0b701e60e04148907f04d2412c8b786ce84d341fc1348ce109b61b4a134cc470d26117c068826885230d341c180b70d8203cc1c0828905220204806804905820c2c65e8c690b9e191432389bf1d2655a2148c383016e1b041a68289069603cc1c082911e460b5c14d82c31d260fdc4df42c388ae25fc36082c285231b0464282c31d2601442e6829112ee3712161c11704b7493423a41178b9e412c26b40b7816e09d413e828107020a1c079838306fe010408b81ef876a0b6208bc713022e001412d87090e0607bc37395fd008219bc1e187e51cc625fa12dc00500821c4c1a7874f0eaa0b0c02383f304b50b0e31f82c306262e8c2b5431392fe0f0c453905d20523c1c7f18daf056e2c8a161c97f078618fc33787310e1625cc2be8b2709ae59dc73187e4822f0104389804321a60d1c1a58ecd00ea02fc060811702920b0c12d8561095a189ca748a412bd25192161c0c5018202fc38982c3095a414c73242c38c7e311c86a8aa0822f41b44bc8069021e045a075c63f04be03aa054c0fb0152529418b42598c7e1f6418986cc84a7097c436411b864e372c31f823926c63c1414e831121ba25d205bc383070228c4079811b04a602dc95985cd0e264dd41f987010e1209b434f83c5069d094e1bf8383070202dc2bf825307862e4455d425384a6046c002823f2419094e08d837f070615fc05b838104a61c4c6e58327000a11d4118823f197613b40b7869f0d22399a08dc713068e046c28582590ac205bc15a8e6684b30d1c1bf811b0a160e0c2bf80b701e61c4c23a90cf09da1c0434f411b87060e0405b837f0afe3a4c08d825387862e44730411b86fe0e0462380b71d260e0c2bf834d023609c49b1857f1d26398c1298cc920d1046e6e58347069a0dfc144811b05de11d492b902d053a437208dc63f2a7a3c1455140b784ee09fc14180f306fe0e0c1c080b702364dd429f92b326d225c210bca130e52096208dc11b0d0a001473389710c42129c0fbc5c7042d046e00281f7068a1c1c38187090cde1c4c95c811b05b20274a8f868526c9046e08d87d083ef00141a783b50cde18fc245811b26d2399a08dc97f0786094c7fd90291fc60b7c0fd925d17623c1c2628ec9198d02de1bf8383070203cc13f8277068e0d2c141811b016e1904b2e81f704360a6c3ef41f78b9a1c4c51289bf0b5a19fc1fc86ca816f04f4389863f0a16) (ReplayFast.packedGroup 6 0x27bc672482d865a1f7c2f6c4571afa3eb47799363132a005c0e48199105a16ec2f684a5144527be36a896f02ce140438b91ed0dae226c3e287ff108e27bc1968a0b13f9287689c9362941721b45058a4f142704ac1a1865b2265282e22b8fad011205fc7888cc293fb26d45408a3926c60bf43bc49ef92de059c8f688a5104a226c40987ff0dae1b544da89eb0fc6318c5a79403182527ae8f688a5104a226c3ff8a8114e629241e783d127fe478407191be93c3169431049df90121ffc32b944a92df001436a896f16da26d46358bd7128625e418d86570c9647941ec901b297e2f2c40091af0aea0b84273810b26a527767d389d188a6332a4b7c6d5000a350c38e873d113622943ff8813104a14043ef89b518d60f3c4b787e2936b0e142808e4093632c94a278c0c933f1404436c8cf1729190e323886c818f005c06342678c86099a394c56f0e51227e3228cfa8f9714fc44f4207840e1f2a2adc3af0ab52316002961c8a6f016429b464d8e36193245ec049117903960728c9c818f031c560488580922212329c0830ca5230e46288c28bbf03442ef499581da2eb24c4c5990d2525e636a8ce492ef204c3c94413a3da2264846889b10be204c3ff8d3b059e47ac090903306063044b0c8ee92ba63dba150c29d1afa15fc1508017003621bc254870708263eb2254c1510b7612a2492ca990d26330a48acaab1a7516a68f6889b0ffe0b3c2d48ac891af1c444cf48cf8daa2db2041c083010e170a28ec51d160523366118a8c912f0bf49ab4849986218b2418c6db2b391f9636c8cce8d1b14ec34647d18b9a078c3e847e3985e2db46078a9884bb097443647e18a6a563a092ccad03da17c431384f102491f5e5808e8284cf0cbc13347cf8a763f2c4e687ce8fa34acc850853b0f9f0d9c531813e8edf27b42c689ee8e6f34d49ad8d068da731149ad8c3a8d2f2b545bb43fb87f62b62349c12b255a3cb439d4687994a102429786818256532cacc467f82424462320cb0b2b3228f22fed141264e0c745da45bda2260cfc9f78be28b672bec4f445af971a166c5b245ad8b5e27a22c7c183170d161625193170b96054445784fd019e17f224bc3af053a125a2c0c75505b115fe6be804d08ad140677d86b10a01153639893da8a8b339428ec6d9164914162519317115e329c27881b88a030e6c31c95af04b513a666786d91629130e24984c289c73ba41cb8323166513362cb8a2889871b6c7d044bf8ec6291a256c59926b5122e34d8efa811b33140468b0c88fb06f47bc440388062baa20ec29b092d07be90b8e9103de165c67f421b8e16086c8424413a1ba0662202ccc30db22c2a201c6d9185d0ff657286d917ad0f263578c66878b42543164395872a33521dad4311a010eb636a8cc2838307740e043a78b9a55121d0cd3d1596077464543958b1233321c1cac3154e162455843818d363fe21b8c2c316450db6a7390b486970a74054434789f23a2a1a2c7c121290cae2098ce286430a6c6ae43158a4215743164313868e0ff2161c6d919c50ad601485bd021a161a150cd7d0092115a148c491089e1492134c50513d1097e58289f484b300a4253876e84a72f442c685991945090629e84a3175640ca11fc4fd115d08e627f90fa846b469c2684231938a1b5c0c18b1484071b5c57241ef962e1b5c2cb8b0a83a7314436b8aea82c7477c0b19080800b0dc4002419d8daa31b20b1c28b02fe1f8208dcd3d180635446458acb1a5a176472f40a9874e02fc034403d8852573a003c3d10642207c36d8813266256a2002c00523122124120863904b50016002803d06fe0e0c38981630152485c1da80070eca40dc67b40079e460ed411c92cb000d02a608d800507020dfc0548239076a0672003c235068e04f45ce83dd0a4e0a6c003419d94660aa451789db14561a74a199093265e1b1444d88a50dba1b7c4e781b7102620941e7943f01c6245448b919a82cb2bcc36b8c8882c70e0c1c08a3101520ed411c8383023600141bf8c0902c62dc439e889b114a204c4128c5b192250fc6064163800a3024054811b07020dfc51781632c821cf444d88a5102620941da823907020594a1f89bc82cb0e044e7416396de2f0c60d8c7319121cf484983230c62226436d932f0ee61f3c2e9852f102e31f20a0c6d70d3a2c8208dc0a9064e0dfc11c829d26c60c2c53540a9870239b2052c05100920d7a02ac6d7132d00161c08005047202941da834f065600f419492c30c7e1134014806d1c820ed41a787030e12107404e8054800b00f405280050fbe18fc35b838107060dfc38984290ba22ecc7d2909710de15ac9618b5d0eca07c42fc87010a8240dc0b294d5075a0f0c0ce81d302361b9c4ba940d0132134437586950151046e31f86cd0fb21a62002c7df02c61b9c1bf800507860294337803d08ce0e041c184530d2a046c13e8279246e02dc7fd8f4120523a6c80b802f10ce46a208dc03d0c7e029400281630dce0dfc35b82310c7e122c961845306fe1adc1c183810236547c1a7874f0eaa33d414490b1119e2e1426a84a30281058e0b187de833703ec5134163800a18fc01e86b71cce1b340b187d90e0659da0b1cf01000a029431f803d0d6e0e0424593171cce1b343ec96772a0207bc91b94d5019a066c0b141ef807a0e041c1837f069e1d3c3aa82310406)))) (q (q (ReplayFast.packedGroup 6 0x2c046a38eaf1a4117f6351864907723e949e78385139510b634e94f71a62315c4d18acc818f08341d886a309c6192494f83b9061217f431f80c7085a0a74373889f066a523404e80d908ad10b62fe86a30c920ee42168453211110b639f889b0caa195c42387370d2e1efc36940c78c7e172c41c842d0946127c3d68e6701fa0a6c01480c712ea503454e45fd8d3a2a12184c3b305520f3425586050b9e1d8c46b8b5f0a2e1d5c0a1837d1b4a0c3c6ce80e70612570c28744e387621a8c106864909c617f41dc8fa50fae351c5d08d210b2226c23ebc4e30762192410686a30bfa0ee42de8fa50bf20bac94f87d70756209c4e587cb101e093c897870901530a940544827a262226c36b86570ffe2b64a258ae48faf10a4324824f123219540e982311f3d17f62fe85a115a517f61d886a30c920ee42fe908908a605022d0c5a11a8d17f6898889b0dae1ffc56c864115c9138e10683b10d4619241dc8b5f00a90ec6002896f07622e8427189371819138e1d8896f0766260410685d111ae2e84a7c8c0d18b617f439e80bd0242226c10e86511026217c4138fcb061e14ac3eb82d12bd20a2c0bf84e2930325bc4c0898f076208344cf8985126f24dc05e499f8b9e4ae486c86fd0df21b9a4c7c3b11a0e53e4569812b0bf926165368b110d262f9a4c0c3b1174125be1d889c2922b1b5c56c48c38dae2b9a216c09d085a4b32418d61910624b1a41cc4a302a218ec38288c28dcf0a7477985bb232a0eea1d8c005076116f6251853d1f4a10a479f95e9039629721d8c839041a1b9c2e885bd076247b444c908d1136204c3ff8717112e0ecc48a80bd0636444c10e86510242223c187936305a20a2c8408c450a6a3f2c6204915970e55bc5c64897a3da226c36b820d0ba21ffc38b8ad9162a02f418d91130ca204844478fcb0a6a2c4a41cc5bd076220b68f68899211a1c5c5f88bf90bb21d72373c5bd076247b445188711136217c42388130ffe245437383b303be02f4889821d061e4d8c16893311309077e5298b8716ee077c5c645bd841a47b444c908d0e2e128c2de88391e7d16f641683b1122a083425191ed1136211c3ff88970e0a150c0a8877121122d1c4c285bc912f47b444c908d0e2e225a48aca6916662f8c5ad8692905b083448a863f0fc614f44164915841a172c8f68899211a1c5c2828705112f3e3441cc5d30eb920b610186e7a3da226c3ff86d70c822b620efc59703be4a4c0d0903a87630834373882d0b9e436437c87630766426c3f188d7076247b444d88470e2e1924187838502860df46d5827f0d6e4d8c1dc85fd107120b610685cf0dce436446b83b10e7220b241ccb870bda2dda416c2a90c920c3c1c2814306fa36ac6ce8277050e09fc3608d991ab6365c2338031167d1f8e98b8f8d0db632e23b8d1ed1136204c849877121011b9e10683b10dae08342e791ed11361ffc44c871715ca2b6432089d30e22182c575420d8c920832321c29d2b461b9c075420d800a08322f6c41109590836106886d0daa08ac10e87390bda1a8c8718cd317ae0ee48f2859113a1083643686d50456087439c85ed253e1a8c8718bd715320ee48f2831b289627743fe8cc30b9a2cd41069085165a27d2106c023041a257c66585a919c917b6436822b043a02f46a142cf863a2d0a150c493258d08ae28087e3020e33620e0c3330c85041e00282cf020e1f8c4da85010456070464481670fc614043ef82a126c60efc44b41c18a021f8c08382cf0456059c4cf8ac90bda1c6c39e889b0ffe217c0e08c5123d6048469d920320660c0a2f6c7e30a02345a115c2cf0a0220b428087e3059e08ac628810702ce1f8c28085ed15922e6468d831d0e36450439e8121113640cc9ba881310be34bc2958705030616c41cb849305161b42115c717059e059c39e810712de1f8c280822b10722454209886c922b14043f18c5090732264846889b102629445568a772b2e275c8a1817f10722ad22f6c7e30a020702167c005059d16a6846880703c10b3e1158501020e282c28087e31a9e14043f18c0110da0b3c68b85a91822531c69545a9a066260409087fd2845104e44d88a50ffe204c4128c0e845714043f1810703831ce45a89172820f00140834127916e501a083c96f0382267c28087e304561b6408381271a9e0a840b387e30a02104a093c379131d041e2b787e30a0227ac3ef82a11a7630046288127020d08ae0e092b3024214043f1896f0db221b411581670fbe353c15093fd18a108ae95981210ade1f8c2808c01020e1f7c15082ce838324540e081670a021f8c4cf87df0bda16a46a741c192de1b644f74127824e077418d871d03824a3c0d4880103022f740fd822b0f5d24563f18501122a21b24f7c7e30a0215bc4f589ef10da33fc600812b2b32041c3ff8c51103e28724f7c7e30a022c724f5c7e30a022b224b7c9b50a021f8c64443b780260eda3f1c00513de1f8c2808a0a8fc725e436b87e30daa25bc0b389b523da27ac44d88a50ffe204c41289fd1446303c6354a239826446c61649fd93fa2d3a3f1c7e312f1274e4e991ea8fc727bc28087e314170a843ef47e38daa27bc4b7816723da2294412889b10261ffc4da87e323da226c3ff88990e2e2d3c60993fd13a74784090865113a6563a4f7c00513dd27f688d8b6a8bdb0cb42f649ef8daa) (ReplayFast.packedGroup 6 0x211c3ff8a12936320944028819181d268e123823700512686080934a870727241c14395872a33124cfc2df267926563aa93e2931f014c217858492df125402e849992de126468d418b831611d22c2c20b000a0922282c5cb0b0a14124c5cfad0e0e05422efc7ab0bbe48da269c42b073618e49fb88af0f56031428884d300964d1a3e1c53b084e10ec3e1498582de5834a7884d0851f0ebc31c828f053a10e444f8aff291a0bec07542cd80260b3416c48319136226442f908d10612606342925092df12646874937804a1902231c01719350c4e389831284df118c23080c504dd24662e887de920346ec1a148d7845633da0d9c22b036523460118017049123260b390929187224c41690ce912f1594213912e912718f45de482d8e0a35fc842482786ce4bea271d06f0d7214f400c90c309c51fa606c82d28faf18cc7f046038b9a26ec84284270ac906e628b85cf1966183c0dc8602884343a4ad78a7d08422a0a3b8c63918d11cde358955a882f18e420b86b12ab9105e12b84168da740147d04417886a17445fa949704861bac20b912e884b1ac431b84252ab119c63e58d490ce2587a351c639262d19562798ed686832c340958a3e835f0d9c7c240898caa0d0410e82d905a2022414581af1e161e4a32ac7fd100647143e48793035e0a2c522464d86ce2eca094c32f0251192e18792168373031424e85130371036e12780a501b5190620d84410ad117f64ff911e8b7b0cb477945a18096469a2c7c16f1eea135a1e9c64507a5138e9408d5c825308bc09442358ba208d463b44cd9f1a4c5c07e95e9143e072c272449b9f1a128c11f444394ea2f52216c04f04910976196825c83c73e942e881e2883b005401084432ad9105e92893648777173cab5849b01a5036e40780db049d0ee68428b2c806b17340028fa50852203c127835f17fe00d21aec64708390d6e124820b23ed0a1625188c8847f08fc365426b894200a2118c4cd1411089e2a18416841b35cc4498d8c84074d9436682a50051060624e83ba82831ce4142405d800a0172093c4090cb9031e2e889e51659017602e86a30c920ee406381270d3a4a7c106873929f20604101822704620c6c0a083af053a0c2444f821d28961ff4403835d04d62dc406c83350c8509ae154831b20362f2c1ec94bf100206d436d82e109ce038cad18967233505060a086d7162a114c589864b0cae16f2118c0c700ba049c94f820d29ee1b5c0b18ad8844f017432480c7024e4a7c1068b550dae058c572420380ba1a8c32483b9024e0834251883920de080c113823115a6168468390251f4e3482118c1411cce1b6ca0383d9116208943ff86408407083409388390405060602e81270d3a4a7c063820d191a1b5c5798163875e0a741848643113e08c2093c18109c61c7402e86a30c922344063820d0b1e058c31f842d024e17f413589f7134109ae34e869b134609ac50d84531a1a19342c88cef06b6349a2fecc4508a6192c32b8c410b7b14d48d741278c7e4c5c07e86db051616f48408127102a41bc88095991a0d16f662d909108a641bc5ed442d983632444d18c7d262e03f436d828b20c5058e2c7818109c6017434e820d18ae10b40b184a3102a2c1c88095991a05138e02e84e31665163e0c0805d09c60c6c38e86a30c9223441068b5915a629e431f8127156e114c4c58aae824f058c093931689c71a8c32488d10d3608345aa8c0d176a26f42298beb0c9a3ab45a08bf906b710a4a764181841a0174351864911a22ccc529818129ee2d1c5d08b870306531c2298b7c8303128ca7b81811742399c093c8190db6049a118c33501b1089e36b883915b106065a381630b1e477a02ec0c7041a01740c08231044e02f410e83091385089e063805d030208c438e80c70e7a2264403831b06ba1b5c4528825211a083405e821d0612271457988ef044d0c261d7829d26c6115c44f8081013a523457f8e87132908c65298ba10e3a1cf445288251132423448a82a916ae240c4808227a24e0f3ca038a8707a10606606820d018e01745998a69178647b444d88a50ffe20941018227025647b45f18839105a06045f842278686087450e418182424acca6d8bea80bb031c11882a90612138c38e831b26521cf444d8899114a204c8468807104a16f402e8bc718b61c741ae83cf280e0f4489390f501c60b7c27381d7124e466a02ec71d0e7a226c44c8807265202f4110822718363244409938f06361c743b8908123be2d9c1ad862f00ba060444785370fd116f6063871d0e7a2294412889b102602f454583d1079e038c53c83ef2101138e18484e314d22ed4606841323d9138e0638bc2861308349d0873d1136204c59984e3168e477c2c78a528463031c10683090e7a226c45287ff1026209411886d70b7a4ca457985fd147a56645e38ae9112e2bb22fec64902c6074a2deca3715be303c56e423186121cf444d8813041a2ccc2de8b470462477a2dec81309c7058c5a340eb853a03aa1d8c5d3102d0c2638b871d1185031e00294f9041a0ec435184e30c924a7c1dc8309018e1c442e884291f4a16f417585fd053a227c32a863f0dce1c243818335291a15ac04e8ddf08ad195634e94f7180e35046988acd1a3a0c6c2948eaf0b22068495b45fd841a0ec435184e30c920ee418480c70b7a3e9417585fd1a6a)) (q (ReplayFast.packedGroup 6 0x2e7a001c6e5000527fe0fd8c80933f119c62440078e46001a466c083119911263228448928318fc4a0434986922bda4c6c4671319193e94588b10c9e40524c4cdcd1f951de638e901b043a1de2433c03110ce267a4bac21d0a011de624587788c57059c8f645bd931233e21dec3bd0b7903ae1d780ea873f18ac1cf4971a2262e621e0c227092d02e62148fa50a2e433c05c83c10a7a46348ee8c18920b17445f7487982ce27fc6a948658d42094a420c6a1145d02a62b2856d0e1214fc054912e820f12ac0834811885e0e023f1c0bd135d1f46089870525c11cee966853d10de21e4af446a386ea0172130c26106851a5e1a693768b5f54d433344c38e3e4c220ffc18303fd126e3e58a0683bf1c4c98241b992ea568a05cd06f037102960ef82390172140405285de817316d40ef40a589262e8438b8239168e02e45c380a516ee294c0c18ea910c2219444e88190e7a477c51a42398472077c1bbc23d092d08e60528b7706ee26bc2cc82530472077c52d83fa86ef02e40ef80a506ee059c1c094f9081244ec34b4377814a02e40ef87411136211c34b84091ff209fc1cd423983be18e40528b7701722e1c5c68b4b146e09045d042278c72054411b82471b26129c01440b983be07a405c850083d3128c0f481df0d461b6c53f41e983be02945bb859916963b0412941df844e07a45ab8b9503be2df40528b770b1a4cec44d8847285e2db4451887114a620442048377171a08e499c4377972a077c5be80a516ee163499d889b108e4f341298a5310221024113942f16da145c87d4227972a077c5be80a516ee163499d889b108e50bc5b6805d114621c442f8b870d2e17b4204825309862e342e78517147213420f4c1df16fa02945bb858d267607a45c68899109e1c6ca288ba083d32e540ef8b7d014a2ddc2c6933b1136211c0f493cd16c907a60ef8b7d014a2ddc2c68b952676226c423942f16da2d7c4d741df972a077c5c681e9044e094c2298b9b28662e540ef8b8d03d2089c1298453173618c438c8905114221ec36a8b6d00ba2e844d786d715b20b2422586790db6149c014932f0a8e2102113c0a516ee166420887411136211c36a8697204a2db20f4c9011729077e0f48227172a1b545b6805d173650cc45188711136217c4238ba1014a2ddc0ef840927a60ddc1be4227972a2e6ca1988a310e2226c42f8847014a2ddc36a8b6d0b2e181439c8ba10eca1b5c56c801303be102434b854309361be488841df814a2ddc2cb8605044e077a0f4c0a516ee165c5ca805d02ce1b543a08b6d03d210244518871014a2ddc2cb863f174209041138b86848314bc41841e9814a2ddc2cb8b9500ba059c3a0889b108e1b545b686970a8618fc3f18ba0817308f41fd40a5814a0fec05c85b5172902e646780a5814a02e43e581e88173241405c8b9500ba16bc5c687d10852541c4b840a58b5e2e3448280b9172a01743e894fd16fa09045c38167086e0294a83873b1136217c51f809d122928fe63b8a39892641ec2f18ba0814b029412741e981722e5402e8241170e24142d78b8d0fa22df4a7e816703d228e43e885d10a2e2fea0f4c90501722e5402e85af171a1f44a7e8b7d04822e1c0b385d10c7e280c51f835f049e044c0f48ba1013e178c73f8526947f2df40b38a39aa0e1cec5d094dd113125c605c8b9500ba059c2d78b8d120a1f44a7e873b113242341208b8716fa10a4211846112e22e8436d947c8fa31c4467090a10a763e9421195150fa116be05c8b9500ba09045c381670e2224142d78741114621c42618b7d0a762f9421184372a2a078c4d744c394a652e40ee837516ad02e621a83811742095ca7e8b7d086a1cf444c908d1136217c05c8b870bc614d4a3e84c30b55090648a8839048128de3a09087146b059c59945af8c0a16442d78fa516f921e602494128cf71c6443c867a8493009c00d8248944b2a445cf421381be084a511d15b23c11ea614a8e5685df030c17787a884f7015c23880dd22ae09ea505c48704a50fe61fc934d0c4128262d290a284f700cc13d461b86362b3c88945fb8c36414c2fd49ff94561a745184113828604fc089856482d701240b5837f21cd27f62d292ee811f1e0c3c7808e93ef36ac3ab49f582ce4cba4f7c21d09152046408959116f927ae9df8b9e83ff55e43fe910b238a3aa40ff8ee893d354e453049e58ba21baa4eecca70c46298212cc19504b1275e26090a31d8e20bc21e95ef25ce40ca4d5c9ab00ba28c24e1d2c312e90be617c907f18d124e600c96069203059c02e477f80ba3002349c5a50bf116d62da86392b5a02bc12d434186822b6a129ca951386275c65a82530456325c36a86d9195e08f457c425393ae32d43bf8c9f0256094c349897d26520de45e6425393ae32d43bf8167179a53e4129477f927232bc21a8381127232bc21a85d113ae32d41cd821d04ae15b465181210e362402343d40123d5094e64f812b127232bc4eb8cb5264e4c9434d877f04a63fe481286868dcf18e421c870f075e20e414e8f0502a2334457f948d16fe3eb437390dd0c861e64a8a493993ae32d402e8cb702ce47b444d89b5193e1b5c57c893913d204a44f849d7871227a22bfc6b52021125e31c829d0736125c07e857e93a71c8c1ac9513224d274631b86ad0e56309a4e4d42b23c5270e0028b64936b) (q (ReplayFast.packedGroup 6 0x1fc0b3848b0702245c10e823d11de512c36c87fd1286442c21a835c89ab001447f44bf800a23ca190c363126216dc02e84f500ee0c841d58963122e1c3c38e84bf09aa25744b38797278e1ac431b873f129a08cc12186650b2e1534213894889ab0d8c2db89170e3a24c402e89630e1e0c841d584f5097e257439f873d1172165c4328a5f12910c8600284d506c616dc02e807b00fa258c49383210a0116de27a83630a4318ac4b644f5926213d4290444190261f1403d8079271e11022aec913289623fa2a3c92311fd118e42f881300f601fc1f88547271e118a2a3c85f1026247c9c783f08a430d8c351896289eb001444d87ff06ea240c26c891689c73c4446c44d992ea512a26ac0a506c5118e754892087e301ec03f83f0888f0a74373877088833c4446043f191f23aa447e43a382861c44b00436392d20e2445c435d9d52252219bc6d512250cc614e8fad0b6e4aec3674321843a4f42166c6d9128907de46e86d91219067636c89428147131405140ed80ee034c1a8807b00fa3b7c74f80e901da0d941b18c208333259436a894482d71b544a14161a3be23ca09ac0051205049614e863b13162cf4367411b9d5e41f40bf84931315045e5208b8c81031c44009829119c24acc850808104ae109c31c80871b26044409a903f03ee0492043cd8f13460c8401440818102021c03487cb204a42849598ce102ba004c29d8711022e1cc431f850b066254449ed8b5d066d045e04082912095020603492b30522057408b80810136046c2f885f301a6175c3d686ff088e001422f411b80d2338426792b3052214ec313816b0b0e3074398825a822f01a400985cd0e22135430b85cd00d213548508ce1052214ec64a938312824a7c368829b093501a608b812100d205741c5817902da04e409a813b03323384829811b0c420b3208dc11b19ce1f340b085d9190e2ae45f99459171105865ec819d02c2567a166cce10522057402e822b07a6094c13c827f2cba05441ae83c31cc2166c6268b8d1a7e29349fe419988c6045a0b0c6d5153631b40ee8cd4822f4acc034829102ba14ec7f590332bde045c1f8819902c20b341d1416185223facaf790330a76057403492b3022e0fc40cc8161059b3a1c0f983f709da1104029822b1dce3eec561416185223facaf7853b02ba01a408b83f102c220bc10083f7088224ac16643f1819e0e8c0ac838a874726642c3411780d205740098117039e07141c593e502f9045e9599033296901a61f8815d09ea53d4060855d0a4238641488013071605b42318ce120a601a486d8993074625fc23a811704fe08ac1d08fbb0f99118e148883487e30204148815d07163fac231882f009a08221aec15d0a761c44398895f066e370c94087e88663430c1ae4117822e0fc42348a36859b004c00d93b90d19045e08b8e7485230b34148842f1f4a3902148c00519c23fac1668331009e04fc086845320a63e9413e827f0c420a4486d8ca7183a1b2a198c2930e9a52ec7d2822b1bc233da166c2cd0a7639147d28013066213646ae829b08961a3226cc2cd1fd604d422580d886634a9c13c92a2859b14ec7228fa5083e0e1419885cd0b92158c16684e309b24ea40f990c689c7055c94f802889b3114c19885c9083e3e9460e81b30c42113c14b834b8dd21b2a166c64705990cc620f853b1c8a3e947e5813512820cc435c8029010a06ca198c41f1f4a004c388829b0a4e1b440d984a509c61cc44ee42cd853606ca0dfc029291a58920aec01d065e0cc40df815d010e0ffc014415d82ba007438386d1010a06fc19783310052585c22c823e82bb06fc00e8331000a04fc0ae426b810e09aa0dfc15d00a2013c02490a1037e3e942e88c7709b2127416641bf86f600740ae804f0e0e4b8446b415da06600740ae87071afe14ec1e586210d963fac02982ed0456262467b41b38d9a06fc368415d803a1c1cb2e801d065e4be4443801d803a14ec20d837925ae18e4720401da5ae007431c89410a760144027959514a1045e1f88477146d007696b81170c7214ecaca8023003a00943468e40822f0dd40ae8735021e045caa587cf06f200140a184290c42007433684812bb2151c3e085870046114c1a595db03650d2e39a95d9021e552c0ae833100260d2c5299563045628c2529ce271ebe1b3a08bc7cf00460de4529800502861c442b1842f2bb6004c1bd8375022d294e3e78379000a050c214842f14a308ac1bd8cf68f9f0de419880050286158c28587ce949f398c1294a498ada011c4974a47838a42da394cbed0e52348a448c56d0086044a031c06309f21e143598890840b0814af7882f148e5492102c53b1fd608142c347a38f46027a22fc3670286117c808853b1951291e00b801b2a420582522d4f108e9118e23195ee835f06bc22e418b8316094a01ac4290069290e00286e4806b425c01a80b8948347ac6264a3f800a2e3251cc27f1ff128de1f88e7908e23f124f4d1e118991dc631c86cd0ee2329c4f44463804600744f88462926f40cc3f3893703310e2e002838a946b1bbc517c1670e7927be880889d289627bc39e4113822615b24d6d5a3135a4d8a1a6c34d1d950b6e16d9112940f1c747e743c19b1e0f02210cd8f084110969fb8424918710bc46143d38c7e0f4a12ec64704b924168b889048ce345c433846e5814a) (ReplayFast.packedGroup 6 0xb3412b82cd02ba059c8f6851d02ce47b454942e38b3633e2166ca2f0e32059c8f68d5502ce1d048f68d070b32114c65b42b18db2335a004c0091e5d09ee004827a85470024b3540e580120392147c0090a6d099e004923084b300241f3422780124d4a107c00925d1080e004919083ef00243d041e980121e6a0e0c0090f3d0676004919a82ab13f40aa41998dae4c3a0b5c82d112e159a0b0c819210104d67438154824b0c8c391852d0bba478c2c4864e8233349c076d44519dd030e58a86d71a5502d681c8b66816704ac1a1836b237502c605882b1056e384a058cded055a37ba051c74b0ea60fa4942408f8096028a03fc08f05c501f65188167135501ee8f283fc80f31c8c9cf4077853a09647d6401d948a094a005c4351ff1002603b800b06c6007444d8009145e1c644b3871b02ce1d04315894f06ba0b3203bc13500170d8c00e889b001218ac4788363003a226c0048a2f0e32259c38d81670e8218ac4a7815d12961664229893a8013245c00e88b11136207c40483630642002405a80b10e3a421c39e896d280e449c36d85d3001619d403b8b6706ae0e047d08575029e1edc43583d103aa18242f48a3f0b4a428c313400b803a226c1b190871012002c00480b5016202cc37088830f62474492e83570aea053a03bc363003a226c38e873d101250cc33a8b6709a9007600280c306c601dc10e812500f201ec3158a2f065a252c38d801d129d01ee03b821d023201e41b1822b06420f341844079902601ec03c807d02c223d203ec07900ee0874061881306c64e3c485871d0e7a122c02e854680f301dc10e81250232030c40983630c5628bc38d8079271e24b203cc8f902ba23ea03bc0c306c601f403b807902321ffc076807f02d623cc4868497066d05ae3ff807901da01fc03b811901860d8c38e944b0e7a1a6c02e88ff0c720f04aab84a880ff23e4a25890e80ef01fc07681190ffe0c841e6836300ee0a3c02e855c81db030c3ff83630c5628bc841890880ff030c1b1807d80fa204c3ff807b01d901f603e8a2e80f3049408c87c500ee01ec03c807f02d60664113819d0daa23fc78888d4833b01ec03c8440833305ac40981990a8e1b5447b938f12350666092823d023105ae0f4811880ff01fc03d885f1d52153c06187ff06c60fc44ac944b0c562442092c07f00f6217c754854f0232030c19083cd06c613d40f4846312b218ac184411989c60014092811911de240c11289628233049408c81358dae258a092c501043a001408c86d90ce2250a08cc0c30ffe0d8c46d944b067a28d446e40ed81da477c9c784be81db23d4a25890a80fb204c3ff807b00fa1bbc1cb833d11e9030e09a80c310264e3c49340c389c6217c3ff807b00fe0494061811902d608741a1833d02421bcc43780ed0db216c449e40ed80f601fc076416b818613d208cc0c3024a138c0b5850102321b5c36a88e082d710241b183390ffe0874107944b02d6046421781f728da067446f88e50b2651341b181670cc601e478a416b86c61ffc19e86f1289621dc36b865d02ce237208cc8e90db224fa061c12506c60ce427187ff00f201f4061821d2896046421b843508520d6c2c282671d92059c13f8efe8233138c3ff80c3043a0d0c0908bb3067a1bcc03b85d1024a15ac437854115060462061c4e30ba204943ff80c3086e0e6c89a816b0946046642f807b00fe04620b5c5d10ffe10dc89a885f00f601fc63b804910de04662a686d701db16c447340c389c61f2c03b87ff09c605ac09287c500f601e415180c301da0464000833b1dba0e7477841198ba201dc06182a50dd63704842807b00fe06642648f2106763e22076c07702d6030c152802906360024058807b00fe0484087810d068603b48d1900d0382213473881191f25070638886c90a025444133873505d103b603b82a50052043c8978321079a0d8c39c876d0d920e2c501946d2bd5030e18d86f100ee080c07680c31dbe043c01485010382099a076c07700f601fc03e8f910da2043c1ee40c380ee1274264839b04ce0704014810f013e45541d480c301d9099e1a5836284070c6c37885d106c601dc6e0820304ce132437581c106970174489426780fe01f47ed833b1e69080e03c807d1dde0cec00041c186c6059c03b80230382191c13382030496259c36d867a8547138c3ff8077067e04846e082a3210a09741b1805d12c50a8e27187ff067e048420d419980ee0a9401484c905461c441b1807f073a04549af819902ce54541a586ff06de09dc828434b818a0d2a0ccc321079a0d8c39c807700ba0e2c46a89bb1db2256a0b5c70906320cfc0908bb307965232092c32109c6229441287ff02d628741d785d106420d8c14e83cd043a0d0c19e812106323eb405f83cf05fa141c3f3856b09921b3c09286db06f2232445d416b8ffe138c1b184971132423403b816b04560874a2f833d06323eb40ca891d0db6312c0cc416b86c605ac2dbc21d045505ae3ff84e3092e217c19e86f302d6153603d807f0b62254224bc497043a0d0c19e812106322414290c3c10b71110647b8f11118d07a641c8005088207a41b144e39292001403d87c500f2138c48144f584560d8a1aec36327ee095c49d859912950c861b184f50642258c290805c86430d8c27a832112aa0d748f6896c86bb0014481836300f6))))) (q (q (q (ReplayFast.packedGroup 6 0x244300837900ba0efc72a4091815624ac04840ab86f20304066838500e600dc3a886fb04e209e40ac926f1fda07440e485c1015607440e484671bce36f46ba8e5b1c1a37e46e880dd243a00c40fd87810f061e248c787b90faa21641a9835504821c3c388805d07860efc116838d217e4ada0acc0370e1e1c440ac805d077e38d20acc159006e072a120c6570d55072e388870f0e1a38dc0e281cb0bf216946b58e391bba371c6f885590cae1daa0acc0c1019a00dc3a8870f0e1a1bec2e980ab0b821e740ac8e391bba37c40d8c657074105667c6822a81571c3c386896e806f00dc22d80ab02b24a7c186415981560e1401b845302b206c4386871113ce09ea0acc281006e1c34388845304a606c425989e71c9a11e46b940c980ce365a055c283006e114c0ac80371c9e34dc12090b10156032437c82712a022f8436d870d0e1e096402e921684b31c3c38687111a9a2b1c60083ed1a9d090637c86f701a20bba055cd371c9e1be437b80fb0156549c18b41598616032401b86f70df60a0c13c8281250a1164229854708b624acb2d84b302b2161c129803708b61c3c388925908ea31540be40c98192057c01b86f70dfa1bec1328cdf2c5d032601b86f90dee090406480d105060bba120c24101ee46e2120c0370e22114c129824102ce09645f082e304f70a0c72b42598ea21c3c38880fb24ae032c20e8522848300dc1bc84530ea21c3c3a5871104822124314862d01f6148c20e925484831c3438889e708aa379201bc283006d06c63a8874b2c8e595a070c70f0e222e4a048c70f0e1a485a01bc70f0e1a00dc32581b10df203842ae82811aee00c41388e0f01221c3472e86cb05ce13cc120904b0716119c1a8857107be413c06b8d90848315bc3a886f90dee1d4c3a586fb115e412c23380651cae1e04033918b13ee05b46df85871da24d9c6e940e181221c3401b8d530ad60bf438786f70df60044070827104f24a142278623048224ac0ac85870bee4de470186751c7509063868d530e1e2dc438f8713144a2c8c12086751bd608946a642419bfa08942a641b189f6188a070c0e106160c44048856b0dee1bf437d81b101a6057c2a984bb26f2554a0d8c70f0e1a113c00840e18e1e1c3401b9216812315ac387870d0df6038400881b1250a1f04120831106160242120c70f0e1a004437c95390ea21d2c85883c483631c3438780e100221be4b2d89fb089e490c31186cc81c303841bc965b0f4a38e2070c56f0ea21d4c3a580d513ee019c72b40d58e221c4c0a14037806e035407087110e1a1c4c1b5889b0dca166c68140e1806e1c3c6a540d58e1e059c02e8d4a806f1be4a9c8c690ad61c3c386803701c221940b38b710d4241fc12086cb09e6096470886df0dba09e41408deb1aca00c40d882a304ce382406a80dd2326591c6eb41b18362034c18694f51c05096638c867504b1090638787110e1a2dc40b396390df254e43a8874b0dd2453427b80cf11524b7c6958d3b04820fea12cc70f0e1a2dc417e93091cd20e1464440e1806e1be4a9c8c690ad61c3c15e86c71cba09c470782e720960ffc07080fb232620ec85384190362395c6bb8de904f61b746a740e19ca2119c3638e5d05ce1c3c38c873d113215c4600855d0cee1c3c3888713172a33fc39382810a6214cc6bb80e104b115c6728846706a216c21efc1fb0ae20f7a2d8c55d05024cf46bb917b00621e04aee42bd8df222bc27d86ca806f1be4a9c869d006e309472e40378df254e463486db0d960af4388869d0dae00dc58542bd8d3a0af444d836a857b1a7437c86db0d9654e463485b1006f0b0415e8d91006e37ea2d8c70d0e261b9436b89b5147900de01b869d050209c46bb8e0f01ae0b9c0fd904b08ce01843c0917b04a20d4402e459b936a2b322b5c6f92cb9157613c8dfa8a9b1c3c3868c8b261235422a3c7532546393a29bc2972a720b520b5c5cd02d514762bb822689fb25d405e44db82de3b5c31f84da89eb017469d44e3971a16f455e44d5859a226c3ff80a523c2074a25fc27d050e199a1cac7a70db20e52254c2430a01125e19987f687f7017459584970e7d01ee10e800500f60fea24bc73918c2165c69d446396161b5c67f42e38b320b8a19dc21d0675102e205907b19d5110e205907b1865110605e83fc885b1ff4a2544258d3642cc4328d028837001405244038dfe1c0c9b1829d21ba16ec495439588860e521f8d391085a00021f3c86d23c206121e5c22b043a1ffc43691e118a10f0602e8a2a86770cec1fd439da7be0fea041c0831d190e5ea1a88cc86d70b3466e436393d22e321aec6391b260a743d5879520890d2e41b944a8643109c1cc42e984ca0de4a9b962e80bf0c84174832d00bd0cde36c892480bf1c3c399805f0e6d0ba621282e9059a226c3ff83370a0208748f08c2e866f0ba4166889b0ffe140410e91e1066e0c844238c3b188243cc129433785d21404057834b0ba20cda1a5c2cd11361ffc10e833ba3c2100a19bc32105d20b3444d87ff0a0208741a181210c6e55143589558864302bc166889b0ffe140410e82e9067a1bcc35793f7108e51dc7fc840906420de4202876f0aad0c863578ff908124fdc36c8545080a519c58942e9800a109405783fa859b059c8f682cd29f628ba166c2cd02ba059c8f68b2505d2059c8f6923485d3) (ReplayFast.packedGroup 6 0x1c3c3a5870d0e221c4c0e6964b05f63d4446883c501de0aa40999609070500e60b8929f0d361d4438786f90dee1d2c38687111ada35846b58d7306ca07342aa806718c215bc34c917905f6357c1e281a1070500ae006807d011a00ac090929f0d36381470180392172155470540398df21bdc048402b801a01f401c802b1b6d00e6006807d011a4a7c34d80fb08ce00dc01c8e231ad638c488b8781231645ec05590b9015b155471a40ab82421be437b866f0d3246a470a8e3502fa0bd4ae080f9148e38da048ca590d3100e6006807d0057048494f86f902fa13b407c80ad25a21b32006c07d011a4a7c07d8467006e09b400680f902ee356c6ce8d9909da445c3c08d9f22f602b49688dad07ae366a006c70d011a1c3c015826d21721c4c512807d01f6119c10e80370072024405585830ade388c6b58ddd1c0638d47188db701be445c4448551036a0d540fa87810636503c006917b0ffa0694339877281571a6c3898711250600943b393a9039e1faa048c07d011a00ac94f80fb01221a6c224928281231d4438786f70e961bec22585870c5205b40ab8da71b2a36a406c86091d2100e6046802b00fa03ec01c81d101221a6c3889283004a1a5c3f54091805601f407d844b0b0605f402781d11c4e0de41c2929f0ea6024408783608123013c94f870f0df203642c286cc807301f4386870f00564a7c07d87510dee1d2c38886fb0c5200e4225858702ae05b406c81ef1b4d00e603e808d06f21a6c07d87110e264a0c012964b0ece05f2015c07d011a4a7c34d80fb08ce00dc3a886f90dee1d2c386871108a609b434c803902ee00ac71580911c4500ae03e80fb08ce0234136803902ee1be437b869b0d32114c94f87510e961c34388802b1ae635ac048c1450ea21d2c17d81d1078a0552015c07d01f6119c046844d04da00e40bb816d009e1be437b869b0d32114c337929f0ea21c3c386871101be445c3c0878922f61dd404882a9005602ac10582c500520de408781330d8e135c67b805d16a1051631485a6826737941068d8d0346373a055c0df006e1d4c16a8e1d1bfe36cc6ec80ef034a06d40068e1503ea407c2ba8e1e80570aa401540918e1e1c4438988d10d2d00e637c86f70d361a6433780370e1e1c4c6ad8d9d1b42366473582df0f021e0c8bd878f235249746cd81f901220fc43638da3033200e2048c0371b3a0aa4162800100721b1c6d1407d81220234388871300fa050c6d3407d8e1e1c34388871300f9024604680fb0e1e1c343888e6916c228c2046c0fb08ce087401b87510ea61d2c38687110e26121441d8d771c5a395c019808d13ee569c3c0918b01220514086810f1b7e374c86f87e3146102461c2918b22f6024401b8e2d02da36fc1368e0f02ee37a4444835101be38e40da82df00ae1c44055814f01fe1a5a055c56f0aea57ac72d8e4b253a3a8472e4091806e38b40b68dbf04da383c0bb8de911120d4471c82df0df21bdc337869924ba003444583850aea4a7472d408d81f612146bb80371c5a037c41d80331cae119c10e87510e1e1be437b870d0e221c4c2aa806700c215bc3c0878322f6458c055824904da4a0c70786990cde0b7c8d4809124ba38840fc800d0d8e4e4430c81331b22135c05e808c8157065c07d8467090a35dc41d8033006e38b406f8e5700c21e0c3c780670ade1be415480ab2bd6392c01c8d91058a1b42055c037090a395c033856f107604846bb8e2d01be00cc27684670cde11340e48619015636fc0be85751cb61874a8740ab806e38b40a3817122f202ac6f441c98ea600dc95380ff01b1065e07d84851cae019c2b7870d0e2202da0a3c35106d20d940488e0281f709fc129814701f635da0a3c14704a605662398240828f09fc1298d6d045a38fa081c053013f1c3c388847f2419024616f96372b4d00de0488037013e0a04129810304f613ec90f82411ad9040e0e4809f812200dc3a886f90dee09644c2809f04e2493a04fc09104a6040c239803702de1d4412c858f2682134481180250df6027c0ac84ed12561bf416090dd032e0b2c0f3871100361c4c0a383eb130a19bc3a9874b13021a5470789f71ba62f3c7104103812200dc0b7875104b2163c9a084d12046009437d809f02b213b449586fd058243740cb82cb03ce1c4400d8713028e0fac4c2866f04f6385c6d08dc90d2a040c41e8e04813f024401b816f0ea209642c79341013e134213dc091006e05bc37c86ca84b30a0c3878711012210f407d8252848311bc6b9409f812200dcafb8253013e03ee07d822d88f611c472140fb9c7e11cc72b409f806e0244811801b01f61d44ac3809f0b1d079e01980311be5072e239846b1ae1072614182811aed056601b80cb0122008422e40918ad6024207bc3bf076902461418090819b1c44389837c8123024407b828104f21c342338037146205646f48d77019a037490e86050f16210c083822b0a2e143c72841598e1a28c43878167250a0c3c73640f7812209c438683e5071603dc37b86fd07ea45ac1b740cd8e1a1c443d440ab8342374a048c091019e031437c865481230e1437c809113f6289c05580910e9624ac0f3902704f208aa055c09113f60e14387874b0e1a02ac49581e7204e33da055c6f9144d0246055892b012200dc38786f90df61f7c26682ea812302ac38880370e1e)) (q (ReplayFast.packedGroup 6 0x3842035c07f04fe01aa03fc04508ee119c01580370e1e1c3414486c11bee19bc23b846d08ce071c3ed878f1c7e1c3c388843d0956024c9a08d8c808b01fc00680371ad21c44389814306f2048401b8e290fba01143c387d30ea21c3c3a5870d070a05b40bb8e2b1b6a376c31681b521823f7430683cf19f22e3440f89b50ffe0e848898bde80ff00dc6ce870d0e221c4c03f89eb06f20174387870d0e221c4c3728cff02562b2203fc037019a367203ec58d00cd011690d803708ee38aa015c037005609b413b804500fa41fc54b83791c721c3c386887880fb0aa413b870f0e1a01bc042921680df00dc7168dfb05563882022c27704da00dc015870f0e1a011483f8a9706f221e471c404584ee09b401b800d008a1f74015875305a201bc7168dfb07de3882037c70d010a2c8a022c26d005609dc6bb80850e1a1c3c01b8d4d0e261d4c6b194ef05a241fc54b8d6a80570114015800d00de1a2434a8e511cba01f41368dfa80fb0b84387871100fa119c2368e43087a4d0425581c31b2101f601882e105725782037c02b0121011601580370d1238b2015c26d006e00ac6b4800d1c5211e43378def21fe1e24132885900dd00ae337802b001a0114132806588ce0194037c6a900ba1a92032c87d0f16445a022c70f0e22094c0e584791c7a483434a843d2682014c72984ab1b1600e46fa402b801a1c3c388802b04a6072c6b6843d2682483434a84ab1ab2014c6bc8d6300730b840e1402b9ae64a7c00687510e961c34388845308a202dc2d3860f13f6575a006c70f0e1a1c44006803900fa01fc0158d7300de01142298b511a990116006803700721a6c03f802b00de0a24387870d011d00ae01c869b00fa01fc006802b006e1c3c38680451c5637bc712865900ca1e2442c8289011a023e0428d4c811b119c94f87510e1e1be43a5870d0e2219bc34a844d08a6098c35380f7212a26e428b93230d9617bcae8404580721a6c0068037051201f4233800d00fe00ac06f803900c21e2442c80450cde119c35486a504ca0172022c039010a1c34022807d00fe4a7c00687110df60234178907f06f22a241a280b6811b1c343878d4d006e1be43a987110e260b4459194ef00a237cc19584c50da1021637c816705f21452022c07d08ce003403f802b01be00e4030878910b21dd46fb8e3f0cb20114042870f0e1a3534b22816720fe3872042c4670cde1a9203fc47f00fb00e434d800d006e1c3c37c870d04a60044144807d02b201fc26086950d9501fe6b6847b1c7d01f601c869b001a00dc386870f00fa0e14144801104ca1d4437c86fd0ea61d2c28f95f509da1a54593852301de0b6436686cb0fb24b94836407d80721c343878a4e80df358c32c8d6c80a300dc0588d871b020aac6c2404580721a6c006807c807300e437c84eb09e21b2a01cc0450072121472b403980de014402284670072003401b848508fe38b46fd802b01be01843c08783231645ec3c781c71c1e01fc17b8dfb006e38b43a98211010a03e40778de905b236448ac926b0346374a042c08524823fb47628e5b1b7e12dc6e9406f80a20114233800d006e1d443a9874b0cde121423f883b1c5a00ac06f80610f0620ac03795eb08ca392c00d83eb011a27dc2aa8415095612d49c98d90811b1c44389876680df0114233800d08fe00ac0288485006e38b406f80610f061f543c0918b23a619bc01c856f0ea21d4c3a5806713ee37ec01b8e2d152e0a2483f883f02ea38840fc8dbf05560b741468ed10d0608a2028cd77090a011601c800d006e1c3c386808d0d8219bc0288d691ac6023c6b684ed0d0a1a246bc8d65038e0bcc3ed8d59106603bc0378523008a35ba047cd631ae600dc6b482530ea21c3c3a9870d0e2210f426784ab083a0b646ac808f056e024c289851b131a1e4467691d101a6071c17b8d6480a3003412984ed015637dc2388df3243e027c2b78051019102ae387870d011a00dc360866f0d121a1427680ab01b2487c04f93410ade014403380ad1b390366129870f0e1a0234360866f0d0a1a24055847101b234e470240ab89da00dc7158e591c1627fc17987db1b1a20cc077806f2682148c7248e3f008b12ac022408d9aee023472b409184ee35da032c46700c900e6006870f0e2213b471c848504a600e46b18df708e237cc90f83f718aa15bc0644039807238e4387848504a61a2434284ed0cde1c4471a80910a4610f407780ab01b300dc6b484711c49024612980390cde00dc0488d691c5e380423892fd1c4a45ec26787811ec6361a048c03904a619bc3a8870f0e2202442c7856f08b2019c0568c55015702ac2388d6505e63562056cd9905e60002055ce0505e63622048c2532682024470284711ac9024633781fb034a45ec3c096231ad5023e129871105c65942046c4ed0ea21d4c3a58253045a487c04f856f00a2019c4fb407f8426388203ec037051100fe0bb8884807338e4387870d090a1b02015c1e71ada00fc6b1400d820609b4006807d011a4a7c34d80fb08ce00ac0b88039012242e41bc80ab015a15bc225858302ae019c06c8e551bca382c0db80371c56037c017805b00ca1e0416f807f20ce36340478e48815b4a0c012964a815702b4718409182e200dc37c86f708a61a641bc91790122388c7188e351bba371c06f81a10bc102468bc84670ea2) (q (ReplayFast.packedGroup 6 0x15c3c680451d9a094c143803f13ed015e006803104fa05ec01b87530e1a1c4414a80e12c8e0b6416884fb05ea3a7a022c00d090e1e3201cc00d0ea21c3c388816712024a145258a0114163f9a016c00d006205ec07886db0ba6071401c802d278100e601b8753001a00c413e80f1038a1394168817b0e1e28b4480899b050e01ba018c7110db61c4c01885d30072015c9e08f4d0066011202bc0450062003401b929f02ce01c480f80730145011601c80310ba61b6c3878253007e011442e8abe808b00e4129803f001a0a1c72b403f8b26019a01cc00d0ea21d4c3a5803904a600fc0bc8da70b32011414389f6808b1c3c388964c807f003401b804104fa041c02b8d9d0002365c13a8d9905be070a01cc03f00ae369c38787110072590c4808453137100fe02b803f001900e602b800d0ea21d4c3a58044806300340188487007100fe0b993a88073015c01880390e221b6c389803f00ca01f47268fc919f22e340959091158901f638885551155019602b800d00e6369c00687510e1e1d4c3a5871114962404022c48913ed00fe388803f053e33e4022807d1b41015e00687110e2605e40a140458906003201fc00d0e1e393471f8fc9091e395c0b384f4806300e4388800d0e1e094c1718031007e593c71f403f8e220b8c38787131c9a3f242358cf90822138a018c031001900e63a8874b0c5100ce039800c806303d44f1402f801a1c3c388964e805b270cb21402b8b16019a006c0310e2600dc006807f0fba00e4022802b0e2200b416f8033079a0e1418387f5239a0184017921d02863652019c045001a00ac01c807f006200b4019928506a2219c01f80571baa09fc0488de880af0b7c02b80e515de27d4519403f86a2378c4448dbb06ca38ca019c045001a00ac01c807f006200b416f80370fba015c1bc921b0f021e248e68775060a019401f808d00660212046cde305be047c0db8e4703d2139c72986c7055e386a01fc045001a00ac01c807f006200b416f80370fba486c3c48775060a1e2c421803f011a137c9b0408d86f200dc3ee82df24361e243ba830500ca00dc3ee82df24361e243ba8305060e1c3cacf9234810b00dc3ee82df24361e243ba8085060900fe01b800d00fe1f74022802b007200c401682df24361e243ba830506f2015c072803f00cb1c3c685403f806e003403f87dd008a00ac01c8031005a0b7c90d87890eea0c1404280338e1a1c4c3728037001a01fc3ee8045005600e4018802d05be486c3c48775060a0de4129870f006608741128289285a353a019c70d0e261b9438794bf017a353c34e8064805b00dc3ee8e091bae00fc0468033005a38146c188572436382c703878b0c1a1374742408d80c21e043c4878b23161dd442193971c0638340468379253a384417084e10c264e6c0ec8266811b1c3438986e50e224a141a883651b6206d44468153146228140a6858d0e36042495b403f9bae094c01b87530e960f341c283e9253e00fc03087890f161dd4421830727364e5c05d8e111c1a143480f8e270c0a114c50f4031806e003403f87dd007201140158031079a0e141ed808d1c0500fe017803e811b0b7c18387f5239a018401780d51b3d00fe3888713011d00c60ea8037001a01fc3ee803904a60114015808d05121a6c35b80930062018459f95e10f16382405d82e105ba210c2848e111bfe1b1c2578e0680631c4c017802d0062365c01f8d8081270214387836b0dae22948cf8c88811b00ac13f808d1c1e02541548093001a00ac704827f006e01fc3ee803904a61c3c38687110e2605dc90d8d991c1612443c5806724be210c2b784ab0b4e1814287409584fe00ac0468e0f001a382401b807f0fba00e412980450e1e1c44049817724363664248878b005e014c1fb88432bc2111405d923a81274a14048c16715dd023e0a18d98811b00dc006807f0fba00e402282df261a01140ea870d00fe00e4129870f011a33cc387816700ca017433a8c891a9e53ac600408d8e1e1c4c38686e5043a021405e86d7126a3002042c70d0e1e33ca03fc07f1ab602140bb8d61010a00346b887510e1e1d2c3868379070a35cc316865f0c1a13d2042c07f01aa356a03fc07f1ada00e4129800d1ae6155404684910d6e0212046cd731ae21c446ba878d0c0e33e2042c6f91ae6019c2b795eb047d01fe022807f00a602146ac808d0056359416f800d1ae2039c01c870f0e220c143f987fb0f1e210c047822f012212ac25892672b9635ba048c753006e021401c800d1ae20114073807f1ab2014c046802b1aca0b7c18287f30f1e1fec421808f05aa571488684dd1af21b1c6b7408f8e1a1c4c372870f0e22497c5858b2309560254a22850e811b1c3c15482ad0b0a359a042c085001a35c442b8d6f09ba01fc022802b1aca0b7c01c870f0e22571425583f72709021642b807f00a61c3c38982a906b501fe015803904a600dc240828880d715bc05b4039808a00ac01b870f0e1a119c01c8d6500d635b403f82891ac61b0433782f32682356203fc4670e1e1c4401c806b1ada0fdca2d406b801a00e46b884691ae500e6006803900d6029c726406b8072119c3878711087a00340158e09008a1d441fb934128b637146c58df50cde0bca01cc467008a00ac387871108da11e40358e0f1c0a10f49a0812f05da12ac6c18deb0072) (ReplayFast.packedGroup 6 0x38c2738894808b0acc840403f8ffa1ffc846881f224e30ac1e84033806634cc1c48a1a807310441294033943600cc01f82cd00722adc022889b1a5626d46774045807e2adc01c8cef02ce00cc4ba80b2807f01440228033007233bc01f8ab72886166452d825280730014028806f00ba0b340b3889b007208ac10e8b690ffe21dc98f833d02421bc40939096807300e450d895713e100e650d803900de0174197801f0c9201ac0614039988a00cc037805d059a226c3ff91e1063a00e463e8071914a209444d881307a20f3c9cc839080df00145c38ab700de01c46bd807100a208ac123823712ae180c50d407189d22f1450d406f8186011450c8953060627c419782cd114a00e463d806b1362310a035c9f1004600643e58b83053206fc86e824f126d01969b183af053a0c24a14892a80af038c0ce405180a2349c0028b87188a0c7401c8c7d156e077469a911b13924c4440f88011a1a04840958813043a0edc67783911fd60a2c159931d162a0c0c21d8d5c80a3349c0028b8700ca2adc02b803900a21aec63e831b03ba2004033c21d1df50146695806700ca0c6c55b80510072077440086d7060608741848b1480cf00e463e406580a22fc202bc039000a2adc0288bf11a66349c11c8957001e51141bb84fd19de2c544088a1b082e1f92028c05106f634ca028c0510186000401c87390eca014455b80051e660c0c69382390ba203b2028c005170e34d401c8ab70232349c16688a310e231f431c81dd28da3fa4686403986ea0e1c01c8d33008b01746954039870e34cc0198039007f08ac10e8bf1017a1a6cad584e8807300cc5f884fd0702122c21a842b043a33bc129859923c900ce0028b86805f1c842ba875c805b02e4127402b8c8e008c1528333092e03f4a12400f86a20174644835100ba353c38e802b001e1cf4849932f2ae2226445284e7036e201c41283cf05c20046071802c801f0d4402e8005005e0f3c410889d210e202c40f87ff103a1c7498486db261600ac39c8ac912c200446a586e52b460c6c80d812316ce281c58e85a90446087c17381bd001e0022017c02b005e421c1f693cf23f6226417081b709ce038c403802d805a1b82017c0330d360d4402e800500561c7439c89611a961b9458e863f06360bfc180802f049600e436d95011a2e164c2d49359085900e600287390dca0ae41ec403385fa0014015835100ba1ce40088d4b135a1b92016c81b10d207dc107805b06ad00ae337871d0e7200140159309079e208444e880b23da19d45b38a248057001438e802b04a61a84849932f2ae21b7c36e81b701c60d4402e873912c21b940ce82b9017900ae002835100ba1c7439c896115921b94015873d2ae2226c44c81d50ffe201c016402b86361c7401986750dbe1b745b381a91012076c0eb87ff005500ce350825324e222c445988b70ffe202c41283d103aa0014016c7390dca28ac8898a0700e619fa015d4750339004639c86e518a20b3c0168c010e721b94644871700564c2400880b480571ce464486e518a23004167802b12c21c5c17f8301005e004462593f911620aac4bb401184961ce464486e518a230040158d4b0c7e295c34d86db2a02004468b87fd0b264d64594402f95fa06a44e984e70dc206dc43481c080571c5c34d873910ca00ac17e8301005e00cc1f78a2316cd00b66008961191200b443280390057130c1e78675005500e638b869b0e720bf401782dd00662bf40d489d309ce00de07181b7033900ce34d824b0cea231410e93f8805f1ce43c9950d102a08744058b75118900b638b8d4b0c7e00b401787930d0e3e0c40a88191026202c45b881f16ce281c3ad914303c20f4416f81010063139c113402f85161b3436d93f929e62bf2016c717261226cc896930b09ce07f43f7402b9042202c5b340118dca345c60082cf0b510036a038ce48003004400680730e221c4c0a1800d002201cc3868711006201ac00680110056119c01880010ea21d4c3a580671b5a368413e8275050e365c6cc8b3913ed00ae006848300230004006870f0df21bdc386802b002200340168ecd006200043a886f90dee1d4c3a589f700ce15bc017960c805b000400686f90dee00ac017802c806300ac000800d0e1e1be437b870d0062395c03982750d3239a2018c001001a1c3c37c86f70e1a395c008c011005f09d434c402d805e094c3a8870f0e1a1c44008904b1c861344207402b850e0032000c70d005a28c4019800d0ea21d4c3a58253007205e414380011b4e27dc237802f1b41000601696490072003401f80370ea6000416c8385050e03a4953803104a600b43a8870f0e961c340158de51bee395c71a901f0c5206c201fc27d0019000600691a3001a00e40bc803104a600b43868711007e014400080451baa36046fb81a71d2a019a022c00d007205e4018802d172e00fc129870d0e221c4c1128379070a2de452a960922c200ac71a4001806e365c6ce82b7000100fe129800d0e1e1c343888713163e2c341a084112c9e368201cc02d15dd00c6016800d0e1a05ec518402d801a00dc3a9803102f609f401c803f005a010414382d91b2238b46fd82b7133500fe3878901145900b6006803102f600e4143802d007e395c38887510e961894118403f890e003201cc6db212200b4006803102f61d443a9874b0072)))) (q (q (ReplayFast.packedGroup 6 0x1ffc453806d05b20df42ad91eb023101b6088825300ba059c020859f00da0a24132899e80db0444324873918ea1b02027c253113e0b4c04e80410f4613142cf88a70da209cc61e403d80064a7c28980650b9e094c19c82cd114a209444d885f108e1ce4185804f0e9e0edc15f929b0926128c01985ed00da18a42e9803d0885013e001830b253e144c032804f00fa0b5c262929a80fb000c18581290b9e4a7c166889b108e204c0b3828b023600cc251807d102e40947c685c324ea188c38482e882370ce42f6809327fe273a088c11106f20172036c1d505fa01b41ea8c7282230444005805d059a226c20d931f043a1ffc8f581090b9e22944128003067e1bc437986ef0cb61fc461d80c9143a31ca08cca1318750446005841b06720df2084c41b06720df420d805d059a226c42387ff021233e4509873913e64fc2084ca05287a106a083c5170b9e12844e0407d802e128c319807d06da026c1dd40f7859a226484681671192450c9ea86db01ed000e3518002820716fc01940f3a6e600ca001c64902ca000c02e406b8e361f82001c2cd0c92001400184d503a601ac48a40e58bca0b840ce40d9893a0362001c055020603cc02e800304564a7c12e89f08007039402e80050c920924196818d0016041c285800308b9041e324805d000a092400581e308c10396002805d043a0b3444d81030dae2b5c51d80e5263d040e02e82cd1136211c3ff841b14262712080c739072903f65d4822a81f7002c3ef40f98eca031a07bc3b1006503d66418f271a7d03c6206825281df162c12940ed91a60a743679195030103a629a911f224a22c40bf885f0542262a073c5cf0149039656c812b1615038660b862c800300041cf40df8002261a06dc0012a290366000868a81af000468440d58002432a069c0010d1d0336000869e8193000430540c780021d5a061c00127b502ee000953e817300049b740b780023ee2054c0011e65029600090d8810700048ce406d80020f8a027c0010c2d0126000870a807b0e2c51889af02ce0b3405b88eb113222b47a6400b800a002a01ac6831899002e00583890002002c127880f0e021c14b00804f0a8224e445e85d1085222441c38fa50a7e081c01e8c77005a4274359874f006a09c416c8e6c806b59dc14482d7033500b635f928280170014024806d1f4a00d4016805d169241bc0058b73006610a42e8896f01721cfa024c00b085217442b287d1049d00b6518800b810601b401a804900ba10a41278139005a08d4249800b0ba21594295812120de00cc7d2867112de16ac43091012845020e024824f02760292024c671242e00b62e884292ada031c01a8fa500da41bc2148893049e04ec2e885650e0a14ac090829b0a4e1b4436d849312de00cc01687290b56218c45a87591aad00b6019805d0efe16ac4308863220222d498c8970801741bc214800b049e00b486787cb075e0d7c5df8541015222f2005d06f00da10a42e8956d0106002c024838b049e031c5df92168093001402440a98ba255b401589be809317441d5800b010610a4054824f0226013c02493cb242d02a62e884292ada41bc054400b8d7a002a041c0010ba210a4837806d1f4a017404192d921d2003c24c8a6717ee2fa45e081dd0a51020e3a7806d00ba1744214956d20de3e9401580c721d21bb401985d109322dcc04180b99136217c5b98a2121ee13fc268849320f6283a04cc7972212046a036c0b9059a228c438889b0ffe059c2e884292ada00147d2806d09fe1464288851706f21cec1ba8099006604a41de80bb000a10a42e8811706c6048410e86eb1492027450b40bb90ea27544e586148133208c736406d9f4a10a42e884d1094255b401e809900da2fea04cc709163201249ae406d80021744214956d0d6e3dac1ba873304ca1344b3b863f007a1c2c2a080bb043601b404c809d042d02ee1a6824e8173001421483790e760de412780b9000a10a42e88fa50176012408940bbabd6135a05cc001000a0de412789390c9a3e942e884292ada0dd41bd835108ce19bc31f873304ca280c1c980db0bf21254027804908aa07c473e8faf1f563bb406b819e816f0b344528739138e54244d8897a81630cb429040a3a3ca2f8a048c0b10122087400280a2816301ec4be40a38e721b948f289bc810b009c010860280f7021400280a300f602d404885cd016210ec59840b586ce0e9a058c085012202b431c807b016202d481981b2816b363c2e6820b125d02c600080ad012202cc0518085000a02c431c821d0242580438a839c8167021411e8090816302b40518091000a02144d780b1043a08f422040b184a601ec0428d8f01461a6c42095570b5a21cc5dd8111256501ee0488085047a028c2d980ad00f60242056c6710109028e04280a322e2105a053c58f09da522a051c0851b1e024405384270cc2028c12d80ab0f7625cc1fc921f0f56175c3e185b5246d02ae86a869109e63e82053c08514720242051c0910486021204fc3c918fd02562cc877b0959024e5bd8aa9282230fa048c5010109023e2e58032811b1bbc38b871d067a2cda042c05d00fe003c6004083a2622c6a03fc385078101f62f78191010501ce0b185bb1e0a14dc374406f86362002035c31d00e101468f688a5104a2264846889b1026565c9ff86c522860f3c46481bb05ca) (q (ReplayFast.packedGroup 6 0x1ce41588b0e804f02fc0128501043a479420d4025817e009424582430466087400681670c724a7c20d802719f22f9c5708717005e0cf437980d90e7e226441886d9211a00cc3eb8bd2805f00940b38be715c2003405f8739100a229436c913117a620a45e44027817e00941c08409001a059c39c80271006201442588a50cd2165c5e48ae310522bd2013c0bf004a122c10e83810812059c20d8005011a0cf41a186f3025629bc0128167001a165c5324025817e140405f8025004e0b3444d88470ffe003420d821d005e1084874882908120cf437981010aad00be10e8025004e0b3444d88470ffe106c1298599005e10249bf402f947202fa013cd07001a33e407b8404804b2f8c05f8501043a003420d8a69025651141a1913f17f9003601280bf001a0dd4280821d005e106c01382530b3250e45344027817e00341ba802510520ff2012c0bf001a140410e802f083647942cc825310520e1412f400d809e02fc20d800d23da226c3ff84d9009e00348f6889b0ffe00bc05f841b00e200940198501004e18e42548d8f043a08cc19e831901a6017c42985cf10522612013c50107fa20a41298095081228e2012c071009e00348f6889b0ffe02fc2548d8f083600142e380910ba600940498501043a2a0ca1a8076804b009c0128652812702fc31c84a91b1e02ec02f850510a50246038804f001a47b444d87ff017e18e42548d8f005e106c9e086db2a56140410e8343025629a405d8aae80e300bc2c6841b009e00348f6889b108e2d4c2b78899109e02fc31c8a69147a0cdc02f8505159a33f4019400d817e013c20d816709160874006807080630f643bc8bcb006201ba038caf315ca23b41ec8779179601bca5f84e705c206f402b400d805e106c05f8167001a0ff45348829180a094a006c04f005e02fc1c084090836122c10e871728ce1b6434d9463095247944f78599104222cc129882914e231ac1e7800d01fe0f445e58031a97e0b84018404f883602fc027802f0a020874a1c8ad2809f02fc017859904a620a42a2402f9a0e00bc639804f00e21012027c0bf005e31cc1ba8501043a001431c8717083601dc40288a50e7a013c2128404809f02fc38b841b000a00bc63983750a02087403b8805114a1cf41c085df0c721d8c0718091117e07ac260899c805f02fc01789750146038c129913111361ffc05f86390952363c20d871727be1efc19e86f10de60c6418f8c3b0126034c02f8ceb009e340a051c0bf0836140410e80a2805f02fc01780d981b2094c071c0bf01b720a420240d9817e164c5f18975059a226c3ff80bf0c7212a46c7841b23c20cf418c8ceb01a60de404989ce805f12a46c7841b0e2e1de44f78815104222cc1e89407224e07540db80e30db60b842e984e72b523e84313828b2102140410e8233179602f401782030d360e0461d80ff080e10cc8518397098e10fa05fc0bf08c5035e2e780c6817f036406b80be81b3106c09580031591035e3ef873903de39b42cc825300062d7c00780c986f2300205fd3f10835024e15295548107000c66c406d845605a4036407d8926134a03bd44b23c20982032c003059a228c438898300ca05745b984990c2203d2032c003130600cc525806480e3173c064406d80063142035c2c9020e2c62032ca2d207603d202ec0030e722b243728413191101463fc8032809f0b3444c884f114221ec0b383510b2644dc33c867d0af60b9c12887b31341000e36a8002807b020c06d4003807a000c3518c6a8007000c01e8ce480072404001841b23da0c74038950a8007000c01e8c2e80070f34480803d009e192439c800300d20a7402e832d1f5a27d484986db0a4e3c14367870500a2019401993d5298901961968e7700ee517c11540518b9a27e2027c05d0daa0144027806500d600f40c2406b8e2e000c1668899211a226c42f803d065a0a747d6817f119227d436d85d30a4e1b3c2498ea900660cc40ca822b0ca6091446789b51531019601e897880a300141c682cd11361ffc01e86490b6e0f9a027c3ad007b00f4001823b00ba04a4088825302ce0b3444d841b043a26942088409263e04843ff91e1009e30ec49489e4809f0444129805d02ce0b3444d841b007a08744d2841108124c7c09088a5104a000c15483af065a1a8c41c829d1f5a00cc05f879926ba31cc68383d1079e23244fa85e701c6251c072403d82220174001803d02ba013c73b83af065a0a7422b80bf0136136a027c05d06f200f402792a5006601444e7404f939e106c01e805d009e005c00181290ba20b3444d87ff23d604844974051807a0174166889b0ffe106c8f0800302ba2264328806b1421013e20d8339007a193402e800302520b3444d87ff005210dc4e791eb0242582a01ec05d06f2000c94f86a30222017432481090b9e00f40278051093e0a12028c41b06720444129805d059a226c42387ff114a059c00182a9006617b46398c3b23c247ac1108f4d00a226c4465404f865a100c06c8064807b000c94f86a30212144c032851b0222094c20d833900ba0b3444d885f108e204c0b38739025200f4027828b052e539c03e806d0926128c01985ed01264ffc61a844280fb004c0af85f305b2264c60e809d01ad01b639c800300ba059c08881090a36106c351803d009e0a2c19c929f0a260194166889b108e) (ReplayFast.packedGroup 6 0x55c04340af85061ddc01080ab1fe6024a055c2570042024c11e80ab01f6032c05782931326109c9e39010815703ec0658293084e14ec0578bbb0156559207dcd4901f6004c02440fb81f610d421d810d084e021c01080fb086a024a07dc293019702bc0a68563019619ac1cc86ff0c7a18dc94f912f137e117a065c5030196174402440cb815e26dc2b193b2815f0a440058049812600861c480211f961d344c494bb0d6a0122010c021019603ec057883481f70e2406580050e5a0534149845f0e9a3442057c53b0ba22734aca872d071200140658021015e161c9c1813e815f1f2c06590110d6a1cb43e580fb0ba20e2406585fb0a76273400283d3015d03ee0a6872d01961d84ac5857f134d032e010829101f5012698e8feb00421cb40a682048043053c0a980211f9626247f587550bb610ec213866301965462010c153029e081c396853b027a04dc810804906520d2401092f682a7053c1c482070e5a053422f86bb1311053e1c48257040e1cb4356863708b2262497086650cce0c4c3da87ba829b0dec0a782570299053e0ae8092829b0dec0ae808c828f028c3929102828b009c959806d00ba00bc9ba8769009d050e02e81ff001d05061cd82d705a20c44747413b89ee216a06dc0db01f2042209cc10f244504ce885908d0c7e00c4036813309261b2c36d911f005d04be06980a482332a7c04640e180ba009c25e806c81730e1c05bc385001902be1d1898881071a6c85580830e56562c097847f016e13bc057869b010642ac395958b253e1d24259851f13ae1d343008119084649b429d89890172052205bc0af0d36020c855872b2b164a7c1fb95f70a76262415a90ad096602dc0b6916c8173038405c40af8d36020c855872b2b1610c421b851e8107020c21a90ab015e024a041c00321564a7c32b8083011a1304267863f0da2220414580272a1a290a099c03120fa01b206ac0d5020504be2178c1e82570484094c04f01aa159a093c00b0121048e080808f054e042408180232be500ce0bf803280c3119c030407588ce01d2038c46700e1047e23d82528237165412941198b4a17fa019c5c1006504462e18032821317140194101894600ca07fc4a5006503f60c9803281f3129c01940f78bde00ca07ac5f5006503962fb803281c717ac01940e1832a00ca06dc549006503662a5803281ab172401940d38b8e00ca05ac543006502ae0558cb080b3016405a40c9a58606e2042c5890bf9016600d80848013016400440bf875e190a05ec5d1093502ee6c786e681674a0c0c54035806a2e32056cd8f06b9000e0018d4c8153000c4f540a38006354a04cc003277d025600182c28127000c1b84091800633da046c003242d020e0018e8080ff000c679407b8006197a03bc00312d501d6001859c80e3000c2d1406d8006347a032c003191d017e0018ce280bb000c568403d80062c8a018c0031a8900be0018d56804f000c62c40258006302a007c0031a0900365188003801a009c03d800d004a19c4007832d004e0094001800d0456238c11982430c724214a36803d18fd009e0138025801a0094056800306f239b2012c0030fbd003e001800d001e01ec05688230fbd003e006800f0ce200941668003000a01740e9400f859a226c3ff802f000700140018031045608f400780b3059a0f2c44d400f80ca00342e48033004a00c4115823d0006017c006873900d2003c55984b901324f5468d406580be0ebc012873901f1017e02f8031045608ec117800d000a173494f83b9165e24bc8ed810f1f59017e02f800d00f60b3444d87ff006208ac11e800500da21b202fc025006208ac11e800d00f61ce4034823b045e0ebc77b908500ca53c402f856480cb0034018822b047608bc1d7807b1dee4214196803c80bf009400680310e7208ac11e806900f60b34451887104a617342e484b905d652140414031806208f4006800b04a602b40ae800300ee30540b3835104da09e413f827d00be3dfc483905c80bf0034056800b02ba01dc2e88025000a07b40d74031801a1744056800b02ba163c1bc8005001a01c42e8811300ea017c0548031015a002c01280e11d922c1c0324075801a1f2c056800b02ba408a038c00d015a002c0ae85d1013a163a02fc00d015a01c4794805f086e108c58c803102ce002c0ae8253000601d403b8c1500fe1584046802500060bf49ab89d8811b099406a828880ff0034056800b1e52017c21b842300e2099403b8031059a226c40985d1000a19044978bb926020a2c4d78793139d01de0068379015901d600680ad00be10dc3a780fd00160de403a4071801a174400580ad02ba261202fc00d015a002c0ae85d102de13443e59022809f14f401940318ce20032017c005067608aa012c3750049009e411800c804b01fc006882300f5003601285b50019009601280031455009600685b5070a003c00180c8801b1ce405f800d005e009401380db078d0096006802f017e0094280821d083647941718253105200c436c89ec806300340178025083602fc280821d017a4a7c11991e505c6094c1c0843301fe20a467c8591070a31cc0188a7a805f009420d80bf0a020874013859904a6363c1f080ff105216342cb800d005e00c4027838515e21b64632404f801a1ce40a086d9132100be013859904a602fc4148597001a))) (q (ReplayFast.packedGroup 6 0xa0c003c0010e921cac00e4001800a00a4000800f000e18e46bf802500ee230c2e68059001a05ac01182370a4e0a6c04386d10e9e04ec07f8129164e0c5407b82d3174a54e492c957e805300040078d7b000d009e0b78002801f0244007802581720004010802f00d201b2007ca43001e02e4046802b00020084017806d0bc60092007c001001e02e4046802b000208642e88005004e013c0808108804f02342e980b900561b94012c0010042051409080e080271c843ae85d30bc603ca003c0070002046404940078002001c4118126801f040400140078002008423080070c8a39cc003864500020084638400780020084af54003809e0352000c001012600140018001005201940158027012200bc0078025000e01ec06986e5002602a4036803f0065003e007806d000a004e000802f0e4200a40158027012218e437280a90d0e47ac14587fd295e1b32007c001005200ac01380910c72003c0018013016a0c94372803101a600ce01980c6806300ac0138065006218d402e402986ea0004001812f0062017c0078025005203c408d837f0dca0c6c584805c80530004ad680908007290c00080290006009a014c029001e14bc000805f01224a7c1d98521015a02c4223805d064e009435786e501e21a02014c02b004e290c000800382860242000c0290002000c007808d007201441bf80e70dca012c039802700d601745a6802480e700a40008003011a0144073804b06fe1b94007803904aa0172028c00500020234015805d004e00a4001800f00721b94054812d04aa26a40bf80ef0096023c080811101c601b2014c0510002000c007806d011a00bc03c802500d6009c0408073005101ae1ba802a80d300c4032807b139100a600080030202023c028806d0e4202340078077014a145c08382c900d600ac85a802700ba00a436d875b116226d400683730dc900a603b85270d9e01a4014828b058e0b14087834f00fd01e6036802f0e4214b403b807d011e040404280a50a2e00ac85a802701360c8c03c8e670d9e028c14581610de901e619186db280e01e4458817f111e044431780f709ca1b42042c101011e00bc0368031024a009c01580ed02a218ec3828155020501f6017807d00620494013802b01d21b6c076407d805e173c052802b004e01ce3b4805c80a300143728001011a004c039802500a2173c05c80d70056009c02e80a9042a00ca028c02f0002023403b844b0062014414e802b232a0c3c283809d089e1f1a028c001011a01cc01280050dca01f418780270026017405486e30112023c05a810100a203940ea8109029200343f693a880fb019402e80a928b101ce1ba800500ca0004046800f00061b9402e89b5103e0f440ea807b0a2e00ac313802702b6038a000ca4300ba003c039800102b6009a000c001016e00aa039c0730002004c05b808f1e7600cc0158026806702d402e800f0eca04b40718032800301cc00080270c72050c03e4081806201b400780050dca02a4895407f8dca02a434340738c7201cc007806d0a5a01fc2e78081010a19ac01785e3012a1b6c9c488b110be16ac24984d70b42134204ac073001e01b403f8081005e178c31c86cb0926102c4308851151e03bc2bc408580e6003c0368081081210ac07790f1108a442c0428493283e00ba042c06d0812003c21580ef21e22114846807301023e8436d9389005d02060808829010200bc7d080ef08121c8436d90f1108a42343ad407f80da003c039803100fe04047d086db01021024042802e8103040431c808f0cd602042d084d680ff169c0078639105201fc204809f0cc901fe018806d0baa43c44228133028d01ce6c7800f0176001402e802700e61b9203ec0b5024501ce03981ff011d01ce31c84392af207fc3fe8101238a1b44145829b1dd205fc034c0db02120364014404b8062046c007404982de134401ec0a70a3d00ae0348073009253d414e929f075e00f49b18a61009600ac44f948d00523eb407580bf023a043c08a82fb0d9e1b3488a84cb09921bfc063876500fa187c2c38bfa80fb0e2c13e817c807b01cc01e91f306120242039c45704f2141a024c29d075e18ec469875f074a1b0c27b8049053a1d7c199833511a618ec27b83af074a4a7c039807d01fa01fc04e826a80ff028400d885a80fb0a743af833511a618ec27b83af074a0324911862302022982039c29d0ebe0cd41d783a50c76030404b922301f25232024d29f075e141c311831100e61c1c14e86d10192278407e403d94860ce405d80b1005e01dc37283af053a02ec223962d02821b6c10e83d9004900060348a430042026402e80250002012401e403fa2261d3c3aa803f005d012603291130ffe207c40187c90ffa201c846856f012a01fc01793eb0c361c8c89394072a5a01240ed83cf0bca0b9c15d9279035900061d580010ec6035c0494001807a01fc521809300d20094010809922261ff48858031001e00bc00082db27ba01f408d4081811e0404268406986f20032000c08d012618e40288101011e039407a926d0f5608fc39880008093014408085d30da5008605c802100920234024802100d2004c040838e809302bc77d80ab1fe608f402440af81563f2c05580af0cc63faa057c0af004202da057c02101561d541908ff3029a0e2c7f5843b015e38649628ed502fa) (q (ReplayFast.packedGroup 6 0x1840bc8703139a208c000801928264bfc0074019800200340ef400f80420154011400b802a001c2b28013001a01c40308081001600840318567139a000c0bc8005282603cc4fe86ff115d000e0188003002a004c01080070ace003c00c8e8a801f005400385670006003c00cc0cf0272004c006807100c202040678703002a001c2b2800100ee0ea401f898f012d003e0018015000e1594504800d002601c437f800b0a4a329c36540038042003caf58002801f004c0108087001e00740098021068d005e04a80150042001c2b2807b29e10056009800d00f1004e012801500610006014802b0002004c30280388027004c00b800d00e6022200bc0130002014401a8fba8027003400f8021000218140288013004e1a4c00c8fba802701a400380010c0a014401085650e12013c34980df1f75000600b8001012a00c2000c01b00261734000401b805e004e01080131a25005e01080131046002c00d8017005e079200bc007001a008403d85650e0214fc00b80708037004c0288025000e0034010854f00e21c042b385652bce01f4041848d20ba3dcc74e8fc100ea03740da88550066462cac940138026006c01ac485000e0034038870108fe159200dc0130036003400fc07100ba00c200dc02100d2001c00c85650e12037a00cc0212bed000600f800d004257dc5a280008027004c00c80950b9a003404486248033004c04a807f010d004e0178a3f005e3134028854f06722ebc00d8035003200dc0c181870312351c2f1801320b63efc82b88b10ffe0d8c08b803b22ca3f7201bcf991f36565c2f185730aea20548828bfc8033001c017800d004205fc00c81211f0a15b42b380792a9a1204067845c806b00bc079812902fe048400c402f801a55fa00dc0210d26174c19c8d470e421d7445887ff0256045a006c00d0056002c4118e4080333eec01a400d805600340208275004200143a6806d0062163c00c83f3008620d4089400d8056006c017802100d601940b78269001a30a4046400d80da01ac0108003001a41dc839811f1d6900be010874d00d64a540178091243d00be3a6806b0091006e010874d00d600f200cc06d0042208c990955701090026049802f001200ac02540098036016c00c80090c620c6c36e86df0e3e00dca96814b013e015c2e9881f111e14ac2bb809b00be161a00dc009063643d44ef809880331b5c004c009009a006c00486db2b520a2c26c87fd238a420402380190c723e8402984070b5e011402c805f01850116337856f2bd50026004801b008a0c6c3fe9101100e028c87a404580ce512a004c09d06361b7436f871f008a0e340508677049a01bca9680a3220221fca2591130446029498583cf103e1f142bb81bd02160a3c5ee820300121ef43d785310a72063c8b1813108fa022c0d540a5813a0284051910128e9028e38f86df0dba027433b806f2a5a0c6c41088b307a20f3c89381b706020ae419e80a50ff9028618d90f500df202440587ff1042514a022c09d0636011487a80a118a1011636e86df0e3e19dc02288151016028ca9640458e3e1b7c36e809d0cee01bc0228c5080df0c6c19e806f179652fc80d87fd036e0c04052c773021615dc10140a38636205440c8813220221fc45b881f2226041489383d10a3a0f3a050c80910161ffc40988210695015e1e88057079d027eacf805726150276015809d0b6a265a04ec02b1455026e0158a1080af06d402b40378efa202c45b88210eba0f4401b83ce813318c418d871f06b2203443d867c812f00a4012920880f700ac01c807d000e159c380802500f501f620f8021012a05dc23290ab0f0a01f486b4095802a00ac02e807100d600e2049c029005626f2011c0231a7501de1d780768123031406784da804701345648c011a2e3aec6a7401f80d618a200cc023003e00641ee82a50d99023e02e8070811b001c2b284f90e1215f4066408989f2021e003802108ca43f42004063817204d2000c063000102164e88000810302e4743407f817207ca03ecec3000101eeac5800080f352040004077817241b2039d09d000101c63a4800080db1d1c000406b8ec20002034c745000101963a1800080c31cbc000405f8e5a000202ec72b0001016605c8c7880a702e4499405181720f0a026c0b91911012e05c89da808f02e460d403f81722a8a01cc0b903e100ce03091ef00e1003e06780c501a213bc0074027804230a40134031800e0084a788b8a805f0014016c9af00570e24000402986f60002012c6bf0001006e35d8000801f464c001400d801a2854514400d8bc60092003c5d10b9a006c003800f0fbd001e000874d001a006c2e880210052001c10387de805300043a6800d0e92174437f84bf00361f7a012c5d91419003600086bf00021aec00640158d6a0002006c919001a005429f8021002d00362e8855f040257bc417800d0411006e00085d10712006c35d8e40803700041c485d10e9a1d2437f910f1c81005600080210aca56543a680050712209c00a80170e921cac0598e191329005e00086bf0d6a118200ac00104fa09fc3a4872b0165003e00082070a3d00360008021003627343a6800d213a10c42b480430059003600089cd0e9a006c010800d0ad2010c81184610d6a001a006c9cd0b9a006400a8017017a147c4e68053009a1604023874d0042) (ReplayFast.packedGroup 2 0x28001005200ac016804b137a28cc1be91130ffa1ffc8468807103e501c893952d079e0f4400484e705c206f40084001801a004c04780170002008401780152bee433a000c00100060084015826e8003002c00380150ace000c006801300e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38090 : (runProg 6 (evenMask 217) (s38090,get4 s38090 0) p38090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38090 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,Z7607,(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4862 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5496 u56 56) u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2452 u127 127),Z6406,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3818,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4980 u78 78),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u99 Z1847 99),(R Z5631 u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u99 Z2642 99),(R Z6802 u108 108),(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4301 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1196,Z5266,Z1196,Z1196⟩,⟨Z2032,Z5777,Z2032,Z2032⟩,⟨(R u121 Z2956 121),Z6986,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z602,(R (R Z4744 u12 12) u78 78),Z602,Z602⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5390,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u99 Z2232 99),Z6046,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3351,Z7295,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,Z7675,(R u65 Z30 65)⟩,⟨Z873,(R Z4883 u12 12),Z873,Z873⟩,⟨Z1741,Z5522,Z1741,Z1741⟩,⟨Z2495,Z6486,Z2495,Z2495⟩⟩,⟨⟨(R Z295 u78 78),Z3862,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u117 Z1062 117),(R Z5013 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R Z5671 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2674,Z6857,Z2674,Z2674⟩⟩,⟨⟨Z440,Z4391,Z440,Z440⟩,⟨(R u57 Z1245 57),(R (R Z5304 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2078,(R (R (R Z5815 u56 56) u120 120) u127 127),Z2078,Z2078⟩,⟨(R u57 Z3030 57),Z7062,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z653,(R Z4788 u12 12),Z653,Z653⟩,⟨(R Z1495 u125 125),(R (R (R Z5416 u56 56) u120 120) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2265 u12 12),Z6138,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3390,Z7383,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R Z7728 u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),(R Z4937 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1761,(R (R Z5556 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z6618,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4067 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1105,Z1105⟩,⟨Z1951,Z5711,Z1951,Z1951⟩,⟨(R Z2713 u120 120),Z6887,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z488 u78 78),Z4532,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5332,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2119 121),(R (R Z5844 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7141 u31 31) u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4813 u12 12),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1600,Z5437,Z1600,Z1600⟩,⟨(R Z2344 u125 125),Z6234,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3449,(R Z7459 u31 31),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3737,(R Z7808 u108 108),(R Z163 u12 12)⟩,⟨(R u84 Z948 84),(R Z4956 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5595 u56 56) u120 120),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2596,Z6725,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z341 7),Z4211,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5212,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R Z5746 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6923 u31 31),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z4681 u56 56) u120 120),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u92 Z1368 92),Z5356,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2171,Z5970,Z2171,Z2171⟩,⟨(R u126 Z3302 126),(R Z7211 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4839 u12 12),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1642,Z5468,Z1642,Z1642⟩,⟨Z2411,Z6326,Z2411,Z2411⟩,⟨Z3505,(R Z7533 u31 31),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z7620,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z4867 u12 12) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R Z5502 u127 127),Z1712,Z1712⟩,⟨Z2461,Z6430,Z2461,Z2461⟩⟩,⟨⟨Z247,Z3825,Z247,Z247⟩,⟨(R u84 Z1019 84),(R Z4985 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 Z1854 99),(R (R Z5640 u56 56) u120 120),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u99 Z2649 99),(R Z6814 u108 108),(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4311 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5271,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2053 u56 56),(R Z5788 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2963 121),(R Z7007 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z618,(R (R Z4749 u12 12) u78 78),Z618,Z618⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5395,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2243,Z6070,Z2243,Z2243⟩,⟨Z3357,Z7314,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3627,(R (R Z7701 u31 31) u108 108),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z885 u20 20),(R (R Z4888 u12 12) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1749,Z5530,Z1749,Z1749⟩,⟨(R Z2503 u108 108),Z6514,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z302 7),Z3868,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1076,(R (R Z5020 u78 78) u127 127),Z1076,Z1076⟩,⟨Z1919,(R (R Z5690 u56 56) u120 120),Z1919,Z1919⟩,⟨(R (R Z2691 u20 20) u56 56),Z6869,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z458,(R (R Z4412 u56 56) u120 120),Z458,Z458⟩,⟨(R u121 Z1270 121),Z5313,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u120 120),Z5821,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3034 57),Z7077,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4792 u12 12),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z5420,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2310,Z6158,Z2310,Z2310⟩,⟨Z3417,(R Z7407 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R Z7774 u31 31),(R u65 Z66 65)⟩,⟨Z915,(R Z4941 u78 78),Z915,Z915⟩,⟨(R u99 Z1792 99),(R Z5565 u127 127),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2560,(R Z6658 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z325 71),(R Z4080 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1113,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1113,Z1113⟩,⟨Z1957,Z5718,Z1957,Z1957⟩,⟨(R u117 Z2764 117),(R Z6892 u31 31),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4579 u56 56) u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1322,Z5338,Z1322,Z1322⟩,⟨(R u121 Z2126 121),(R Z5852 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3118 u108 108),Z7146,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4817 u12 12),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u127 127),Z5444,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2380 126),Z6262,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z7465,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3756,(R Z7813 u108 108),(R u84 Z179 84)⟩,⟨(R Z969 u67 67),(R (R (R Z4963 u56 56) u78 78) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1829,Z5603,Z1829,Z1829⟩,⟨Z2610,(R Z6744 u108 108),Z2610,Z2610⟩⟩,⟨⟨(R u71 Z361 71),Z4231,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z5225,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1998 u35 35),Z5755,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6940,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4723 u56 56) u120 120),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u92 Z1375 92),Z5365,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2186 u108 108),Z5986,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3318,Z7232,Z3318,Z3318⟩⟩,⟨⟨Z802,(R (R (R Z4846 u12 12) u56 56) u120 120),Z802,Z802⟩,⟨Z1656,Z5475,Z1656,Z1656⟩,⟨Z2423,Z6342,Z2423,Z2423⟩,⟨Z3521,(R Z7553 u108 108),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R Z7628 u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4873 u12 12) u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,Z5509,Z1726,Z1726⟩,⟨(R (R Z2477 u46 46) u64 64),Z6446,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z269,Z3837,Z269,Z269⟩,⟨(R Z1047 u53 53),(R Z4995 u78 78),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1870 u108 108),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u99 Z2656 99),Z6831,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u65 Z421 65),Z4339,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),Z5278,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2057,Z5796,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7025,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z638,(R Z4774 u12 12),Z638,Z638⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5402 u127 127),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2248,Z6094,Z2248,Z2248⟩,⟨Z3375,Z7337,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R Z7708 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),(R (R (R Z4901 u12 12) u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1753,Z5540,Z1753,Z1753⟩,⟨(R u57 Z2509 57),(R Z6570 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3882,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,(R Z5027 u78 78),Z1082,Z1082⟩,⟨Z1928,Z5696,Z1928,Z1928⟩,⟨(R u84 Z2696 84),Z6873,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4459 u56 56) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1277 121),Z5320,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2091 57),(R (R Z5829 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3058 121),(R Z7091 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z705,(R Z4797 u12 12),Z705,Z705⟩,⟨(R u126 Z1539 126),Z5425,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6182,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z7428,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z7785 u31 31),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R Z4946 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1797 99),(R (R Z5574 u56 56) u120 120),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u54 Z2567 54),Z6682,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4091 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5054 u56 56) u78 78) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1971 u118 118),Z5732,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6897 u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z517 u12 12),Z4627,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1341,Z5342,Z1341,Z1341⟩,⟨Z2138,(R Z5862 u127 127),Z2138,Z2138⟩,⟨(R u126 Z3205 126),Z7161,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4824 u12 12),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5453 u127 127),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u126 Z2391 126),Z6282,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3471,(R Z7479 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3762,(R Z7839 u108 108),(R u84 Z186 84)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4967 u78 78),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1833,Z5611,Z1833,Z1833⟩,⟨Z2614,Z6773,Z2614,Z2614⟩⟩,⟨⟨(R u71 Z365 71),(R Z4251 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z5240,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),Z5766,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),(R Z6950 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4736 u12 12) u78 78),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5372 u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2193,Z6010,Z2193,Z2193⟩,⟨Z3323,(R (R Z7261 u31 31) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z807 u78 78),(R Z4852 u12 12),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u1 Z1669 1),(R (R Z5485 u56 56) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2432,(R Z6366 u31 31),Z2432,Z2432⟩,⟨Z3545,(R Z7562 u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7658 u31 31),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z4877 u12 12),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1737,Z5515,Z1737,Z1737⟩,⟨Z2484,Z6470,Z2484,Z2484⟩⟩,⟨⟨Z286,Z3858,Z286,Z286⟩,⟨Z1054,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1054,Z1054⟩,⟨(R Z1897 u53 53),Z5661,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2661,(R Z6850 u31 31),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z428 65),Z4376,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,Z5296,Z1235,Z1235⟩,⟨Z2069,Z5805,Z2069,Z2069⟩,⟨(R u57 Z3020 57),(R Z7044 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4782 u12 12),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1474,(R Z5407 u127 127),Z1474,Z1474⟩,⟨Z2256,Z6118,Z2256,Z2256⟩,⟨Z3384,(R (R Z7366 u31 31) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7721,(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R Z4926 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1757,Z5545,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6594 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4039 u12 12) u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u54 Z1089 54),(R Z5034 u78 78),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u54 Z1936 54),(R Z5707 u127 127),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2706,(R Z6879 u108 108),Z2706,Z2706⟩⟩,⟨⟨Z481,(R (R Z4504 u56 56) u120 120),Z481,Z481⟩,⟨Z1288,Z5327,Z1288,Z1288⟩,⟨(R u57 Z2100 57),Z5838,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,(R Z7119 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),(R Z4804 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1581,(R Z5430 u127 127),Z1581,Z1581⟩,⟨Z2332,Z6202,Z2332,Z2332⟩,⟨Z3441,(R Z7455 u31 31),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3729,(R Z7789 u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z4952 u78 78),Z943,Z943⟩,⟨(R u99 Z1805 99),(R (R Z5584 u56 56) u120 120),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2576,(R Z6698 u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1128 u118 118),(R (R Z5205 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1976 u118 118),(R (R Z5740 u56 56) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6911,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z526,(R Z4647 u127 127),Z526,Z526⟩,⟨(R (R Z1363 u28 28) u31 31),Z5350,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5954,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7184 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z768,(R Z4832 u12 12),Z768,Z768⟩,⟨(R u92 Z1637 92),Z5462,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2404,Z6302,Z2404,Z2404⟩,⟨Z3498,Z7495,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3784,(R Z7851 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1837,(R (R Z5622 u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2634 u35 35),Z6788,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u71 Z369 71),Z4275,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R (R Z5255 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5771 u56 56) u120 120),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2951 121),(R Z6967 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u92 Z586 92),(R (R Z4740 u12 12) u78 78),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5380,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2210 u35 35),Z6026,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3333,Z7278,Z3333,Z3333⟩⟩,⟨⟨Z811,(R (R Z4858 u12 12) u127 127),Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5491 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2448 u127 127),Z6390,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3550,(R Z7599 u31 31),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R Z7608 u108 108),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R Z4863 u12 12),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5497,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2453 u127 127),(R Z6414 u31 31),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3821,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z4981 u78 78),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u99 Z1848 99),Z5632,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2644,Z6810,Z2644,Z2644⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4303 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),(R Z5267 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2035,(R (R Z5780 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u121 Z2957 121),(R Z6988 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,(R (R Z4745 u12 12) u78 78),Z609,Z609⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5391,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u99 Z2233 99),Z6050,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3352,(R Z7298 u31 31),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,Z7676,(R u65 Z31 65)⟩,⟨Z881,(R Z4884 u12 12),Z881,Z881⟩,⟨Z1743,Z5525,Z1743,Z1743⟩,⟨Z2500,(R Z6498 u31 31),Z2500,Z2500⟩⟩,⟨⟨Z296,Z3863,Z296,Z296⟩,⟨(R u117 Z1064 117),(R Z5014 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R (R Z5677 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2680,Z6858,Z2680,Z2680⟩⟩,⟨⟨Z446,Z4399,Z446,Z446⟩,⟨(R u57 Z1248 57),(R (R Z5310 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),(R Z5816 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3031 57),(R Z7064 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z654,(R Z4789 u12 12),Z654,Z654⟩,⟨(R Z1496 u125 125),(R Z5417 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2266 u12 12),Z6146,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3412,(R Z7384 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R Z7729 u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),(R Z4938 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1762,Z5560,Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z6622,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4068 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1107,(R Z5040 u78 78),Z1107,Z1107⟩,⟨Z1952,(R (R Z5714 u56 56) u120 120),Z1952,Z1952⟩,⟨(R u117 Z2757 117),Z6888,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z4543 u56 56) u120 120),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5333,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),(R Z5846 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u92 Z3104 92),(R Z7142 u31 31),(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4814 u12 12),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1601 u127 127),(R (R Z5440 u56 56) u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2345 u125 125),Z6238,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3451,Z7462,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3739,Z7809,(R Z164 u20 20)⟩,⟨(R u84 Z950 84),(R Z4958 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5598,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2602,(R Z6727 u108 108),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z342 7),Z4212,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5215,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2850 u56 56),Z6926,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z541 u67 67),(R (R Z4683 u56 56) u120 120),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u92 Z1372 92),Z5357,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2180,Z5974,Z2180,Z2180⟩,⟨(R u126 Z3306 126),Z7221,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4840 u12 12),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1646,(R (R Z5470 u56 56) u120 120),Z1646,Z1646⟩,⟨Z2413,Z6330,Z2413,Z2413⟩,⟨Z3506,(R (R Z7535 u31 31) u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,Z7621,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4868 u12 12),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1717,(R (R Z5506 u56 56) u120 120),Z1717,Z1717⟩,⟨Z2463,(R Z6434 u108 108),Z2463,Z2463⟩⟩,⟨⟨Z261,Z3830,Z261,Z261⟩,⟨Z1023,(R (R (R Z4988 u56 56) u78 78) u120 120),Z1023,Z1023⟩,⟨Z1856,Z5641,Z1856,Z1856⟩,⟨(R u99 Z2651 99),Z6823,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u1 Z402 1),Z4315,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1209 84),(R (R Z5274 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2054 u56 56),Z5790,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7010,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z620,(R (R (R Z4750 u12 12) u78 78) u127 127),Z620,Z620⟩,⟨(R u92 Z1443 92),(R Z5396 u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2244,Z6082,Z2244,Z2244⟩,⟨Z3359,Z7320,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7703 u31 31),Z35⟩,⟨(R Z887 u20 20),(R (R (R Z4891 u12 12) u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1750,Z5532,Z1750,Z1750⟩,⟨(R Z2505 u108 108),(R Z6518 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z304 7),Z3875,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,(R Z5022 u78 78),Z1077,Z1077⟩,⟨Z1924,(R Z5692 u127 127),Z1924,Z1924⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6870 u108 108),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z459,Z4416,Z459,Z459⟩,⟨(R u121 Z1271 121),Z5314,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,(R (R Z5825 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z7078 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4793 u12 12),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),Z5421,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6162,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3420,Z7408,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R Z7782 u31 31),(R u65 Z67 65)⟩,⟨Z917,(R Z4942 u78 78),Z917,Z917⟩,⟨(R u99 Z1793 99),Z5566,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u54 Z2561 54),Z6666,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4081 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,(R Z5045 u78 78),Z1114,Z1114⟩,⟨Z1959,(R (R Z5722 u56 56) u120 120),Z1959,Z1959⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6893,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z493,(R Z4587 u127 127),Z493,Z493⟩,⟨(R u92 Z1326 92),(R Z5339 u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u121 Z2128 121),(R (R Z5854 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),(R Z7148 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4819 u12 12),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1605 u127 127),Z5447,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2382 126),Z6270,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,Z7474,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3757,(R Z7833 u108 108),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),(R Z4964 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1830,(R (R Z5605 u56 56) u120 120),Z1830,Z1830⟩,⟨(R Z2611 u118 118),Z6758,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z362 71),Z4232,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R (R Z5232 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),(R (R Z5758 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),(R Z6942 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z573,(R (R Z4724 u56 56) u120 120),Z573,Z573⟩,⟨Z1378,Z5366,Z1378,Z1378⟩,⟨Z2187,(R Z5994 u31 31),Z2187,Z2187⟩,⟨Z3319,Z7242,Z3319,Z3319⟩⟩,⟨⟨Z803,(R Z4847 u12 12),Z803,Z803⟩,⟨Z1659,(R (R Z5478 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2428,Z6350,Z2428,Z2428⟩,⟨Z3522,Z7554,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7637,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z4874 u12 12),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5510,Z1729,Z1729⟩,⟨(R (R Z2478 u46 46) u64 64),Z6450,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3839,Z270,Z270⟩,⟨(R Z1048 u53 53),(R Z4996 u78 78),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1871,(R Z5652 u127 127),Z1871,Z1871⟩,⟨Z2657,Z6833,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z422 65),Z4347,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,(R (R Z5282 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2058,(R (R Z5799 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7031 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z641,(R Z4777 u12 12),Z641,Z641⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5403,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2250,Z6098,Z2250,Z2250⟩,⟨Z3378,Z7347,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,Z7718,(R u1 Z39 1)⟩,⟨(R u84 Z894 84),(R (R (R (R Z4902 u12 12) u56 56) u120 120) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1754,Z5542,Z1754,Z1754⟩,⟨(R u57 Z2515 57),(R Z6582 u31 31),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3883,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u54 Z1083 54),(R Z5029 u78 78),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u54 Z1930 54),(R (R Z5699 u56 56) u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2700,(R Z6874 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4460 u56 56) u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1279 121),(R (R Z5324 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2093 57),(R (R Z5835 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),Z7101,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4798 u12 12) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1541 126),Z5426,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2323,Z6186,Z2323,Z2323⟩,⟨Z3427,(R Z7430 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R Z7786 u31 31),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4949 u56 56) u78 78) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1799 99),Z5575,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2570,Z6686,Z2570,Z2570⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4093 u78 78),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1125 u118 118),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1973 u118 118),(R (R Z5735 u56 56) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6898,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z518 u12 12),Z4628,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1355,Z5344,Z1355,Z1355⟩,⟨Z2140,(R (R Z5866 u56 56) u120 120),Z2140,Z2140⟩,⟨(R u126 Z3206 126),Z7164,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z754,(R Z4828 u12 12),Z754,Z754⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5454,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2401,Z6286,Z2401,Z2401⟩,⟨Z3472,(R Z7483 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3763,(R Z7843 u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z1003 84),(R Z4968 u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1834,(R (R Z5614 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2617,(R Z6775 u108 108),Z2617,Z2617⟩⟩,⟨⟨(R u71 Z366 71),Z4255,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R (R Z5244 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5767 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2947 57),Z6953,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u92 Z580 92),(R (R Z4737 u12 12) u78 78),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 Z1423 92),Z5374,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2195,(R Z6014 u108 108),Z2195,Z2195⟩,⟨Z3325,(R Z7263 u31 31),Z3325,Z3325⟩⟩,⟨⟨(R Z808 u78 78),(R Z4853 u12 12),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u1 Z1678 1),Z5486,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2434,Z6370,Z2434,Z2434⟩,⟨Z3546,Z7572,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7661,(R u65 Z23 65)⟩,⟨Z859,(R (R (R Z4880 u12 12) u56 56) u120 120),Z859,Z859⟩,⟨Z1738,(R (R Z5518 u56 56) u120 120),Z1738,Z1738⟩,⟨Z2488,Z6474,Z2488,Z2488⟩⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,⟨(R u117 Z1056 117),(R Z5010 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1899,Z5665,Z1899,Z1899⟩,⟨Z2666,(R (R Z6852 u31 31) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z430 65),Z4379,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5297 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,(R Z5806 u127 127),Z2071,Z2071⟩,⟨(R u57 Z3021 57),(R Z7049 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4783 u12 12) u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1485,(R (R Z5409 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2259,Z6122,Z2259,Z2259⟩,⟨Z3385,(R Z7367 u31 31),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,Z7722,(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R Z4927 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1758,(R (R Z5548 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R Z6598 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4047 u12 12) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u54 Z1092 54),(R (R Z5035 u78 78) u127 127),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1937,Z5708,Z1937,Z1937⟩,⟨(R u84 Z2707 84),Z6884,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z482,(R Z4511 u127 127),Z482,Z482⟩,⟨Z1296,Z5328,Z1296,Z1296⟩,⟨(R u121 Z2112 121),(R (R Z5840 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7122,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4805 u12 12),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1582,Z5432,Z1582,Z1582⟩,⟨Z2334,Z6214,Z2334,Z2334⟩,⟨Z3443,(R Z7456 u31 31),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3732,(R (R Z7791 u31 31) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),(R Z4953 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u99 Z1808 99),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u54 Z2579 54),Z6702,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z337 7),Z4191,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z5206,Z1129,Z1129⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨Z2825,(R Z6913 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z529,Z4651,Z529,Z529⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5351 u127 127),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5958,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7196,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z772,(R (R (R Z4835 u12 12) u56 56) u120 120),Z772,Z772⟩,⟨(R u92 Z1638 92),Z5465,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2406,Z6306,Z2406,Z2406⟩,⟨Z3500,Z7506,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3789,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1009 84),(R Z4977 u78 78),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1838,Z5626,Z1838,Z1838⟩,⟨Z2635,(R Z6789 u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z370 71),Z4279,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),Z5256,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5772,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2952 121),Z6976,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u92 Z589 92),(R (R Z4741 u12 12) u78 78),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5381 u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2213 u35 35),Z6030,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3337,(R Z7279 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),(R Z4859 u12 12),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2449,Z6394,Z2449,Z2449⟩,⟨Z3551,(R (R Z7601 u31 31) u108 108),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,Z7618,(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4865 u12 12) u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),(R Z5498 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z6418,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3823,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1015 84),(R Z4983 u78 78),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 Z1850 99),(R (R Z5635 u56 56) u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u99 Z2645 99),Z6812,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4304 u56 56) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5268,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2041,(R (R Z5786 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u121 Z2961 121),(R Z7003 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z611,(R (R Z4746 u12 12) u78 78),Z611,Z611⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5392,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2234,Z6054,Z2234,Z2234⟩,⟨Z3353,Z7301,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z7677,(R u65 Z32 65)⟩,⟨Z882,(R (R (R Z4886 u12 12) u56 56) u120 120),Z882,Z882⟩,⟨Z1744,Z5526,Z1744,Z1744⟩,⟨(R Z2501 u108 108),Z6502,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R Z297 u78 78),Z3864,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u117 Z1067 117),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),(R (R Z5684 u56 56) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6859 u108 108),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z450,Z4400,Z450,Z450⟩,⟨(R u121 Z1265 121),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2080 u120 120),Z5817,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3032 57),(R Z7073 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z657,(R Z4790 u12 12),Z657,Z657⟩,⟨(R Z1497 u125 125),Z5418,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2295,Z6150,Z2295,Z2295⟩,⟨Z3413,Z7386,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R Z7770 u31 31),(R u65 Z64 65)⟩,⟨Z907,(R Z4939 u78 78),Z907,Z907⟩,⟨Z1763,(R (R Z5563 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6626,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4076 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R (R Z5041 u78 78) u127 127),Z1108,Z1108⟩,⟨Z1954,Z5715,Z1954,Z1954⟩,⟨(R u117 Z2758 117),Z6889,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z490,(R Z4551 u127 127),Z490,Z490⟩,⟨(R u92 Z1315 92),Z5334,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u121 Z2123 121),(R (R Z5850 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u92 Z3106 92),(R Z7143 u31 31),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4815 u12 12),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1602 u127 127),Z5441,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2346 u125 125),Z6250,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3452,Z7463,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3741,Z7810,(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z952 84),(R Z4959 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5601,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2607 u118 118),(R Z6739 u31 31),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 Z343 7),Z4219,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R (R Z5219 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2863 117),(R Z6928 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4691 u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u92 Z1373 92),(R (R Z5360 u56 56) u120 120),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2183 u108 108),Z5978,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7223 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4841 u12 12),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u92 Z1649 92),Z5471,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2415,(R Z6334 u108 108),Z2415,Z2415⟩,⟨Z3517,(R Z7537 u31 31),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,Z7622,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z4869 u12 12),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1723,Z1723⟩,⟨Z2472,Z6438,Z2472,Z2472⟩⟩,⟨⟨Z267,Z3833,Z267,Z267⟩,⟨Z1044,(R Z4989 u78 78),Z1044,Z1044⟩,⟨Z1857,(R (R Z5644 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2652,(R Z6825 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z415 65),Z4327,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1213 84),Z5275,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2055 u56 56),(R (R Z5793 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7022,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z621,(R Z4772 u12 12),Z621,Z621⟩,⟨Z1447,(R (R Z5400 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2245,(R Z6086 u108 108),Z2245,Z2245⟩,⟨Z3372,Z7326,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7706,(R u1 Z36 1)⟩,⟨(R Z888 u20 20),(R (R Z4893 u12 12) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1751,Z5535,Z1751,Z1751⟩,⟨(R Z2506 u108 108),Z6526,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 Z305 7),Z3880,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,(R Z5023 u78 78),Z1079,Z1079⟩,⟨Z1925,Z5693,Z1925,Z1925⟩,⟨Z2694,Z6871,Z2694,Z2694⟩⟩,⟨⟨Z460,(R Z4419 u127 127),Z460,Z460⟩,⟨(R u121 Z1274 121),Z5317,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2086 57),Z5826,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),Z7079,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4794 u12 12),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),Z5423,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6166,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,Z7417,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R (R Z7783 u31 31) u108 108),(R u65 Z68 65)⟩,⟨Z932,(R Z4944 u78 78),Z932,Z932⟩,⟨(R u99 Z1794 99),(R (R Z5569 u56 56) u120 120),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2564,(R Z6674 u108 108),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z330 71),(R Z4084 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1116,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1116,Z1116⟩,⟨Z1961,Z5723,Z1961,Z1961⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6895,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4611 u56 56) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u92 Z1328 92),Z5340,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2131,(R (R Z5860 u56 56) u120 120),Z2131,Z2131⟩,⟨(R u126 Z3202 126),Z7158,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4820 u12 12),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R (R Z5451 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u126 Z2386 126),Z6274,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,(R Z7475 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3759,Z7835,(R u84 Z183 84)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z4965 u78 78) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1831,Z5606,Z1831,Z1831⟩,⟨(R Z2612 u118 118),(R Z6760 u108 108),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4241 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5234 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5759,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2940 57),Z6943,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u92 Z575 92),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1384,(R (R Z5370 u56 56) u120 120),Z1384,Z1384⟩,⟨(R Z2188 u108 108),Z5998,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3321,(R Z7244 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z805 u78 78),(R Z4849 u12 12),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u1 Z1666 1),Z5479,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,Z6354,Z2429,Z2429⟩,⟨Z3524,Z7555,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7654 u31 31),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R Z4875 u12 12) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,Z5511,Z1734,Z1734⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6458 u31 31),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z271,Z3841,Z271,Z271⟩,⟨(R Z1049 u53 53),(R (R (R Z4999 u56 56) u78 78) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1894 u53 53),Z5657,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u99 Z2658 99),Z6834,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4357 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),(R (R Z5289 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2061,Z5800,Z2061,Z2061⟩,⟨Z3018,(R Z7032 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z644,(R Z4778 u12 12),Z644,Z644⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5405 u56 56) u120 120),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2253,Z6110,Z2253,Z2253⟩,⟨Z3380,(R Z7362 u31 31),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R Z7719 u108 108),(R u1 Z40 1)⟩,⟨Z895,(R (R Z4903 u12 12) u127 127),Z895,Z895⟩,⟨Z1755,Z5543,Z1755,Z1755⟩,⟨(R u57 Z2521 57),(R (R Z6586 u31 31) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z310 7),Z3885,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u54 Z1086 54),(R Z5030 u78 78),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1931,(R (R Z5705 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u84 Z2701 84),Z6875,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z470,(R (R Z4501 u56 56) u120 120),Z470,Z470⟩,⟨(R u121 Z1280 121),Z5325,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),Z7112,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4801 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),(R (R Z5428 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2325,Z6190,Z2325,Z2325⟩,⟨Z3428,Z7438,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z87,Z3725,(R (R Z7787 u31 31) u108 108),Z87⟩,⟨(R Z941 u20 20),(R Z4950 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 Z1802 99),(R Z5576 u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u54 Z2572 54),(R Z6690 u108 108),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z334,(R Z4099 u78 78),Z334,Z334⟩,⟨(R Z1126 u118 118),(R (R Z5056 u78 78) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1974 u118 118),Z5736,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6899,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z519,(R (R Z4639 u56 56) u120 120),Z519,Z519⟩,⟨Z1361,Z5345,Z1361,Z1361⟩,⟨Z2151,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2151,Z2151⟩,⟨(R u126 Z3209 126),Z7176,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z758,(R Z4829 u12 12),Z758,Z758⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5457,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2402,Z6294,Z2402,Z2402⟩,⟨Z3489,(R Z7484 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3764,(R Z7844 u108 108),(R Z189 u67 67)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4969 u78 78),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1835,Z5615,Z1835,Z1835⟩,⟨Z2620,Z6785,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z367 71),Z4259,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z5245,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z5768,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6955 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z583,(R (R Z4738 u12 12) u78 78),Z583,Z583⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5375,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2196,Z6018,Z2196,Z2196⟩,⟨Z3326,Z7266,Z3326,Z3326⟩⟩,⟨⟨Z809,(R (R (R Z4856 u12 12) u56 56) u120 120),Z809,Z809⟩,⟨(R Z1680 u35 35),(R Z5487 u127 127),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2438,Z6382,Z2438,Z2438⟩,⟨Z3547,(R Z7574 u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,Z7673,(R u65 Z28 65)⟩,⟨Z864,(R Z4881 u12 12),Z864,Z864⟩,⟨Z1739,Z5519,Z1739,Z1739⟩,⟨Z2489,(R Z6478 u108 108),Z2489,Z2489⟩⟩,⟨⟨Z292,Z3860,Z292,Z292⟩,⟨(R u117 Z1058 117),(R (R Z5011 u78 78) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),Z5666,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2668,(R Z6854 u31 31),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5300 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2074,(R (R Z5808 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u57 Z3022 57),Z7053,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4785 u12 12),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1487,(R Z5411 u127 127),Z1487,Z1487⟩,⟨Z2263,Z6126,Z2263,Z2263⟩,⟨Z3386,(R Z7368 u31 31),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R Z7723 u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1759,Z5549,Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z6610,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4061 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z5036 u78 78),Z1103,Z1103⟩,⟨(R u54 Z1940 54),Z5709,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u84 Z2708 84),Z6885,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z486,Z4523,Z486,Z486⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5329,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z5841,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7124 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4810 u12 12) u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1590,Z5433,Z1590,Z1590⟩,⟨Z2336,Z6222,Z2336,Z2336⟩,⟨Z3445,(R (R Z7457 u31 31) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R (R Z7792 u31 31) u108 108),Z141⟩,⟨(R u84 Z945 84),(R Z4954 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5586 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R Z2584 u58 58),Z6710,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z339 7),Z4195,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z5208,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z5742 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2842,Z6918,Z2842,Z2842⟩⟩,⟨⟨Z535,(R (R Z4663 u56 56) u120 120),Z535,Z535⟩,⟨(R Z1365 u28 28),Z5353,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5962,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z7198 u108 108),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z774,(R Z4836 u12 12),Z774,Z774⟩,⟨(R u92 Z1639 92),Z5466,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2407,(R Z6314 u31 31),Z2407,Z2407⟩,⟨Z3501,Z7516,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3799,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z4978 u78 78) u127 127),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1839 u35 35),(R (R Z5629 u56 56) u120 120),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R Z2637 u35 35),Z6790,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨Z386,Z4283,Z386,Z386⟩,⟨Z1182,Z5258,Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z5773 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R Z6978 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4742 u12 12) u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u92 Z1430 92),(R (R Z5387 u56 56) u120 120),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u99 Z2226 99),Z6038,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3339,(R Z7283 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z817 1),(R Z4860 u12 12),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5493 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2450 u127 127),Z6398,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3563,(R Z7603 u31 31),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R Z7619 u108 108),(R u1 Z7 1)⟩,⟨(R u1 Z830 1),(R Z4866 u12 12),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1704 65),(R (R Z5500 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,Z6426,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3824,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z4984 u78 78),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u99 Z1851 99),Z5636,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u99 Z2647 99),Z6813,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u1 Z398 1),Z4305,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5270,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2052,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2052,Z2052⟩,⟨(R u121 Z2962 121),(R (R Z7005 u31 31) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z615,(R (R (R (R Z4748 u12 12) u56 56) u78 78) u120 120),Z615,Z615⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5394 u56 56) u120 120),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2238 u108 108),Z6058,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3355,(R Z7303 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R Z7699 u31 31),(R u65 Z33 65)⟩,⟨Z884,(R Z4887 u12 12),Z884,Z884⟩,⟨Z1746,(R (R Z5529 u56 56) u120 120),Z1746,Z1746⟩,⟨(R Z2502 u108 108),Z6510,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R Z298 u78 78),Z3866,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1070,(R Z5019 u78 78),Z1070,Z1070⟩,⟨(R u117 Z1914 117),Z5687,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2690 u20 20),Z6861,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z457,(R (R Z4411 u56 56) u120 120),Z457,Z457⟩,⟨(R u121 Z1268 121),(R Z5312 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2081 u120 120),(R (R Z5820 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3033 57),Z7076,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z663,(R Z4791 u12 12),Z663,Z663⟩,⟨(R Z1498 u125 125),Z5419,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2308,(R Z6154 u108 108),Z2308,Z2308⟩,⟨Z3415,Z7405,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R (R Z7772 u31 31) u108 108),(R u65 Z65 65)⟩,⟨Z909,(R Z4940 u78 78),Z909,Z909⟩,⟨Z1764,Z5564,Z1764,Z1764⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6654,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4079 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1110,(R Z5042 u78 78),Z1110,Z1110⟩,⟨Z1955,(R Z5716 u127 127),Z1955,Z1955⟩,⟨(R u117 Z2761 117),Z6890,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4577 u56 56) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u92 Z1317 92),(R (R Z5337 u56 56) u120 120),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u121 Z2125 121),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u92 Z3115 92),(R Z7144 u31 31),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4816 u12 12),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1603 u127 127),(R Z5442 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2377 126),(R Z6258 u31 31),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,(R Z7464 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3752,(R Z7812 u108 108),(R (R Z166 u12 12) u20 20)⟩,⟨Z958,(R Z4960 u78 78),Z958,Z958⟩,⟨Z1818,Z5602,Z1818,Z1818⟩,⟨(R Z2608 u118 118),Z6742,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z344 7),Z4223,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5221 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z5752 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2864 117),(R Z6937 u31 31),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z544 u67 67),(R (R Z4699 u56 56) u120 120),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u92 Z1374 92),Z5361,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R Z2185 u108 108),Z5982,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3317,Z7225,Z3317,Z3317⟩⟩,⟨⟨Z791,(R Z4842 u12 12),Z791,Z791⟩,⟨Z1652,(R Z5472 u127 127),Z1652,Z1652⟩,⟨Z2417,Z6338,Z2417,Z2417⟩,⟨Z3519,Z7552,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R Z7623 u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z4870 u12 12),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,(R Z5508 u127 127),Z1724,Z1724⟩,⟨(R (R Z2475 u46 46) u64 64),Z6442,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z268,Z3835,Z268,Z268⟩,⟨(R Z1046 u53 53),(R (R Z4990 u78 78) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1860,(R (R Z5650 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u99 Z2655 99),(R Z6830 u31 31),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u65 Z418 65),Z4331,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),(R Z5276 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2056 u56 56),Z5794,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7023 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z625,(R Z4773 u12 12),Z625,Z625⟩,⟨Z1464,Z5401,Z1464,Z1464⟩,⟨Z2247,Z6090,Z2247,Z2247⟩,⟨Z3373,Z7332,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z7707,(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R (R (R Z4895 u12 12) u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1752,(R (R Z5539 u56 56) u120 120),Z1752,Z1752⟩,⟨Z2507,Z6530,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u54 Z1080 54),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u54 Z1927 54),(R (R Z5695 u56 56) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2695,Z6872,Z2695,Z2695⟩⟩,⟨⟨(R Z461 u12 12),Z4428,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1276 121),Z5319,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),(R Z5827 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z7089,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4796 u12 12) u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),Z5424,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6178,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,Z7420,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R Z7784 u31 31),(R u65 Z69 65)⟩,⟨Z935,(R Z4945 u78 78),Z935,Z935⟩,⟨(R u99 Z1796 99),Z5570,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u54 Z2566 54),Z6678,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4089 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1119,(R (R Z5050 u78 78) u127 127),Z1119,Z1119⟩,⟨Z1963,(R (R Z5729 u56 56) u120 120),Z1963,Z1963⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6896,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4619 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1339,Z5341,Z1339,Z1339⟩,⟨Z2136,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2136,Z2136⟩,⟨(R u126 Z3203 126),(R Z7159 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4823 u12 12) u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5452,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u126 Z2388 126),(R Z6278 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,Z7477,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3760,(R Z7838 u108 108),(R u84 Z184 84)⟩,⟨(R u84 Z1000 84),(R Z4966 u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1832,Z5609,Z1832,Z1832⟩,⟨Z2613,Z6767,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4243 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z5237,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),(R (R Z5765 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),Z6947,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z577,(R (R Z4735 u12 12) u78 78),Z577,Z577⟩,⟨Z1393,Z5371,Z1393,Z1393⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨Z3322,(R Z7259 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R Z806 u78 78),(R Z4850 u12 12),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u1 Z1668 1),(R Z5480 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2431,Z6358,Z2431,Z2431⟩,⟨Z3525,(R Z7561 u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R (R Z7656 u31 31) u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4876 u12 12),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,Z5513,Z1735,Z1735⟩,⟨Z2482,Z6462,Z2482,Z2482⟩⟩,⟨⟨Z285,Z3854,Z285,Z285⟩,⟨(R u117 Z1053 117),(R (R Z5001 u78 78) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1895 u53 53),(R (R Z5660 u56 56) u120 120),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u99 Z2659 99),(R Z6835 u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4359 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1232 u120 120),(R (R Z5295 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2067,(R (R Z5804 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u57 Z3019 57),(R Z7033 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4781 u12 12) u56 56) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5406,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2254,Z6114,Z2254,Z2254⟩,⟨Z3382,(R Z7364 u31 31),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,Z7720,(R u1 Z41 1)⟩,⟨Z897,(R Z4922 u78 78),Z897,Z897⟩,⟨Z1756,Z5544,Z1756,Z1756⟩,⟨(R u121 Z2535 121),(R Z6590 u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3886,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R (R (R Z5033 u56 56) u78 78) u120 120),Z1088,Z1088⟩,⟨(R u54 Z1934 54),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u84 Z2702 84),Z6876,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z476,(R (R Z4503 u56 56) u120 120),Z476,Z476⟩,⟨Z1282,(R Z5326 u127 127),Z1282,Z1282⟩,⟨(R u57 Z2097 57),(R Z5837 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3069 u127 127),(R Z7114 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4803 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1547 u78 78),Z5429,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2330,(R Z6198 u31 31),Z2330,Z2330⟩,⟨Z3430,(R Z7440 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3727,(R Z7788 u31 31),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z4951 u78 78) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1803 99),(R (R Z5578 u56 56) u120 120),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u54 Z2573 54),(R Z6694 u108 108),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4100 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1127 u118 118),Z5198,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1975 u118 118),(R Z5737 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6900,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z523,(R (R Z4640 u56 56) u120 120),Z523,Z523⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5349 u56 56) u120 120),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7182,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z761,(R Z4830 u12 12),Z761,Z761⟩,⟨Z1635,(R (R Z5461 u56 56) u120 120),Z1635,Z1635⟩,⟨Z2403,Z6298,Z2403,Z2403⟩,⟨Z3491,(R Z7485 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z194,Z3776,Z7846,Z194⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z4973 u78 78),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1836,(R Z5616 u127 127),Z1836,Z1836⟩,⟨Z2626,Z6787,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z368 71),Z4271,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z5251,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z5769,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z6965,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u92 Z584 92),(R (R Z4739 u12 12) u78 78),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 Z1426 92),(R (R Z5379 u56 56) u120 120),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2202,Z6022,Z2202,Z2202⟩,⟨Z3328,(R Z7268 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z810 u78 78),(R Z4857 u12 12),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5488,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2440,(R Z6386 u108 108),Z2440,Z2440⟩,⟨Z3548,Z7582,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7674 u108 108),(R u65 Z29 65)⟩,⟨Z869,(R (R Z4882 u12 12) u127 127),Z869,Z869⟩,⟨Z1740,(R Z5520 u127 127),Z1740,Z1740⟩,⟨Z2490,Z6482,Z2490,Z2490⟩⟩,⟨⟨(R Z294 u78 78),Z3861,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1060,(R Z5012 u78 78),Z1060,Z1060⟩,⟨Z1902,(R (R Z5669 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2669,(R Z6855 u31 31),Z2669,Z2669⟩⟩,⟨⟨Z436,Z4383,Z436,Z436⟩,⟨(R u57 Z1244 57),Z5301,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2077 u120 120),(R (R Z5814 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3029 57),(R Z7059 u31 31),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z651,(R Z4786 u12 12),Z651,Z651⟩,⟨Z1490,(R (R Z5415 u56 56) u120 120),Z1490,Z1490⟩,⟨(R Z2264 u12 12),(R Z6134 u31 31),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3388,Z7374,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R Z7727 u108 108),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),(R Z4935 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1760,(R Z5550 u127 127),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6614 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4063 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1104,(R Z5037 u78 78),Z1104,Z1104⟩,⟨(R u54 Z1943 54),Z5710,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u84 Z2712 84),Z6886,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R Z487 u78 78),Z4531,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5330,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R Z5842 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7139 u31 31),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4811 u12 12),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1591,Z5435,Z1591,Z1591⟩,⟨(R Z2342 u125 125),Z6226,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,(R Z7458 u31 31),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3735,(R (R Z7793 u31 31) u108 108),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z947 84),(R Z4955 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5590,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2589,Z6713,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z340 7),Z4207,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z5209,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2843,Z6920,Z2843,Z2843⟩⟩,⟨⟨Z538,Z4668,Z538,Z538⟩,⟨(R (R Z1366 u28 28) u31 31),Z5355,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2167,Z5966,Z2167,Z2167⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z7209,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z778,(R (R Z4837 u12 12) u127 127),Z778,Z778⟩,⟨Z1640,Z5467,Z1640,Z1640⟩,⟨Z2409,Z6318,Z2409,Z2409⟩,⟨Z3503,(R Z7518 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3800,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z4979 u78 78),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u99 Z1845 99),Z5630,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2640,Z6800,Z2640,Z2640⟩⟩,⟨⟨Z387,Z4291,Z387,Z387⟩,⟨Z1184,(R (R Z5265 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2030,(R (R Z5776 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6980,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,(R (R Z4743 u12 12) u78 78),Z599,Z599⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5388,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u99 Z2230 99),Z6042,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3341,(R Z7288 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z821 1),(R Z4861 u12 12),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5494,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2451 u127 127),Z6402,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3564,Z7606,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38090 ok38090)
