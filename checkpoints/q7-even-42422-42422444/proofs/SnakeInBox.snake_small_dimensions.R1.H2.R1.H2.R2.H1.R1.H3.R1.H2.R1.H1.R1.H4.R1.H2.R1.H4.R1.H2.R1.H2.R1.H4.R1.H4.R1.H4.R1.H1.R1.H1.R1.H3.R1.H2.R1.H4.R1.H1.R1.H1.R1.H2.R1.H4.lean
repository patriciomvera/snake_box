import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s31258 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 1071957877793341482) (lf 90117)) (node (lf 11476967587) (lf 117654858416139) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1008923970718318650) (lf 14161584323) (lf 14161584323)) (node (lf 7181459523) (lf 7453376393276635529224) (lf 7181459523) (lf 7181459523))) (node (node (lf 1400971) (lf 85770967138332) (lf 1400971) (lf 1400971)) (node (lf 58827831861283) (lf 954848888547131420) (lf 58827831861283) (lf 58827831861283)) (node (lf 8043708269824413548682) (lf 9150548947436481200212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1648378493627318318) (lf 6051207677487115059220) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14161191059) (lf 954862086109429812) (lf 14161191059) (lf 14161191059)) (node (lf 1450157) (lf 8265060173910305767468) (lf 1450157) (lf 1450157)) (node (lf 1728595) (lf 1103478675661520916) (lf 1728595) (lf 1728595)) (node (lf 16577847519) (lf 7674584207470803320854) (lf 16577847519) (lf 16577847519))) (node (node (lf 1279039888305635340) (lf 9329000506) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12416639157) (lf 981883681927544884) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 5682263782215928414216) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 7674584212968361459744) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138823) (lf 3391845) (lf 936856486981271620) (lf 1138823)) (node (lf 12148056227) (lf 1026943869403299936) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289283) (lf 8043699256020504772672) (lf 117111747289283) (lf 117111747289283)) (node (lf 134155788370116) (lf 7674512144379207122956) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 7527046280383705464964) (lf 1008892084880637963) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 8412670146501176623132) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 8412724221582542372950) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 6051252713483388846100) (lf 974899) (lf 974899))) (node (node (lf 99516339626131) (lf 98963160465415) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 8412697176895033917484) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1103473178908606496) (lf 14698569875) (lf 14698569875)) (node (lf 3449251) (lf 7674638250666331865110) (lf 3449251) (lf 3449251))) (node (node (lf 121506572181645) (lf 1008911878976176192) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 1026920777309962294) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 7305586267904576503816) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 101165808025632) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3424627) (lf 8781541999571487998020) (lf 2483134469)) (node (lf 56628540203047) (lf 1117018061242564708) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 8412724209487914467392) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526567) (lf 7453178237092054122508) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433735) (lf 94567328596012) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 7084360466799689891884) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 1026943867457142880) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 8191102047635353419796) (lf 2040053) (lf 2040053))) (node (node (lf 3691241495) (lf 981884783385329718) (lf 3691241495) (lf 3691241495)) (node (lf 9002857885867424759956) (lf 8412535051706494795828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 1103512761596231716) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 7674755344256643710998) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 1035940071326973963) (lf 6375858207) (lf 6375858207)) (node (lf 11732412989545260630046) (lf 8043744286519220420662) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909938767) (lf 7674566185375712411656) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375425) (lf 7305766427282834440228) (lf 3375425) (lf 3375425)))) (node (node (node (lf 581639) (lf 100064618266635) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 6715425576528734748700) (lf 12416589991) (lf 12416589991)) (node (lf 14027382921) (lf 8486466156383682871372) (lf 14027382921) (lf 14027382921)) (node (lf 7449960491) (lf 7453250294686092181516) (lf 7449960491) (lf 7449960491))) (node (node (lf 10805715085) (lf 1035922481624170540) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 918828887084318764) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292496) (lf 1103492968507588616) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023639) (lf 999880488116797460) (lf 2023639) (lf 2023639))) (node (node (lf 32437673631771) (lf 105557411708939) (lf 32437673631771) (lf 32437673631771)) (node (lf 101717107957911) (lf 8043699249423435006004) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976533143) (lf 1103503967247908926) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244315) (lf 7010510430214329516058) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454621) (lf 116557561544788) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 954868679756480570) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818464) (lf 8191102041038283653128) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260747) (lf 7674737338654227218470) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286727) (lf 3539291) (lf 7453376411968333201450) (lf 286727)) (node (lf 12013854883) (lf 1008926172358901850) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 1035947767908483130) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 5534689831825006821388) (lf 15504007363) (lf 15504007363))) (node (node (lf 42334217805837) (lf 864776894657298443) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218878664867) (lf 7527136358968959959068) (lf 96218878664867) (lf 96218878664867)) (node (lf 1679437) (lf 9150566961834990714964) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 7010438369321756573716) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 963869282075574283) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 9150503889449974857772) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 134700107366420) (lf 6107619411) (lf 6107619411)) (node (lf 16510730462) (lf 7010510428015306260502) (lf 16510730462) (lf 16510730462))) (node (node (lf 88521223397517) (lf 918839886160166976) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622839) (lf 1008905279691817012) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287405265141786) (lf 828743704423596040) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162411) (lf 7305658338692754096160) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3342697) (lf 108864000032838) (lf 1204363)) (node (lf 125906229436579) (lf 123154362876000) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369609413) (lf 8043735284817523802176) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 5682272791614206427148) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 1035913685531148316) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 963856089278496796) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 9150611998930776129622) (lf 121510062301325) (lf 121510062301325)) (node (lf 1666396739890462770) (lf 828750302298767380) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670533) (lf 1116991671687872523) (lf 117108525670533) (lf 117108525670533)) (node (lf 819754100241744018) (lf 8412724198492798189612) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1531270608053633044) (lf 1103486373048336416) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 936849887629803542) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 1035933476740448320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 8265006136212335362102) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 675614717875765256) (lf 15101305037) (lf 15101305037)) (node (lf 3408183) (lf 7674728328156437577760) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 8781560015069509140550) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 1117019159478976523) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736550504854511622) (lf 8486529200181396406336) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143297191) (lf 7010483400919983849484) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 918828891043889196) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 8264952087519248678956) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 1035953265735155812) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 765693307493105684) (lf 2023543) (lf 2023543))) (node (node (lf 100065692762246) (lf 1026920779659116598) (lf 100065692762246) (lf 100065692762246)) (node (lf 1499191) (lf 954862082686664756) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 134701583761450) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326223) (lf 999881587628425238) (lf 3326223) (lf 3326223))) (node (node (lf 2214830097) (lf 1117004867103031372) (lf 2214830097) (lf 2214830097)) (node (lf 12819292335) (lf 9150548930943806783542) (lf 12819292335) (lf 12819292335)) (node (lf 12913148743045081579550) (lf 6125057697579801018376) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522881) (lf 8781541981979301953572) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 117656804573195) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 8043591149838238384156) (lf 11879620745) (lf 11879620745)) (node (lf 1613961) (lf 8412697194487219961932) (lf 1613961) (lf 1613961)) (node (lf 61030076604459) (lf 7305703363693911605260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 1116987274916986924) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 94565114003500) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448525) (lf 1103464381473275916) (lf 14027448525) (lf 14027448525)) (node (lf 16577650871) (lf 6051252714582900473878) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897410068490) (lf 116557292929082) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802102669479) (lf 8265096207105371308084) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711868629) (lf 1103492972668338246) (lf 16711868629) (lf 16711868629)) (node (lf 3375389) (lf 828755800259641370) (lf 3375389) (lf 3375389))) (node (node (lf 123158188531868) (lf 981902375571374166) (lf 123158188531868) (lf 123158188531868)) (node (lf 869299194305118368) (lf 105560230330426) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101321425) (lf 7010528434717234380808) (lf 15101321425) (lf 15101321425)) (node (lf 3342673) (lf 8191264187117543702566) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 891813893100847152) (lf 286739)) (node (lf 8338730055520019054755) (lf 1026940568519524363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1035951066443415610) (lf 1613893) (lf 1613893)) (node (lf 57731139264549) (lf 6124985642184786214924) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 81000834017453136398098442) (lf 954848892238331932) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 94569476931722) (lf 8412580074508629049372) (lf 94569476931722) (lf 94569476931722)) (node (lf 5167996997) (lf 1026937270387376212) (lf 5167996997) (lf 5167996997)) (node (lf 16040911055) (lf 5903651739295679725588) (lf 16040911055) (lf 16040911055))) (node (node (lf 3556941843) (lf 981883684142137396) (lf 3556941843) (lf 3556941843)) (node (lf 1466419) (lf 8412670155297269645356) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1103473178237517846) (lf 14430150867) (lf 14430150867)) (node (lf 135255903944894) (lf 8191102048734865047574) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 103914386186389) (lf 963875882433953856) (lf 103914386186389) (lf 103914386186389)) (node (lf 1116998273120780468) (lf 9150611980239078457396) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610245066907) (lf 7453151213295266594824) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326251) (lf 7305676353091263610912) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3162479) (lf 114361558171728) (lf 1597587)) (node (lf 15369412773) (lf 1117015862219309152) (lf 15369412773) (lf 15369412773)) (node (lf 15369543813) (lf 9150539929242110165056) (lf 15369543813) (lf 15369543813)) (node (lf 61029942616103) (lf 675616916899020812) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647215) (lf 1116978477548142603) (lf 647215) (lf 647215)) (node (lf 103915728511117) (lf 8412724189696705167388) (lf 103915728511117) (lf 103915728511117)) (node (lf 990904631520952460) (lf 8486511200076538052698) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 7674566191972782178324) (lf 2007219) (lf 2007219))) (node (node (lf 954848892909928580) (lf 100064886734902) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 169328347856916) (lf 1035922479409578028) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832804037) (lf 1103496268653133856) (lf 14832804037) (lf 14832804037)) (node (lf 3326217) (lf 7305766419586253045782) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 1116998268757737483) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244527) (lf 7822338321638029361206) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832738461) (lf 7010456377123196321800) (lf 14832738461) (lf 14832738461)) (node (lf 3391803) (lf 8191246169420499304480) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 936859780147445834) (lf 13221601413)) (node (lf 12282355879) (lf 6641602571436743295004) (lf 12282355879) (lf 12282355879)) (node (lf 14430101703) (lf 9150620994035402981440) (lf 14430101703) (lf 14430101703)) (node (lf 1071983720075411622) (lf 6272640659568023879692) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957261) (lf 963864887586111532) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 819749694074175532) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 1103458883646619656) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 891813891221798932) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214780949) (lf 1035927979182309430) (lf 2214780949) (lf 2214780949)) (node (lf 65424633159703) (lf 98963160514612) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 1103490772168654896) (lf 14430134423) (lf 14430134423)) (node (lf 3277079) (lf 6493974574551758274586) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293661) (lf 981901273039798283) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028272) (lf 8412724203990356328502) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 7305649318299359805448) (lf 15101321423) (lf 15101321423)) (node (lf 3162439) (lf 7010528451209908797478) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187977) (lf 136348502523915) (lf 1187977) (lf 1187977)) (node (lf 101166882275492) (lf 810733701947621404) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979623499) (lf 1008918473831350348) (lf 58829979623499) (lf 58829979623499)) (node (lf 876621) (lf 7305766414088694906892) (lf 876621) (lf 876621))) (node (node (lf 14027202705) (lf 98965106671668) (lf 14027202705) (lf 14027202705)) (node (lf 1369129474381414416) (lf 7896071249239915102252) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101206733) (lf 1103478675124649996) (lf 15101206733) (lf 15101206733)) (node (lf 25233924214) (lf 828750302432985110) (lf 25233924214) (lf 25233924214))) (node (node (lf 119857237680266) (lf 119852807700491) (lf 119857237680266) (lf 119857237680266)) (node (lf 135801968320663) (lf 9150539922645040398388) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843413) (lf 5460866824533992112136) (lf 1843413) (lf 1843413)) (node (lf 3522845) (lf 8781415875692177211418) (lf 3522845) (lf 3522845))) (node (node (lf 2617548835) (lf 1008923970718318603) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1026932871938015290) (lf 4765294659) (lf 4765294659)) (node (lf 15101304993) (lf 891813890416492552) (lf 15101304993) (lf 15101304993)) (node (lf 3490133) (lf 7010555475006696325162) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 7674737344151785357360) (lf 1138821)) (node (lf 55528894275589) (lf 119856096428122) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940561512599404548) (lf 1117018059967332410) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731139018789) (lf 7010429357724455305228) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479093893) (lf 981870489734168604) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 8412634117704157593628) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 8265123247394833252438) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973613744) (lf 6493947549655459119124) (lf 15973613744) (lf 15973613744))) (node (node (lf 3556941829) (lf 1026919677798285323) (lf 3556941829) (lf 3556941829)) (node (lf 3557187603) (lf 8486466138791496826924) (lf 3557187603) (lf 3557187603)) (node (lf 14698602707) (lf 1103496267982045206) (lf 14698602707) (lf 14698602707)) (node (lf 3252619) (lf 7453250300183650320406) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682645) (lf 981890277923356683) (lf 121506840682645) (lf 121506840682645)) (node (lf 1414164371814629402) (lf 864791188308705334) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999920078253801626) (lf 6124994647185017716744) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260721) (lf 882806692772347936) (lf 3260721) (lf 3260721)))) (node (node (node (lf 872488965) (lf 3342703) (lf 7453376422963449479230) (lf 872488965)) (node (lf 125905692565637) (lf 125351439925259) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 8265123235300205346880) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 6272586616372495335436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 819749699241558060) (lf 1433745) (lf 1433745)) (node (lf 846773498580123788) (lf 1026906484061798428) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465223) (lf 9150612001129799385178) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 828752501322055700) (lf 1859795) (lf 1859795))) (node (node (lf 954862087519248516) (lf 918834388870463542) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 103916265447589) (lf 7822239241346715402292) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1103475378200330276) (lf 1761367) (lf 1761367)) (node (lf 3260685) (lf 7674737329858134196246) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 963882479772155980) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148527) (lf 9150503894947532996662) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034767) (lf 828750301493461000) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244351) (lf 828755800930730020) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 8043555121041219354652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 8412670172889455689804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 6494019602851450667020) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604689) (lf 1026915279751708679) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 8412535047308448284716) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 1103473177297993736) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 101165002719252) (lf 16712130791) (lf 16712130791))) (node (node (lf 153933775552532) (lf 100064887128118) (lf 153933775552532) (lf 153933775552532)) (node (lf 11437512780695877238806) (lf 8265006135112823734324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430036119) (lf 134705074077790) (lf 14430036119) (lf 14430036119)) (node (lf 3490073) (lf 7674566195271317061658) (lf 3490073) (lf 3490073))) (node (node (lf 53330676293649) (lf 1026937272333533268) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691421881) (lf 9150611981338590085174) (lf 106115691421881) (lf 106115691421881)) (node (lf 1008928926708973774) (lf 7010510420318724866056) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293511) (lf 101166210678822) (lf 3293511) (lf 3293511)))) (node (node (node (lf 352267) (lf 810733698323546123) (lf 352267) (lf 352267)) (node (lf 101166882259080) (lf 8412535038512355262492) (lf 101166882259080) (lf 101166882259080)) (node (lf 113813212455107) (lf 1035940071595622476) (lf 113813212455107) (lf 113813212455107)) (node (lf 630829) (lf 891789699013197836) (lf 630829) (lf 630829))) (node (node (lf 1812127763) (lf 864790088797028363) (lf 1812127763) (lf 1812127763)) (node (lf 1450159) (lf 864785693569187884) (lf 1450159) (lf 1450159)) (node (lf 14027432081) (lf 1103469879568367636) (lf 14027432081) (lf 14027432081)) (node (lf 2007261) (lf 720658410730946582) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236557) (lf 126452897726522) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076626847213796245654) (lf 9150548929844295155764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354475983060) (lf 6493884492663606050824) (lf 136354475983060) (lf 136354475983060)) (node (lf 3227941) (lf 7305766421785276301338) (lf 3227941) (lf 3227941))) (node (node (lf 3422871587) (lf 1035945571099918422) (lf 3422871587) (lf 3422871587)) (node (lf 5570617411) (lf 1008922871206674490) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 1071957875511640072) (lf 6913040483) (lf 6913040483)) (node (lf 3424599) (lf 891813892698193962) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 7305766430581369323562) (lf 155653)) (node (lf 12013838499) (lf 117657073172566) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 1026938369496236090) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 7674737322161552801800) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 85765799510027) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 981870486714007580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 927853687049044106) (lf 8412697198885266473044) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503516619794991923246) (lf 6124994653782087483412) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403111059) (lf 954862082686615563) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 8412634126500250615852) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 134702523645972) (lf 5839167571) (lf 5839167571)) (node (lf 16577847487) (lf 738672809240461334) (lf 16577847487) (lf 16577847487))) (node (node (lf 1279038238836817932) (lf 136348502523962) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136901614297269) (lf 9150566944242804670516) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224275482) (lf 5903624711100845686792) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 738678306798600224) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3457383) (lf 107764488405060) (lf 1204359)) (node (lf 15369281699) (lf 1026943869671735392) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311491) (lf 8412634137495366893632) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788370084) (lf 8191020978444014092300) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 7527046286980976582794) (lf 1026906486276390940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288703013) (lf 954848890023739420) (lf 3288703013) (lf 3288703013)) (node (lf 112713566560397) (lf 1008923971389489238) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 6125039689778361270292) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 98965107064884) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 8486484153190006341676) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1103475377931894816) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 855785094336987158) (lf 3514795) (lf 3514795))) (node (node (lf 6936696433977169445004) (lf 1026926277217255488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559197) (lf 100062672142390) (lf 12953559197) (lf 12953559197)) (node (lf 14832853197) (lf 7453160220494521352200) (lf 14832853197) (lf 14832853197)) (node (lf 3506485) (lf 1071957877122252832) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3506547) (lf 7674755369545411149892) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 126450951569419) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027664488512300269574) (lf 8486511185782886891584) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 127008828350631) (lf 6051252709085342334988) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695879) (lf 864785695515344940) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 7527082324569524437036) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 6494019607249497178132) (lf 2007269) (lf 2007269))) (node (node (lf 5838725143) (lf 981884783653765174) (lf 5838725143) (lf 5838725143)) (node (lf 9002839869819446395028) (lf 819754095341912116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65427317907479) (lf 134701315325990) (lf 65427317907479) (lf 65427317907479)) (node (lf 3244303) (lf 8191264178321450680342) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 112159515033676) (lf 1318945) (lf 1318945)) (node (lf 106115691372719) (lf 8412679167994082541622) (lf 106115691372719) (lf 106115691372719)) (node (lf 105784551419033653416149022) (lf 8191075019440519381000) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408193) (lf 7453376408669798318116) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122439) (lf 9060171787) (lf 1122439) (lf 1122439)) (node (lf 11879637129) (lf 810733698726395932) (lf 11879637129) (lf 11879637129)) (node (lf 1630345) (lf 963882477557563468) (lf 1630345) (lf 1630345)) (node (lf 7181459531) (lf 765688909446594572) (lf 7181459531) (lf 7181459531))) (node (node (lf 11879456909) (lf 94567328989228) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 981879282807029804) (lf 16040452263) (lf 16040452263)) (node (lf 1513254010252525584) (lf 1103496267042521096) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2023607) (lf 1071938082557460500) (lf 2023607) (lf 2023607))) (node (node (lf 50031738724379) (lf 105562444922938) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 8265060178308352278580) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 1103490773510832196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277083) (lf 7305658335394219212826) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454609) (lf 1117009264881107028) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557171361) (lf 963875879145439290) (lf 106115557171361) (lf 106115557171361)) (node (lf 1585320401457250336) (lf 8781397851398063046664) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342667) (lf 8191246172719034187814) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3162463) (lf 7674737340853250474026) (lf 155659)) (node (lf 15235080355) (lf 1008926169741606923) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 119853881704506) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 5682263784414951669772) (lf 15504007331) (lf 15504007331))) (node (node (lf 80999653353768227677749252) (lf 918820095219302428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 7822284264148849655836) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921925) (lf 8412724220483030745172) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 7305586274501646270484) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 963869285632622644) (lf 14161240211) (lf 14161240211)) (node (lf 1581233) (lf 7896161321232462676012) (lf 1581233) (lf 1581233)) (node (lf 5839151171) (lf 1103466581167652886) (lf 5839151171) (lf 5839151171)) (node (lf 16510730430) (lf 7231871356900223533078) (lf 16510730430) (lf 16510730430))) (node (node (lf 103914654638235) (lf 954868683179196480) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 9150593965840568942644) (lf 12953526453) (lf 12953526453)) (node (lf 122610379350219) (lf 7010429355525432049672) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195179) (lf 7674593220167616217120) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3391851) (lf 1071965575314260038) (lf 1335435)) (node (lf 12148121765) (lf 123154631311456) (lf 12148121765) (lf 12148121765)) (node (lf 13758931077) (lf 8265096213702441074752) (lf 13758931077) (lf 13758931077)) (node (lf 57731273482311) (lf 6272568601973985820684) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 647185) (lf 85769020735499) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 8265123215508996046876) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769924) (lf 1035945569153761366) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023669) (lf 7010483405318030360596) (lf 2023669) (lf 2023669))) (node (node (lf 117110136348821) (lf 1116991672963498036) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 8486529189186280128556) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 1103489671583268896) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 999900282413105174) (lf 3227913) (lf 3227913))) (node (node (lf 8117414155484147122316) (lf 105562176831552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864795044384964764) (lf 8412580088802280210486) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101304989) (lf 8781325793804024987656) (lf 15101304989) (lf 15101304989)) (node (lf 3424567) (lf 8191237162221244547104) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 8781587036667273412678) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1117019160754192486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 1026926275271098432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 7305631306099873546252) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140957193) (lf 918828887084204043) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 8412526040109193527340) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 9150621013826612281444) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 828759098391920660) (lf 8121147495) (lf 8121147495))) (node (node (lf 117657878806662) (lf 1026920777309929483) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638307680295) (lf 981883680853540916) (lf 34638307680295) (lf 34638307680295)) (node (lf 12618104419007622332438) (lf 134702523875376) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162391) (lf 1071939182069088278) (lf 3162391) (lf 3162391))) (node (node (lf 4362346525) (lf 963886877550231636) (lf 4362346525) (lf 4362346525)) (node (lf 105565935550638) (lf 8265123229802647207990) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025195727) (lf 6272631650169745866760) (lf 123710025195727) (lf 123710025195727)) (node (lf 3547567) (lf 936838889426518052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 123154362793995) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 8264952078723155656732) (lf 12416491657) (lf 12416491657)) (node (lf 1712265) (lf 981896876067078220) (lf 1712265) (lf 1712265)) (node (lf 58830516477995) (lf 891813890684928012) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14026940553) (lf 819754097288069172) (lf 14026940553) (lf 14026940553)) (node (lf 1369121227842879504) (lf 1116987273641410604) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085573325) (lf 1103469879031496716) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 6125039690877872898070) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 116553870163979) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802102669463) (lf 8412670159695316156468) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843415) (lf 1103496271203270726) (lf 1843415) (lf 1843415)) (node (lf 3391773) (lf 7010528444612839030810) (lf 3391773) (lf 3391773))) (node (node (lf 1008911880453062800) (lf 981902372551442443) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 869299194305052832) (lf 954875276826345530) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101321377) (lf 7305676339897124077576) (lf 15101321377) (lf 15101321377)) (node (lf 3375445) (lf 8191291208715307974694) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 101166881767472) (lf 548899)) (node (lf 1351717) (lf 1035947770123173978) (lf 1351717) (lf 1351717)) (node (lf 46734412128323) (lf 123152416636986) (lf 46734412128323) (lf 46734412128323)) (node (lf 6778806309) (lf 6272559594774731063308) (lf 6778806309) (lf 6778806309))) (node (node (lf 95118293082253) (lf 963856091224653852) (lf 95118293082253) (lf 95118293082253)) (node (lf 95668988559498) (lf 864776897476165660) (lf 95668988559498) (lf 95668988559498)) (node (lf 42336231399437) (lf 9150611997831264501844) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040730801) (lf 6051225691885624573972) (lf 16040730801) (lf 16040730801))) (node (node (lf 5704425491) (lf 1008905281637974068) (lf 5704425491) (lf 5704425491)) (node (lf 3691421747) (lf 954857686116761644) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 1103475377260806166) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 747680008495218710) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 963875879145439243) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576115739) (lf 1035926877456089140) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245001371) (lf 8191020976244990836744) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178801) (lf 7305703374689027883040) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3244399) (lf 1071971072872398928) (lf 1597603)) (node (lf 15369281669) (lf 1035953265466703883) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 8043744292016778559552) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427989127239) (lf 5903651734897633214476) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 81605370723245044590002182) (lf 1116978478823964700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 1008892085552283676) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989720716) (lf 1008926170412744794) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023651) (lf 8191075026037589147668) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519248530) (lf 864791193073483830) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1387137825643986964) (lf 9150620983040286703660) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832803989) (lf 1103503965234642976) (lf 14832803989) (lf 14832803989)) (node (lf 3178765) (lf 855766399552307222) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 1116998270033264704) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244511) (lf 7896125297933001785398) (lf 35738356244511) (lf 35738356244511)) (node (lf 8265136760400524181660) (lf 7305604282303086018568) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3440955) (lf 8781541979780278698016) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 8781587038866296668234) (lf 11074183301)) (node (lf 15503581351) (lf 7084324429206577840156) (lf 15503581351) (lf 15503581351)) (node (lf 15503843527) (lf 1116998268758081600) (lf 15503843527) (lf 15503843527)) (node (lf 1108012517094375590) (lf 7010510422517748121612) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 2214731785) (lf 981879286095626284) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 7084369473998944649260) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 1103463281693196296) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 909828289731313684) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675913) (lf 100062672109575) (lf 1543675913) (lf 1543675913)) (node (lf 11437260579116744491030) (lf 1116991671687921716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967038151) (lf 1103503966308384816) (lf 14967038151) (lf 14967038151)) (node (lf 3293463) (lf 828750302701420570) (lf 3293463) (lf 3293463))) (node (node (lf 4362346513) (lf 1008922873824018516) (lf 4362346513) (lf 4362346513)) (node (lf 175926223028256) (lf 1008906379203444790) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967070935) (lf 6272640657369000624136) (lf 14967070935) (lf 14967070935)) (node (lf 3211591) (lf 7305676356389798494246) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 774704900767711243) (lf 1138699) (lf 1138699)) (node (lf 96768164659336) (lf 9150395794262824747036) (lf 96768164659336) (lf 96768164659336)) (node (lf 99739700883462732043010058) (lf 9150593979034708475980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 876589) (lf 7305793435686459179020) (lf 876589) (lf 876589))) (node (node (lf 7674638256168252833928) (lf 98959939239947) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 8043645201829859950636) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712333) (lf 1103490769752735756) (lf 1712333) (lf 1712333)) (node (lf 25233924200) (lf 7010483406417541988374) (lf 25233924200) (lf 25233924200))) (node (node (lf 119857170497674) (lf 123154362794042) (lf 119857170497674) (lf 119857170497674)) (node (lf 7010591510958326464662) (lf 8265105214304626065460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950549) (lf 6051162634893771505672) (lf 16711950549) (lf 16711950549)) (node (lf 3277089) (lf 7305703371390492999706) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 1008923973604081750) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 112157300195386) (lf 5033730115) (lf 5033730115)) (node (lf 15101206689) (lf 909828288926007304) (lf 15101206689) (lf 15101206689)) (node (lf 3539285) (lf 7305703380186586021930) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 8781541988576371720240) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1117012563415990362) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758931139) (lf 1117019159478976570) (lf 13758931139) (lf 13758931139)) (node (lf 6778560549) (lf 7231790286609372577804) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 981870486713761803) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 918820093004709916) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 8412697199984778100822) (lf 5436448781) (lf 5436448781)) (node (lf 15973613744) (lf 7010456383720266088468) (lf 15973613744) (lf 15973613744))) (node (node (lf 5704425477) (lf 1026919680415924276) (lf 5704425477) (lf 5704425477)) (node (lf 3959873587) (lf 963864885371519020) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 134700241584150) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 7674611229068567592982) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638221) (lf 1008911876090232839) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414164371814563866) (lf 963870381587251254) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 990912328639266970) (lf 6272568599774962565128) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309873) (lf 891813892027105312) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 7674737351848366751806) (lf 1409359877)) (node (lf 125906229436549) (lf 125353654567012) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 8412697187890150195264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798918) (lf 6493947545257412608012) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695889) (lf 819749693805658123) (lf 1695889) (lf 1695889)) (node (lf 846771849111306380) (lf 9150611967044938924060) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376005711) (lf 1035947768177016922) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 738671709728833556) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 954863185621057590) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 7896026217641687826484) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470535) (lf 1103478676735262756) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293453) (lf 8191246163922941165590) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 981896874993221643) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 7896161326730020814902) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034719) (lf 7010483398720960593928) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277119) (lf 7305676355290286866468) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 8412490002516081475612) (lf 11879637157) (lf 11879637157)) (node (lf 14027382981) (lf 954875278302806092) (lf 14027382981) (lf 14027382981)) (node (lf 197919140266084) (lf 828755799320117260) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 5436088337) (lf 1026915279751708683) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 8486322023603420708908) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 134702523547656) (lf 16040714439) (lf 16040714439)) (node (lf 16712130775) (lf 891794097059708948) (lf 16712130775) (lf 16712130775))) (node (node (lf 153933775552520) (lf 1116992772206690358) (lf 153933775552520) (lf 153933775552520)) (node (lf 11437512784544503480342) (lf 8412580087702768582708) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577650839) (lf 16443179112) (lf 16577650839) (lf 16577650839)) (node (lf 3522841) (lf 6272631660065350516762) (lf 3522841) (lf 3522841))) (node (node (lf 87046201075363972919820304) (lf 1026937269984591883) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421857) (lf 1035927976967716918) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843297) (lf 7305658325498614562824) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 7305766428382346068006) (lf 3342663) (lf 3342663)))) (node (node (node (lf 614411) (lf 810733704162213916) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 819740901202378780) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 9150621000632472748108) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639368545190641708) (lf 909804097522712588) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 10134659219) (lf 864790093830291508) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 7822338316140471222316) (lf 12953460911) (lf 12953460911)) (node (lf 1843409) (lf 1103472078591655956) (lf 1843409) (lf 1843409)) (node (lf 2007229) (lf 8781370837496880168982) (lf 2007229) (lf 2007229))) (node (node (lf 15944730714125) (lf 126450682773515) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651826838) (lf 8265123228703135580212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 7010393326728413020168) (lf 1794139) (lf 1794139)) (node (lf 3309861) (lf 7453376403172240179226) (lf 3309861) (lf 3309861))) (node (node (lf 6644097059) (lf 1035945568885194763) (lf 6644097059) (lf 6644097059)) (node (lf 6644359235) (lf 1026937269984591930) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 7305766411889671651336) (lf 7181492323) (lf 7181492323)) (node (lf 3490135) (lf 909828291207708714) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 7453340383171314171946) (lf 286725)) (node (lf 15235063971) (lf 1117010364392734806) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 117654858416186) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 8191246156226359771144) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 85771235573788) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1008892084880883740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982156300426) (lf 8486484175180238897236) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1648378493358686254) (lf 6272568606372032331796) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12013723795) (lf 954862086377865268) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 8486421102795223040044) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 1103486372243030036) (lf 6107603027) (lf 6107603027)) (node (lf 16577716415) (lf 6494001593950499291158) (lf 16577716415) (lf 16577716415))) (node (node (lf 1279039888305586188) (lf 136347495383051) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953526455) (lf 8412724202890844700724) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224209946) (lf 6124985639985762959368) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 828753601639006240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3228009) (lf 909835988728627270) (lf 1335431)) (node (lf 99517413499043) (lf 1035951068658057312) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 918839884214009920) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 666609717644263436) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 139275) (lf 1035913685262712860) (lf 139275) (lf 139275)) (node (lf 3288702989) (lf 9150539909450900865052) (lf 3288702989) (lf 3288702989)) (node (lf 121510062301381) (lf 8486529212276024311894) (lf 121510062301381) (lf 121510062301381)) (node (lf 811059) (lf 6272613642368306118676) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 98965375500340) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388643) (lf 981879283881033772) (lf 12282388643) (lf 12282388643)) (node (lf 186922681647172) (lf 1103478676466827296) (lf 186922681647172) (lf 186922681647172)) (node (lf 3547567) (lf 882806692101259286) (lf 3547567) (lf 3547567))) (node (node (lf 8117288054694580748428) (lf 1035933476472012864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685058221) (lf 7822284278442500816950) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 7674521149379438624776) (lf 14832853149) (lf 14832853149)) (node (lf 3522869) (lf 7305766425083811184672) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 7674755370644922777670) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 126453166194790) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736546106338197510) (lf 1008911876761583680) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941383) (lf 6125039685380314759180) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695919) (lf 864785695783780396) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 7822230229749414133804) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 9150621011627589025888) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 7010528441314304147476) (lf 2007253) (lf 2007253))) (node (node (lf 5838921751) (lf 1008906381149601846) (lf 5838921751) (lf 5838921751)) (node (lf 9002857884217955877012) (lf 9150404814656219037748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 1103478677137915946) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260687) (lf 936831192845123606) (lf 3260687) (lf 3260687))) (node (node (lf 4362346527) (lf 1117004866834595916) (lf 4362346527) (lf 4362346527)) (node (lf 12953575607) (lf 8486466144289054965814) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393756454942) (lf 720650714149552136) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440961) (lf 7674737337554715590692) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 105562176487435) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 7084360458003596869660) (lf 12416508041) (lf 12416508041)) (node (lf 1712325) (lf 9150548943038434689100) (lf 1712325) (lf 1712325)) (node (lf 7181459499) (lf 8781415867995595816972) (lf 7181459499) (lf 7181459499))) (node (node (lf 14026940557) (lf 1116987274648551468) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 1008900880973905964) (lf 16040583343) (lf 16040583343)) (node (lf 1513262256791076880) (lf 134699302060040) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577781975) (lf 6272586621870053474326) (lf 16577781975) (lf 16577781975))) (node (node (lf 85231410240267290920763402) (lf 112155286781959) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091735) (lf 8412634130898297126964) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101255893) (lf 1103496271069052996) (lf 15101255893) (lf 15101255893)) (node (lf 3293467) (lf 8191102050933888303130) (lf 3293467) (lf 3293467))) (node (node (lf 105563922071696) (lf 1117009263874179083) (lf 105563922071696) (lf 105563922071696)) (node (lf 106115288670369) (lf 981890277923356730) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 6494019600652427411464) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178833) (lf 8781541983078813581350) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3244383) (lf 891806191687614506) (lf 286731)) (node (lf 12013887651) (lf 1008926172627337306) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 1117012562409111610) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 5903624713299868942348) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 81000833945388945089052676) (lf 954848891969896476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 8043645193033766928412) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448843) (lf 1008922871877861460) (lf 5436448843) (lf 5436448843)) (node (lf 1958095) (lf 8191029990041315360788) (lf 1958095) (lf 1958095))) (node (node (lf 7748434236364146507923) (lf 981883683873701940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450129) (lf 8043735273822407524396) (lf 1450129) (lf 1450129)) (node (lf 5839151123) (lf 1103469879702585366) (lf 5839151123) (lf 5839151123)) (node (lf 16510599358) (lf 7305658333195195957270) (lf 16510599358) (lf 16510599358))) (node (node (lf 121506840682651) (lf 954868679756480523) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622837) (lf 8486529193584326639668) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350171) (lf 7231790284410349322248) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260715) (lf 8191102054232423186464) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3457387) (lf 936859785516154954) (lf 1597579)) (node (lf 15369347237) (lf 1117015861950873696) (lf 15369347237) (lf 15369347237)) (node (lf 15369674949) (lf 8412670166292385923136) (lf 15369674949) (lf 15369674949)) (node (lf 57731273482279) (lf 7305586270103599759372) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 385035) (lf 85771235967004) (lf 385035) (lf 385035)) (node (lf 103915460059301) (lf 8412697168098940895260) (lf 103915460059301) (lf 103915460059301)) (node (lf 936861435992506508) (lf 1117010363385987158) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007267) (lf 7305631310497920057364) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283269) (lf 100064618299446) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140480991253) (lf 1026915280154820652) (lf 29140480991253) (lf 29140480991253)) (node (lf 186922681532436) (lf 1103490771094913056) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260681) (lf 101165136936982) (lf 3260681) (lf 3260681))) (node (node (lf 8117414157133615890572) (lf 105562445267008) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564735) (lf 8486367065097252634678) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 6125012661583527231496) (lf 14832804045) (lf 14832804045)) (node (lf 3522871) (lf 7453376406470775062560) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 8781650087062056714310) (lf 10000375941)) (node (lf 12282290339) (lf 136347495776267) (lf 12282290339) (lf 12282290339)) (node (lf 14430036163) (lf 9150611986836148224064) (lf 14430036163) (lf 14430036163)) (node (lf 1108016365720846534) (lf 7453205258689818394636) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 2214731789) (lf 918828891312324652) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 810742498040643628) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 1117018059967381604) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 7010555462912068419604) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870385950048390) (lf 1035927978913873974) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 30239992635415) (lf 1008905279020417076) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248573974) (lf 1103486374122078256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211543) (lf 6051252716781923729434) (lf 3211543) (lf 3211543))) (node (node (lf 6509830173) (lf 963886874261880843) (lf 6509830173) (lf 6509830173)) (node (lf 1581121) (lf 8486484158687564480566) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 6493992579054663139336) (lf 15101321435) (lf 15101321435)) (node (lf 3178821) (lf 6494019617145101828134) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188959098322862084) (lf 126452897726475) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589961) (lf 8412526031313100505116) (lf 12416589961) (lf 12416589961)) (node (lf 114362498449544) (lf 8412724216084984234060) (lf 114362498449544) (lf 114362498449544)) (node (lf 13355938164155175485482) (lf 101164465848332) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 11879587985) (lf 819754091852234763) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 7527136367765052981292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448525) (lf 1103472078054785036) (lf 14027448525) (lf 14027448525)) (node (lf 206716307161192) (lf 6272613643467817746454) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85772310036618) (lf 116557561364538) (lf 85772310036618) (lf 85772310036618)) (node (lf 100617327796375) (lf 8486457135990288580660) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950551) (lf 1103496271471706186) (lf 16711950551) (lf 16711950551)) (node (lf 3440925) (lf 7305676349792728727578) (lf 3440925) (lf 3440925))) (node (node (lf 123158188531856) (lf 981902375839809622) (lf 123158188531856) (lf 123158188531856)) (node (lf 869299194036617376) (lf 981896874993221690) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025113761) (lf 7010555456314998652936) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391829) (lf 936839988938145830) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 1071957878195994672) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 1035947767908483083) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021443) (lf 1117015860944044090) (lf 55531042021443) (lf 55531042021443)) (node (lf 7047258181) (lf 6493920523659648335884) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479126669) (lf 963856087935844363) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 9150621005030519259220) (lf 5167996941) (lf 5167996941)) (node (lf 1949904) (lf 6125012668180596998164) (lf 1949904) (lf 1949904))) (node (node (lf 3557007381) (lf 1008905281906409524) (lf 3557007381) (lf 3557007381)) (node (lf 3959857203) (lf 9150539918246993887276) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 134702523662358) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 6494019608349008805910) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230797) (lf 963875882702389312) (lf 121506572230797) (lf 121506572230797)) (node (lf 34638576050203) (lf 9150620987438333214772) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867210) (lf 666607518621007880) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211569) (lf 792721502327144480) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 122058139566174) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 1035953267949748324) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 8412679173491640680512) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 6051225687487578062860) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187979) (lf 810742494416699403) (lf 1187979) (lf 1187979)) (node (lf 846773498580123812) (lf 9150593952646429409308) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 720657311219318804) (lf 2023635) (lf 2023635))) (node (node (lf 954862087049461892) (lf 864791193341919286) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 169328347742228) (lf 1116987273641803820) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295802005) (lf 134700912672800) (lf 14295802005) (lf 14295802005)) (node (lf 3195149) (lf 7674728322658879438870) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 954875276826345483) (lf 6375612447) (lf 6375612447)) (node (lf 35738356211759) (lf 8412634131997808754742) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 6125039683181291503624) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 7674755349754201849888) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 7527046286976412385308) (lf 15503646887) (lf 15503646887)) (node (lf 15503909063) (lf 8043735291414593568844) (lf 15503909063) (lf 15503909063)) (node (lf 1108016365720617126) (lf 7305658327697637818380) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288473609) (lf 1008900883591462956) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 7527091331768779194412) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 1103464381204840456) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 936849887495585812) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214780937) (lf 100064618692662) (lf 2214780937) (lf 2214780937)) (node (lf 11437512784544503578662) (lf 7822284277342989189172) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967038103) (lf 134702926594110) (lf 14967038103) (lf 14967038103)) (node (lf 3408153) (lf 7305631313796454940698) (lf 3408153) (lf 3408153))) (node (node (lf 6509830161) (lf 1008922874092453972) (lf 6509830161) (lf 6509830161)) (node (lf 1441187619047604256) (lf 8486529194683838267446) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070927) (lf 6494001586253917896712) (lf 14967070927) (lf 14967070927)) (node (lf 3227975) (lf 7305703377987562766374) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106507) (lf 774704907143184412) (lf 106507) (lf 106507)) (node (lf 101166211170440) (lf 7084369465202851627036) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291179273090748661770) (lf 1026932872340865100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 827469) (lf 7453376395475658784780) (lf 827469) (lf 827469))) (node (node (lf 1204243) (lf 98965375107124) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 8265006130714777223212) (lf 11879702701) (lf 11879702701)) (node (lf 15101206733) (lf 134699570495500) (lf 15101206733) (lf 15101206733)) (node (lf 16712130745) (lf 7305631311597431685142) (lf 16712130745) (lf 16712130745))) (node (node (lf 1286173) (lf 123154631229498) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925158) (lf 8412679166894570913844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040021) (lf 6124949611188743929864) (lf 2040021) (lf 2040021)) (node (lf 3178789) (lf 909828290133966874) (lf 3178789) (lf 3178789))) (node (node (lf 3422855203) (lf 1026938369496236039) (lf 3422855203) (lf 3422855203)) (node (lf 6644342851) (lf 1117004865827602490) (lf 6644342851) (lf 6644342851)) (node (lf 1013431976714698912) (lf 936849886690279432) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359063) (lf 7453277332776530870314) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 891817192172601406) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1117012562409111563) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295802051) (lf 136347495776314) (lf 14295802051) (lf 14295802051)) (node (lf 13134550210374361710628) (lf 7305577262904345001996) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 6346382602072256233604) (lf 981870490002604060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3020251173) (lf 8043735265026314502172) (lf 3020251173) (lf 3020251173)) (node (lf 114912724082885) (lf 8486484176279750525014) (lf 114912724082885) (lf 114912724082885)) (node (lf 1704112) (lf 7305604288900155785236) (lf 1704112) (lf 1704112))) (node (node (lf 5704687637) (lf 1035926879402246196) (lf 5704687637) (lf 5704687637)) (node (lf 3691405347) (lf 9150548925446248644652) (lf 3691405347) (lf 3691405347)) (node (lf 14430134419) (lf 1103478676064174106) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 8191120063133374562326) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 1008911878707740736) (lf 121506840682637) (lf 121506840682637)) (node (lf 1414162721943142426) (lf 981884780365168694) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999919527894007962) (lf 828744803935240200) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375413) (lf 909828290536620064) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3359091) (lf 8781541996272953114686) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1117018060974129252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8486484164185122619456) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 7010456379322219577356) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433739) (lf 819749699509993516) (lf 1433739) (lf 1433739)) (node (lf 846773498580074636) (lf 1116978477548781596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 9150621008329054142554) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 6272640663966070390804) (lf 1728691) (lf 1728691))) (node (node (lf 3691175955) (lf 954863182198259723) (lf 3691175955) (lf 3691175955)) (node (lf 101716973625493) (lf 8043600170231632674868) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 1103490771363348516) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326221) (lf 891795196571336726) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 981896878281670732) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893935505438) (lf 8412670160794827784246) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690001999) (lf 7305631303900850290696) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309887) (lf 891813892295540772) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 85770966892555) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 774704904928591900) (lf 12416508069) (lf 12416508069)) (node (lf 1630405) (lf 9150539935839179931724) (lf 1630405) (lf 1630405)) (node (lf 197920146923622) (lf 7010528436916257636364) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 5436219409) (lf 1026915282369413164) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 819749697295401004) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 1103489669972656136) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 8781541973183208931348) (lf 16712130743) (lf 16712130743))) (node (node (lf 153933775536136) (lf 1116992772475125814) (lf 153933775536136) (lf 153933775536136)) (node (lf 105015777091763) (lf 864790091615698996) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976631495) (lf 1103489673596534846) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162395) (lf 6493992588950267789338) (lf 3162395) (lf 3162395))) (node (node (lf 106113677893777) (lf 1035944471588290644) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691389105) (lf 9150620988537844842550) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 7453232278088559411208) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 7453340380972290916390) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155211) (lf 819740903148535836) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 864776894657544220) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410282221763) (lf 1117004865827848268) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 5682272796012252938260) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 918833285130780683) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 7896125292435443646508) (lf 12953460909) (lf 12953460909)) (node (lf 1712273) (lf 1103473178103300116) (lf 1712273) (lf 1712273)) (node (lf 1810621) (lf 6125057705276382412822) (lf 1810621) (lf 1810621))) (node (node (lf 18143888187405) (lf 126453166161978) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653868811560468630) (lf 8412697181293080428596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 7305541231908302716936) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 6125057710773940551712) (lf 3162407) (lf 3162407))) (node (node (lf 6644129827) (lf 1035945571368353878) (lf 6644129827) (lf 6644129827)) (node (lf 13356277955) (lf 116555346772026) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 7453340364479616499720) (lf 6913024067) (lf 6913024067)) (node (lf 3539287) (lf 936849888971980842) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 7305793452179133595690) (lf 548869)) (node (lf 11476983971) (lf 1117010364661170262) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1026940568519524410) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 8781650052977196253192) (lf 15369789603) (lf 15369789603))) (node (node (lf 42333143932933) (lf 864776899422322716) (lf 42333143932933) (lf 42333143932933)) (node (lf 90068884532267569981440010) (lf 85769020981276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982089117834) (lf 981901274113589332) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958119) (lf 828744804740546580) (lf 1958119) (lf 1958119))) (node (node (lf 14161207443) (lf 963869285364187188) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 918828889097732140) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 1103490770289606676) (lf 5704933443) (lf 5704933443)) (node (lf 16040845503) (lf 828753600967917590) (lf 16040845503) (lf 16040845503))) (node (node (lf 88521223397525) (lf 136348770959418) (lf 88521223397525) (lf 88521223397525)) (node (lf 136902151184567) (lf 8486511179185817124916) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558295504352788506) (lf 6272559592575707807752) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326247) (lf 7231871362397781671968) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3309929) (lf 936857586492899398) (lf 1597575)) (node (lf 125905692565667) (lf 1035951066443415563) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295867589) (lf 9150503900445091135552) (lf 14295867589) (lf 14295867589)) (node (lf 134155788124324) (lf 8781316788803793485836) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 253969) (lf 1035913683047514123) (lf 253969) (lf 253969)) (node (lf 3020201997) (lf 8412679153700431380508) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 1026938369899003990) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 6493974571253223391252) (lf 679987) (lf 679987))) (node (node (lf 99516339626117) (lf 1116991672695062580) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 9150566939844758159404) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647124) (lf 134702523744288) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178761) (lf 891813891356016662) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939732) (lf 1035933474257109003) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058205) (lf 7896071254737473241142) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 8191029983444245594120) (lf 15101305045) (lf 15101305045)) (node (lf 3359031) (lf 7305793446681575456800) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 8191264204709729747014) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 1117019160485757030) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736550504384708614) (lf 9150593972437638709312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941351) (lf 6272613637970259607564) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 927837190414745734) (lf 918828887084204039) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 7449485359) (lf 7896017206044386557996) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 1117015860944126048) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 7305676346494193844244) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546408279781031942) (lf 1026920777309929479) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 864790088797077556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672326) (lf 1103490771766001706) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293455) (lf 8781587010278994346006) (lf 3293455) (lf 3293455))) (node (node (lf 6509830175) (lf 1117004865827602443) (lf 6509830175) (lf 6509830175)) (node (lf 12953575599) (lf 963870382929657910) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393488019486) (lf 8781370829800298774536) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3506497) (lf 891802893152731172) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1368199) (lf 116557292929035) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 7822230220953321111580) (lf 12416589989) (lf 12416589989)) (node (lf 14027366537) (lf 8265123241897275113548) (lf 14027366537) (lf 14027366537)) (node (lf 7181262891) (lf 7010555458514021908492) (lf 7181262891) (lf 7181262891))) (node (node (lf 10805715081) (lf 1116987273641295883) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 1026915279751823404) (lf 1450033) (lf 1450033)) (node (lf 1513262256791060496) (lf 1103463281961631756) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16577781943) (lf 828747003898052630) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590831888008332066826) (lf 112155286781963) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107859607) (lf 918833287144243252) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761493) (lf 1103503967650562116) (lf 1761493) (lf 1761493)) (node (lf 3326235) (lf 6494019610548032061466) (lf 3326235) (lf 3326235))) (node (node (lf 123156108116112) (lf 1117009265149542484) (lf 123156108116112) (lf 123156108116112)) (node (lf 869299194305118384) (lf 1008911876090232890) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 193520556703776) (lf 828755799051681800) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244369) (lf 7674755353052736733222) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3277151) (lf 909820590197129258) (lf 548875)) (node (lf 15235113123) (lf 1026940570868416602) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 1026943867054456890) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 954848888546885643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95669055742090) (lf 8265006121918684200988) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535388921869) (lf 8486529211176512684116) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958063) (lf 675621314945531924) (lf 1958063) (lf 1958063))) (node (node (lf 1220629) (lf 981883680853491723) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 8265096202707324796972) (lf 12953460881) (lf 12953460881)) (node (lf 6107586579) (lf 1103472078725873686) (lf 6107586579) (lf 6107586579)) (node (lf 15973728446) (lf 7674593214670058078230) (lf 15973728446) (lf 15973728446))) (node (node (lf 86322065875085) (lf 954868683447631936) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 1026919678201331764) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 7305577260705321746440) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309867) (lf 747685506053357600) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3342701) (lf 111063023288394) (lf 1335443)) (node (lf 12148056197) (lf 1117015860944044043) (lf 12148056197) (lf 12148056197)) (node (lf 14295801989) (lf 954868681233039424) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616135) (lf 7674521151578461880332) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647199) (lf 1116978478555529244) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 8486484144393913319452) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 8412724223781565628506) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007251) (lf 7453205263087864905748) (lf 2007251) (lf 2007251))) (node (node (lf 810733704834072708) (lf 100059450884107) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 169328347856932) (lf 9150611975841031946284) (lf 169328347856932) (lf 169328347856932)) (node (lf 117112149942421) (lf 1103492970118201376) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 1071957876451164182) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 1116998269764829248) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244535) (lf 864791191127326774) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832803997) (lf 6272586614173472079880) (lf 14832803997) (lf 14832803997)) (node (lf 3359035) (lf 7674737335355692335136) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 8191291228506517274698) (lf 11074117765)) (node (lf 15503515811) (lf 136348770959466) (lf 15503515811) (lf 15503515811)) (node (lf 15503777987) (lf 1035933474525855808) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846502) (lf 7674566187574735667212) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473613) (lf 954857688331354156) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 9150395803058917769260) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 1117019159479009382) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 7305703368091958116372) (lf 8121147447) (lf 8121147447))) (node (node (lf 117659959222406) (lf 1035927976698888203) (lf 117659959222406) (lf 117659959222406)) (node (lf 34638307581975) (lf 1026919677798334516) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134471) (lf 1103489672657010736) (lf 14430134471) (lf 14430134471)) (node (lf 3227927) (lf 6272613645666841002010) (lf 3227927) (lf 3227927))) (node (node (lf 53328528777233) (lf 981901276059746388) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356162593) (lf 981884781439172662) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321431) (lf 7010501413119470108680) (lf 15101321431) (lf 15101321431)) (node (lf 3195205) (lf 828755801064947750) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122437) (lf 136348770959367) (lf 1122437) (lf 1122437)) (node (lf 828759099600830600) (lf 8486313007608072929308) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 8486511192379956658252) (lf 1663051) (lf 1663051)) (node (lf 876645) (lf 1071957875780075532) (lf 876645) (lf 876645))) (node (node (lf 14027071633) (lf 819754097556504628) (lf 14027071633) (lf 14027071633)) (node (lf 1369129474381430800) (lf 7822284272944942678060) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1712335) (lf 1103475376589717516) (lf 1712335) (lf 1712335)) (node (lf 206716307161192) (lf 6493974572352735019030) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 981870491076804746) (lf 117656804573242) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015642742935) (lf 954862084163272756) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040023) (lf 134704133898320) (lf 2040023) (lf 2040023)) (node (lf 3490077) (lf 7453250302382673575962) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 1008923973335646294) (lf 1335331) (lf 1335331)) (node (lf 869298094524989600) (lf 1008918473160097850) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15101305041) (lf 855785093397463048) (lf 15101305041) (lf 15101305041)) (node (lf 3424597) (lf 828759099868315690) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 7453376415266868084784) (lf 1106053)) (node (lf 55528894341157) (lf 1035947770391609434) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 125351439925306) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 828743704692031500) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552868493) (lf 963856091493089308) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 7822338307344378200092) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448837) (lf 1117009263874359380) (lf 5436448837) (lf 5436448837)) (node (lf 1949872) (lf 6272586620770541846548) (lf 1949872) (lf 1949872))) (node (node (lf 5704491029) (lf 1026919680147488820) (lf 5704491029) (lf 5704491029)) (node (lf 3557187619) (lf 8412679162496524402732) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 1103490770423824406) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 7305676347593705472022) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 981890280943468608) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629418) (lf 1116991671688314932) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999920078253867162) (lf 5903633718300100444168) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244337) (lf 855785095008075808) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3309935) (lf 1071978769453793374) (lf 1089541)) (node (lf 125906229502117) (lf 125351439925255) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 963875880487796800) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 6125012663782550487052) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187975) (lf 810742500255236140) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 8486529180390187106332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 1026940568922259546) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 6272631656766815633428) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 918834388602028086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 7084369478396991160372) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 1103473179177041956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 7453376400973216923670) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 963882479503720524) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211743) (lf 918834386655871030) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034775) (lf 6272613635771236352008) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522875) (lf 7010510435711887654948) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 7822194192156302082076) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 8265096220299510841420) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 8191102043237306908684) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957257) (lf 1008900883859898412) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 7822239236948668891180) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 1103469878763061256) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 999900282278887444) (lf 2040055) (lf 2040055))) (node (node (lf 2214764553) (lf 100062672109579) (lf 2214764553) (lf 2214764553)) (node (lf 11437512784544503578646) (lf 8043645206227906461748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577650887) (lf 134703463465030) (lf 16577650887) (lf 16577650887)) (node (lf 3424537) (lf 7453205266386399789082) (lf 3424537) (lf 3424537))) (node (node (lf 6510092321) (lf 1026937269984591879) (lf 6510092321) (lf 6510092321)) (node (lf 175926222913568) (lf 1026920777712959542) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967038159) (lf 828753600028393480) (lf 14967038159) (lf 14967038159)) (node (lf 3260743) (lf 855785095410728998) (lf 3260743) (lf 3260743)))) (node (node (node (lf 221195) (lf 810733703893778460) (lf 221195) (lf 221195)) (node (lf 101166882275464) (lf 8264961085922410414108) (lf 101166882275464) (lf 101166882275464)) (node (lf 99740291233317385788735498) (lf 9150611993433217990732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 827437) (lf 7674737324360576057356) (lf 827437) (lf 827437))) (node (node (lf 1812111379) (lf 864790093561856052) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 8412580083304722071596) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556881) (lf 1103464382010146836) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905708437688) (lf 8191075027137100775446) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888236565) (lf 125351036928011) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651925142) (lf 963869283418030132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040033) (lf 6272523563778688778248) (lf 2040033) (lf 2040033)) (node (lf 3195173) (lf 101165405372442) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 1026938371845161046) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 963886874261880890) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 999900281473581064) (lf 1859683) (lf 1859683)) (node (lf 3408215) (lf 8781442906086034505770) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 104465953521726) (lf 1597573)) (node (lf 10773348927598900822020) (lf 1117012563684425818) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369543875) (lf 7896125303430559924288) (lf 15369543875) (lf 15369543875)) (node (lf 125909316706469) (lf 7453151215494289850380) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7526974222789667537028) (lf 1008892087498440732) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3020251149) (lf 8265096193911231774748) (lf 3020251149) (lf 3020251149)) (node (lf 121510062301387) (lf 9150566962934502342742) (lf 121510062301387) (lf 121510062301387)) (node (lf 974931) (lf 7453178241490100633620) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 1035926877187244043) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 8265123224305089069100) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 1103472079396962336) (lf 14698569923) (lf 14698569923)) (node (lf 3326211) (lf 7305703369191469744150) (lf 3326211) (lf 3326211))) (node (node (lf 103914386137229) (lf 1008911876090232843) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 1008906378532044854) (lf 12953559221) (lf 12953559221)) (node (lf 15101305051) (lf 7010438362724686807048) (lf 15101305051) (lf 15101305051)) (node (lf 3391797) (lf 999900283084193824) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3391859) (lf 7453376426261984362564) (lf 4630585349)) (node (lf 56628540137507) (lf 1117018059967332363) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687883331) (lf 981890278997311552) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526599) (lf 7305604284502109274124) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695883) (lf 94561892663307) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 6715425585324827770924) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 1117012562409242714) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 7305658332095684329492) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5838659603) (lf 963870384875814966) (lf 5838659603) (lf 5838659603)) (node (lf 9002857885867424759972) (lf 8264961099116549947444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65427317907527) (lf 134701181108260) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162383) (lf 8781541974282720559126) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 1008918475777507404) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893667069982) (lf 954863183674900534) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690001951) (lf 7453205256490795139080) (lf 53332690001951) (lf 53332690001951)) (node (lf 3350935) (lf 936849888569327652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 98965106622475) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 9150359765465805717532) (lf 11208532105) (lf 11208532105)) (node (lf 1712327) (lf 8412679180088710447180) (lf 1712327) (lf 1712327)) (node (lf 197920146923620) (lf 7305676342096147333132) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 9731940489) (lf 1035922479140667403) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 9150404810258172526636) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 1103490769484300296) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 909808495569223700) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 105562176487482) (lf 1269787) (lf 1269787)) (node (lf 101717107957927) (lf 9150449850652492824628) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 1103490773108179006) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195163) (lf 6272640667264605274138) (lf 3195163) (lf 3195163))) (node (node (lf 123705863938193) (lf 1035944469373550603) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691389089) (lf 1116992771199942710) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556818512) (lf 7674593206973476683784) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244363) (lf 7453376409769309945894) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1269899) (lf 819740903416971292) (lf 1269899) (lf 1269899)) (node (lf 58827831894059) (lf 918820090991296540) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416439491) (lf 963886875604074580) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076833871) (lf 5903633724897170210836) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013707411) (lf 918833289358835764) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 8043699245025388494892) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 1103475377126588436) (lf 15101206673) (lf 15101206673)) (node (lf 16376365244) (lf 7305649325995941199894) (lf 16376365244) (lf 16376365244))) (node (node (lf 1279039888305635348) (lf 7114014731) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115288719541) (lf 8486484157588052852788) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 5534689829625983565832) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 7305649331493499338784) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 117654858416135) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1117009263874179130) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 7305793433487435923464) (lf 6913024035) (lf 6913024035)) (node (lf 3359067) (lf 101166479114282) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p31258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x526032814885db0364176478b8f2a1e2a83dc5ed20f50bb61e782eca2eb17ac0f351038bd607a222cc06908b11ef640887bc8f030b3c02f81b922fa1e048814785a2ea1e123c0c781108a1ee23f1c7bf0fc546de27984aa8ebb21543ae5117a20609f488b473b8586033c88182990e75450e8a18286a0cf020483351b5852e448232bc4d90cad46ce06e9120848b017c1224745899e1a6a059c745016546c607891af899e031a399c733011d46560349194a35b13ec34e51ab80f244728d4c30d2335449e3e8872682e701fc8938172a34f0be406351a5a126195a8c1c3f72305446688c80b2a3470b2488151a18fa61f7642b87dca33f020416980c6890b020c242519d81da031a8cac55902951cfe02d80b30e7e2154393806d000a441a3eac307018d1d0e059873f0e86215442287270faa465422144878106121a8cdc06705aa031a8ccc4df0d39465e27a869ca32706e403b9192a32b001c036519381f246461a7911c906f00e4047474781661d1c40888370d09463e06a84bf0e31463625b805b07ee11128c5c05b08894626183869ca30f035426286350e31438605990e10e7d461627c80c68e931d24059517f81661cfc42a917ea30719a423b515581661cfc42a872700b6455238cc05b0e31460639f80b2a2ff1c9c0365107a20e091241fc859107e1aa239dc08b0e761e128bec395077545ee1e782eea2f317742725119a23209223ddc8350f75443600a80b3221a1c5a3c7c8110f1d444e040911285530804154517780ca15540a547db8f7e1f6a8bac8110ec91cce39980b28e831d04059510f872a02cc8878164a2e70b6434a5169810245a28b8d16b07ad0aa604082a905210a0e1ca8282a2df14242db8582a2db01e414147b190b21ec289ac7e90f7e1cf239dc8110e750abe03e80e3055e44d28b5c84b0f8945a610382db0525459e8b28b6f022e29c28b2c115023a2a8a8b1c50521e51c8e39187f0a2c342642f0480190b22002425c84d1095457e3a380b28fdb21643f6515d82a20cc2846c31506611e263c4908d05d1456e12d8374a2b343941975157862a0cba8aac03f00d9454e18583eaa2a31e943e5885320b9453e18583e6a29b0cbc8a5c7a50f96214c378514989a2031a38ec0df0e39451e0328365029145161429143816644343c5514183ee18e4125513f908a1e02395c8450e55447602e80b3223a051a3d7c85b0f5d44f6197913ba1ca1bba89cc78b0f2a0baa89bc31521cf439c377473590ae1cd289ac04f013944ae03c805f03ee44ac142877f2237215c3c55119a2361e023bec05f22551cce39f88550e651c7603e804901391c563be87850e2a1c7439387d9223144ce3a180b28e3302cc39f87430e2a1c6439387d5223344640365131908a1f52897c78510221f62896c79b05d544ae0fb8244a2530fdc2a0844aa24f00bc149512581de448e2f981eca24302cc39f87150f260baa3cac8570f29447e04184cb018d1d3e422874ea23b1d3c88dc8450e851e6e38e879aa233001c222474b90aa1d2a3b1c8350ec5445e84782e8a217442c3be511590aa1df23afc8570ebd444e10082928fa321543e851118166443e3af910d90ae1d020b8c07f02e11d463a888350f05442e42a8726a20b0204882508181064202884c71d0f0920ae42c882aa20f1e14059871d0e8d441616e828ea20301fc880510383ee090a880c10302e543fe17480b30f26215439f50fd8a6a04d287dc07f02e543e62a481510a4d1eb6343870a8e4b1c943d650bfa17e1eba105c20904161afa851c3a30b62428a87bcf3f1e1a18c479e50f58dae1bde360838f0ded43ce29390f18fe21bc4391c72310a143be185869ca1db07342f050eb82c605fa874c7f1062a1c8c3d18330a15f42bc3d750e786624396424879f90b21e7a871c8490de1436e36390da8e43212c39087c507a1438638a87e509c5437e2818526a1bb0e9c37f50db863e0d0286cc10f0661435e36086f6a1ab430c2f050d38d4e0cc2868c2050069433e0e885e0a19b1fbc29350cb8e46206c2f050c98a0a160a863c1d707a543161e983570f821e9e42d87a6a1871fb442c8816a18307441e950bf90b61e7285ec313066142ee2d186fea17305141ab484190821aa285bc4f90d3542d63b687ef909a1fba3ffc7ff10b61da2859c6d70e151d663918758a163216c3ff50af90b6211a856c7eb0feb216c3fa50aba14e1afa854c76d0f4321343d042fb861e0bec06350a7805e00c430650a5841e0b7c14650a383ba02540d450a18daa05142a4506b8d5a41aa84fc3a30dfd0a2e16e828aa13b0b6c14647cd802a1f3442a8712a137177c84cc84b109a2062310c6c30c41425e2818524855b0804156828aa12b15842ae810ca0ef101483b50938106134c2028486a1230bac847c77d211b21543c9508b87421bfa844c0bb03cd421e3eb9085906a1d42841c0bf018600d2102c203040a1afa840c4d5090d41fe26e80c6a0fb16a4257507b899e1762405c855101541e62d484b2a0ef020c2698480a0eb1b1c1188626a0e7020c1ff849d09961202838c5b120df0ea437f506d8d5e41ae1d190698b621bfa833c2df051d208642c8820a0cb1abc831c5a90dfd41863249056a0bf1b34378416f821605ba82ec6cf0de1416e28a85170069416618d83af072d415e10382db04b141562db85090b01) (ReplayFast.packedGroup 6 0x289c27d894e94931a3c063494f8b1a289c46f858900ee01d42fa81c3030245ac3b6870d10961b8c36b894f20ba29228b5c3ad00ee01d403c81810ed225ec3d7839a94671bc450ad16b07a5077e0ef80c693f704ac1a249a78b1a289c46f87b10f860eb438186ff0d2e0e8c17383d1134d162603b807b0b6a17342e78a1513f614242c4491f823e060a46fc07700f6167c2d388de8b1b247c2c687b5100e48f445380750ede01dc519523d80ee01ec2d785a511bd163648f858d114e16c44e089df8ce2290a46fca152472277a2c6c58d134e48fc3b787c70ed242c40e888df075a0f4a46fc91f247a01dc03d870d0b6a16145218a150ce2491a2c6c91f0dfa48f4436807700f601d403c92490e1a1c2c2da84dd24961da48588585142a168c2c6858b13823dbc720867905be48d446f924d860a0faa925c07700ea28ce0e68180923f28cc4bd924d114e01dc03c86c30dfe492c46f83a52116247c4d38315247e0e74927c7af0ed149369268a33946619bc521524d8d861bfc1d488df249719cc52142ad85ba0ab2924c07700f20eb41cd897aa48f168c4e05245862a0e72921c2010519490617e83e6a47f01dc03a81d1030148f636b8a490dc61b244a7897b00ee01e418d839d0f6648ee42586f0a47314142c347118dc21c4291bc05f0fb244c48849133001a091291ac07d01c2031a919c5b121460e8c063807d035148c637e84aaa45f168c2cd522d80a2027a915c485090e0ffc83c51e181de4782914c7350fa5489e1fb8591888a1576893806c82df13642ae816f0b22077c2ec51af81de46ba41bc05d0a8220dc8438146a44b00fc911c0d500d90eee16283cf22be1ef41dd52218926010c399521f8b5606b2024c049013d48760818148a43714642ca5219820605b20b7c59102dd485e3178682a42b04240b6521381a2010c24c808ea42305b40b8810b0b29483e393806ca09f00f40365045a09e12ec2629044a09f413c25c9046a41b18fc32286bea2470f940769122a41716bc37f440786c20dac20484070d7d48263ed8442a21f01e4165910ea40f0e9c19f514380f20b2c1ca9142a40b442c122520390b609120cec4a9033a027a900c1350b5e06a28ffc82d100616028fec5d123f71a3438451f9811619e404651f78ab205328fad10b048547ce35990d6a25f44bc12351f1863e0cfa8f7c4d908b147b62f681eca3d71b842e7870ca3d31cc43f484e4a3cf0f741e551e586ca0f2a8f1c065018d47862f681eaa3bf16b437f51dd872a06e40b251db87520aea8ecc2d72361475e1f88442a3ab01948b251d387e21c5a8e8c2450026111283fc2e520fd44be8978448a39f0c541cb51cd893202328e5c007088542461618631212209128e4c541028d460e8c183caa38f15540a751c58a7218a422c51c3840a08f28e0c06d237f442c8be51bd8e5601b28ddc6c70d820e428c9c71f0f39463e3ed8444a31718d442d877ca30f0f2c370918385ca1c228c0c6e10e1145e6172914189b6031a159c4f30d39066e02780e10566066c04e5139805e04141a0823ca0d710a48358620a25b0b94063512b85ca0f2a894c0e5094e028288cd12d0e5d1e2603c829703e61e22201c0ef03cd100620184010d7d445e37085cf0e11441e160829703e644e4142437ba27e090a1b9c3730d6e0dea42dd12f0889216602f91168f130b043c4473b80ea1cea399c0750e65215e02f910690ab017c88c484d80f6463a422c2c3230d1c560308714850701e41414843897645e2420c2c522f520f603d918290770b3c8c9483980c2450241bc4c1225120d625c918a906301d441b482f859244aa036c05b00d9059603b81648487017c121408f80ea023a142c0790509059e03b816682d301dc0b4444780c2111a222c0610889022e03a808a88eb01ec23a444380c2110a225c061089511260308448848f017c123424b80be092a124c05f0491051e02e814688e701ec239408d80ea0232048c07501210a1e03c828688ef01ec23b482d909a21023fcc84d0ff11eae42687aa8eaf21343ab476b90b21daa412c84510491de64228778903b21548c0471390aa1c4a3e5c85510611f263e587c88f6f1f2c3db47a58f961e923b8c7cb0ee11d6e3e5875a9037207440d4807903a201a3fdc81d0ff51fc640e87f08edf20743b74823907620b23dfc83b10451c7e42d871e8cf71efc33d48298f7e20e2413c7bf1051204e3df88128fd31efc3f448119022209a3bdc8110ef5203e41a880e8ee720d43b9471790ae1c5a3e7c8570f9d1dde42b87768d53210c354471f907a1aa233dc82f0cf5005638f80148e371c6c00a47178e2e0052389c713002946e61ca81b905960eea8d1c2dd052545f602f91a2a14b0204852509d81024272145c08105150ab604082ac8903020c24040a180fa0282311c6c30c450d0e3638342868b1b1c1a2506180ce4182241c08309050966033825885270204149428d81020a32147c081051d0a460408290829f01940a7409f80fa027a04ec07d0139028e03e80a2829b01940a6414b80ca052a313c6c30c4d189636186248a6f1b1429b43418d8e0d021a3c6c7068d0cfe363833e82df01fc0b7416d80fe05b282bc06720ad459617291488f131e2414241a5a2ca2d420d1c1a50dfa068a726c46b0d391e563ca817902ee387a3cace4d02f63aba176c2c505d9)) (q (ReplayFast.packedGroup 6 0xe3c4f392a300fa020403f838b113a0e8c90083e507be28649538a0307160e8c90083e507be286405e808300fa01cc040802b128638ec7148e3d054238ac1a78e509c7b3c541a78fcc9c5309641328e289c7701f40408ff105423972714c62903720ee471d8e611c5639646bb805d109a035472f86491c52399271dc6290542010478a8de51fea017406592271fe619247fb8e2989861d1a4a1c38b0ce6250a50cc07d04fa38a41ca8e67143138a613e8e3b143325644a1c92522a2455a44ec38b254602d40148019025e22741f283df07c6079c95b8943143238f44828cff8d8a499250cc029003204bc03e8163072a38a470c82991d99250e05a81e707c60f7c1f28029003204bc040807f143223bc08a8cff1d2e058c4a1859f0dfd28660148019025e01f4040807f1406058c7618e291c260a8450c4e29920a4b1c08a891094334b047628eb7069e097475e4a039c723b947b38f6b069e0a847af825d1eb522760148019071604bc1c789e72546280c43f8a19113a09f4456489d90f622748a8908c913b02fc0418081120a4b1c44e8e291dda05142b388969c53054478c857f1e3a159c2b885d89433020403f88ad04fa3b9474b81511e9d280e0148019071604bc951807d00fe4aec714838b1d3200a400c812f257609f450c808300fe4a942cd8599258e280c28085b513c24b4c4ac4a198052006409792bb04fa28627a8cea102f2383a74cc029003204bc95d827d25464b8c0148019025e4aec03e807f1c5338f474c8e2902a238ca74cc299053605f47a882671e9938f603e807f1c160a6414d8e9904ce3a4a71bce291c6e0d3c71e52e39432168c970c67913853b0e03e80811cb205ec7614e6785360a5c73352df90921e7c8ab4e3b80fa01fc14d82971c754b76041807d09ea12ba96dc08300fe17342cc52bb81024aec96d817902f63a9296dd2bb00fa020470981771c8d286650c88aca5b316ac0f081a8a5af19cc4e152cf8a0a149a963c08300fe168496352c1a58239f41ef8e88920b4b3c08b811512094b3e43d811d112139f673e8e0902f239fa960ce85072a39f27aec6d52171279e4c3895d1eba4b3c4598163143e4b5c2d089e725820c6c08f83310f461fc486f92b1140d4b5e4c38f5d259e22cc0b18a1f12ba020c03f92a50b32166c50385b50a02144c96989e6a5ab1e8c3f890dea5a71b540a281170a9242b429352cf92ba0c6c1d1807d0052006403f838b12564b3c0d5813525a31b1437f52cf8b5e16944f38a1f259b141408e92cb8a4e4b1619892bf8f4a1fca900c07d0052006403f92009ebb01f4014801900fe4afc45983a307164b2c96288e91eba0f94900d20103453d7603e808100fe3d74527827d1c720a847b34f5d80fa020403f8e351eb60a647ae52cb871624ac4ae831b0426099c8ab879d0f5e0e7496588e904fa293a965c3a3259301f404082b8a58f144c2cd52c587464b0e03e808105754afe95f92c302ea01f40148019010201fc1c5812f125604547058e9305363a5a961c17500fa00a400c808100fe099c1c5812f125604547058e9905323a5a95fc8e900fa020495f88e9074201f4040826705714b061c5892aa57f0bf415b52a9874a4aa2955c3a125554af61d082b8a57701f4040807f1c723d3c0be8e96a57300e4913c4bf244d4ade33988aca56b1bf4955c07d01024aaa959d2a7117928660b18a18a563020c03f92af8a32174c2ce52ad916e19cc49252ab85fa0ae2954c22b05754a8636792a89c934a84755817b1c914aa61ab87258de21c94429523d8d8e48f2953c67312b14a96041807f0a32166a862c6cf06360ebc86252a380520522934c3a124d14a860bb81791c314a7e370870ca53b014405042a78f3e0a9c19a420d841a083c35f529ba4ae0ea404f51a1897e0fdc22591a108ed1c4e02f81f10e254a6626183f70c72112a94bc483090e4a562d19262a52701ec260881ca52307c410d528f85ae4a361f083caa517123c2458e1aa513285482e52878bf217ec5eb455d81de0384710435b89721574224435386a61a841ad52858cd2441a3c8c8290f214a0e0298134a503192412c527f8ad204d293ec08105ba031a93dc10921f549e638b87289b571f0c1e94da39b5619a46d1527780ae00d23c5c3030742025c15c42e985820ba43c5916ca4eb131c3178444a4e7040c0a65271863e0e9c1a0526f85ba0f2a936c7a10f8949ae2d8809b035949a617e83eea4cf08ac19f52658b4e1bfa931c5190b2d04e607e816c826704e400d8132a4c310a4310525f8822149292ec1d70bc1496e36086fea4b3026c15e525781ca028292ac7ed0a49494e2898536a4a308dc1a2524b886614da924c6e90ac5491e1858696a47b0e7c37f50cd863e0d0a521c4330c49289e3d987a12119277e0f083e89383205c2ef49a78bce4264378497b80ee01ec91c8505129f433440148df902e20643f6884b0a4e1a7c378482390460cc2453c1290a6d21b630386050069208e35086f08b1b1b0c37f45898b12163451389df1382201627a86948fab0bd43ea458994861624402882310121edc03b807b00f219f433686a5073a25ea2c4c58d144e162446f886d00e6253c45389a722d61c3a4d3c3ad129e229c2c68a270b12237c436807300ee01e44bd916b0e121aac4d3839aa2d71a3c34680c703be13fc2fa494f8b1a) (ReplayFast.packedGroup 6 0x2dc0f6806900ce01949938ef71df23bd477584b90c6a1c5412487fb85a20b3c77d87071de50d4687a80b703da205426f806900ca018c1a88d970dae4c7486b857508da4c342088503267a01940318da900d236840338d990c6a369c1a486d5215a152432986550ff617dc38386a90696367a1a8d0f5016e07b440a84df00d2019c0319323069205144c889ef263a15d423693311b8a36d46de84110dae18d41a78351215a4c4c6dd5323a1ea02dc0f6806900ce018c99f8dc51b6a36f436b863521ae0e24991533fa1ea4c9e05b81ed0046005c9938575266b4cd409a838926594cf61c493268f9f10643e78728a65b0194031932ca6770e8c90553398e4e1f4422150ad929a27744fc8503028a42b299bc6dd070e435a99ac6dd07064c22999c311075a0df2998c0b700c6075c0f68dc2a65b4ca49968d8900ca018c997c1511b394cb6032932900c636e2995c023002e04c41d38134a6534ca40aa81571d0d4ca675481531de14c861258751028d4c7e29986fe9b27364c795927f82aa3e7a935c0b703da0e8c0f34d9380c637da6bfc06500c6369c6e181511b2526961d4926a902b4c8440a8e5107121b5c37b838d00d2019c0318023002e4c9c4d281d7122649fc2ba8135261a4cac6bf811d263e364c989c7070ca949fe033806500c6008c00b8d9902a205146c2927f13dd269636b8e510dee4c8440a838d00ce018c011801711ee4ca44d28575026a4c34989932b80d2018c0118017026a4c3408e8d959b1e18d46ca53298dae4c526bfc06500c6008c00b8135261a04746bf834f1b154c9e4a281d712654c8640a80b70dae394437b81ed071201a403380631b6a37146de863526424c8e98a894ca6431b5c7288389016e1bdc0f6881500c6370c0348dbd1b8a019c6da863500ca365c1c6834f028a36ec3838655263e15a44fc48159ca20e3436b86f7071215d499093230ade2052992c79f06614c8e03380631202274c49d898b0bca0c4c40b881f0f3e1f2419783d704260b9c13948158046005c09a80b703da01a40338815023a3ab475a8ea30c6a4c8a40ac907122623ac28185e5102a4282990c023002e39441c68575026a1b5c37b838926424c8e98a931ea64301a4033806502aa055c7418e8b0c6a3a3a98fca25134a24744a689dd03ae0c4c08e85e506621e8440c531d93de075c4c8531b82a63ab298cc145262f3bac77c86351de94c5603480670d0e1952989c11d1b0941a61d39068a62325a408e88f0a61f169437f530d93a6075c4c550ad8a9242b4292530b80d201940318f271be205547cd530980ce019418f8378a60f01a403393058c06194a40ac7f510294c0e0338065078a0dca980c1151cf94bfe28192fd215a428297ec11d21bd4bee85986d707ba435a97cc2c310ad4bde38a824484231ae435e8210a5eb0b4412252f389c24bc68de87e68947128c1ff8480a5df1b8c38552ed8afe05a2975c1b701f2051a974c51b25cf103435f50778b2641da972c2c90495157e083855f02994b8e0c78138a5c306f40a352dd83ae4b6e50a86f2a5b30ea40d4921f25af03f487d52d389ae103424152cb83be3fda960c15f07314ade95b8115023a2a8295bca6d022e2daa953d2a710ee047444652a7822e0454480526580ca052c01480c6a467160c3ffc7ff0301481634391518dbe1c22809c6cb0dd93fee34f86a125953fde2d585f49feb1b8c1e2870c9fe343941994fcd8c0618827b5c323024a0d127b3c3a901360ae27adc41f086200d278ecf19094908de03e8081046e0aea78cc07d01020bf411582b69e2b481403649439ffe39b414c9012894b12944a188c09ddb1fac773c7f50a913b3608b90de9ccb19cc47444a5894a3994762cec311d11eb636f87ac9d8719cc5274ebd8cee290275bc39f067d3a661508e5a9d2f020c03f85a50b31399e36c90d69ccb2274728c6d721ad22de2d492dc894b22dc33984a5145622dc72892dd25c1394645b84a51ca216a45014e518ce628aa511c6a90fe21492468c6771445129645b84a5256e39440e1808300fa234440d85e709be19e496b8e598b6212ba728c0bf017a008403f9233140719e496b44a5894a22dc33b808300fa19e433992d7147627842d684330961129645b889d094a19cc33b8a3a894b23443f8852302ea01f40148019094a0cac08f81370a4e1a7c3788e17054e2122252c6c30cf24ab496b830b073e41d437f84a50d392346428905d254d22de44e88bd116e2342471c2310c452346467831b0d9e2342469c59f25b5234604180810de2212471588cd11a220fc47186630cca3fea468c08300fe1404282922f11a522de45e889d2546280c96388d300fe22dc43a81631dce0514468856510ea02d403f88d703ce07347a948b780fa01fc1d181ab021e04ac82e88b71c5321243cf908c940716b44f3ce2b119922761c789e7113a38a495588bd0716394472c85af1405396645b831b119e04744b64e51871622dc18d86cf1ca2233c08e8e3a9ca31b1484f8a03871622dc18d8a0310e938f608f8e3ba2960cc2715c67111c538a644e92ab118124c611682b691eb0c4c08a8330913b0e3c4f3889d11ea24c250cc3a300fa01fc96c49438ce6260247ac38b11ea0c4c4a18885140704544b6d1510661250e47a831300fa01fc1d1905d10921e7c198810f023a06ac2d7896c913b))) (q (q (ReplayFast.packedGroup 6 0x51e433b8c90a8f319cc588cb110cde2c4a8b9d1730d3951de5cb8673159d51ce2fb82130c454f7628193dd217950f630186e72879296e52d866f28e5296e52d8ab8a8eb19dc59a5159a2b24172a39c67714b94536189914ca8e319cc57b546f8cde296e3398a5aa8db4b1497e546b8fe61d6c0ae54698ce62ca2a33cacb159a19dc5c7546583860f5a8d3c30d234d518e2798694959719bc3398aca952f2a5c3388aa2a8c31b5c384545f8ce619c457d545d8ce22952a2dc21728b30c4c19752e788164b9aa2bc6791599515633886731611514e33986711585514627d8694a89f0b9c8cc4c75a88e31d433b8675160d31d6596867918e9513633c8a9aa8971ad42cb5449966a19e463e54478ce219bc3398b02a88b2b3433c8b66a887013c04f5433862650ca62cc6710cde3162a20c2e70569404e32c9012a87f047c9f0543d84aa194a9f0cffb27c1505e1809416a87719c43378c6ca843508466654398ce219bc63b54378cde2d02a1ac6710cde308aa19c213065d50c602482bca85f4fa4241542d8996135c34d542b862638eaa14c4cb0905509e5b28671171d434e869852aa84b19d4612542386021a72a10c67518f9507e372864ca83350645c7867516cd507620284d30905506e337867115315066338866f16c9505e11682b4a2b30c4c8ac5415823e25eaa09d2370889504637086bea81f4234198831317414efe1d093bea81b4f64378540b824600d2872d0e50de550260e68a90a80f121c27684b2a80b00c424354038b5a10d445354018742496a9ffc3af2511270640089c0a7fb057c92253fb8062007c09a53f5a7ea325a9fcc31306654fde8b886f0a7eb19bc64953f38cde32e2865d0cb0f454fc618082bca7df1b3c37753ed881a121a9f5c315267f17ec365933ea7cf135c16f93e6a7d310341ff8620841f083c1008622a7cf0a4c0198486a3270c4c8c990bca7cb10a47e653e382ee0f4a9f0c6f127bf21249d2c79f0fda4e929eed2bf0a4d4f6e8ac86f2a5d34ba424353b385fa4eca9ecc65510914f5e28e86bea7ab1fcc3e483d0a7a749b41eb53d18cde2eaa9e7c0dd21c14ef628193bca79b19bc61653cb8cde31029e4c11722c54f1e35586fea78b19bc5c250f38a0643ca9e1d0f10a594f0618182bca133426437950bfa48a42fc8ab53bf85fa0af29dec11f21e71b34879442b885612ca9a1d34320b94eee279842908d94ee6182869aa76f08b431353b5845a188a9d9c22d05794d5608f93550a594ec60e8817ea75f19bc61753ad81720a4c017816ca7571b5c38642ff85fe0af29d4cc8b0cde32329d3cb850cde2e229d2d0d30a4d46ce16291b2a7472e443378b96a5e7035c97952d98b564b62887c1b9221d450e0dc9142a27303ec89c473b80be1cea9d0c4d7252d0d6e06b835a906f06fc41b5217898e485a9c2c6cd2709023e020808ea5db06ec976539f807a4a428e6c0d123994e7616b919c85070b2c141484381b6210a420c0d9108120f625f883c90730b3441c50ad8b6242b2940c2e325014a6e072929a833b03840ce4831819620c211bc3a5046d38ae33c8e2aa7374e544bb539984da1a629cbc63925ed4e5603b807924891c8e391905ea72707847fb53918db21bda9c7c3c525dd4e36370870aa717035497b53898d7a0de29c3c3f1088d0bb614b82eca5ef164497b52e583ee4b92931c5d324c5315662a867916194e16281854aa7071ba42b08378a70307c416782428093037c024537f8a26165a9bec60b00694276103909ca6f7040c8a353798b5641ba765c1ff04b13ae67658d8904d23ae29bbc05101394dd603b80f9036e44329b9c659267d4bd631c92f4a6e316c40d6477980ca3be239bc7370ef208729b7c6af0d56158a9b6c189013d4dae2828524a4ab141492a53698bd215ec2ec5367869249ba9b2c81b0f8d4d8e1ef83caa6c301a40328f3ca66b019c99a45ef8bde1bfa9afc6b90a6d4d4e31a82c301b248dc225800f00264be2989d35326254d760318023002e1b1c362813519a5023e150808ea6b707c4121535984fa41629abc06900ca1ae43598562a6ab1fcc3d28334a6a7008c00b83a5075204ba9a8c1f710ad1df6164877ca69f0a848905313816e005c989534da27e09129a5c6cf227642f29a4c023002e1b1c3628134a68f241c9a2d08d12dd452e8a5908ca68721243cf90bc83f707ec0fc871ea68318dc99fc6ed0e3e211a514ca210cde28a299ec6030c454cd60318272a0d31b1c8345331915e07444d753278fba1dfa32ac79f0669194632a86b30ca14c8e05b81eca63b426c3795315801e112a989c19f01394c367fc8299202138fe71f8f5502f6392a71fc17d02ee38fa86ac723212d430e28885ad249542b604d84b29df70f7c0f64ef383e24be2776c6df262938a671486f29b4f02dc40ac1ed26590d462b7857506a11fee1c48e5086a31fec6d3814506a2054c0aa90f5016e07b440a84df00d2018c011801708da10447768ef3266a24ea779c50321aa14a2776c023002e4cd44a24da786a21fec0a98155102a137c034806313de15d423689cb08221784861852c8ff70d4487a80b703da205426f806900c6369c3fd81570aea11b49868411263a1b542818eed0a511fee06b806900ce019477b8ef91dea3bac25c86350e2a16443fd82448b23004c00285909b4f20541a880d721ea) (ReplayFast.packedGroup 6 0x55c29e9c09b2aa146de2d691b6824f0e9c093408f819e023a8e6c5a523990eee0d983ba90b309fc42c485b8c72216c97a42a7a7a64232152c2a5054e52da179c30305e6031aac2c2a327ed42d685a8571177d42d6ac884fb27922f3c85a856b178d4f262cf9584a16b15dc5ef86cd174656a45d790b527924b1453d8b432b571b1c86e55a98a0656a429392fd022e2d0c53d86c7073e555aad4c5770e462f7a962d2fd062a4b1285ac5a70b562efc53d81cb2169569e36b870905ca4eaa933c3a524cd5696a9387acab4718841118f5aab43047c846559f874a1bfaacec0ef2291566e8759599a1524232ac8c5eb2b2225644aa87090e1a47ec172939d018e03bc34e559583c6561aac8d5950dae2f7cac88baf0dc22f1c36481c30ae22efc28193f70de20b9c42487ed2b321c3c2f6869aab3325644aa868d0d1e077c53d9597822e149aacac70328a1564e50a86eeab231b5c5ef81e114f61b242f8923d17462d0c18a958f822a38ea524c68d14915636347870eab1711ec2ca50b58a0a045c29390b521d5562616c919cab0f0f1c06355858b9a17d2471c60311c54f0604993c0a9a301fc03e94d0a7e30ea404d822d27e112c603e80830961560e03f80830b3556061bb825d06f9553603f807d016a5532abfc6b50d6e043295cc4330c4110de21b8232884b181421286209f2f032c95c4f238ebe1ca26f7cf231f2e05546f752a58b4a4a92abec6470d7d487e1d181e1243d4956424925528a5557e3738652887310e4aaf42278c0e089c311557b80aa04d2952d2a526fa00d2abcc6070c4555de28d840eaaeb0aec15e82f505253ee61d381ad035204847dc532f86d61afa6c4d3291b724cbc6c455738ce22bb29ebc29707a13fbe33c867318491b9637293d69f7301fc01a4e999fde3a647dc54d1816a5342aa5c0832ae547360b5954a8087010c8e6557387fe00d2ab8c4c1208955be0a58378aa9f1414511537d8b4a14840b5937d29de166a9bec5a52a9e165c241816b2105327e9be8c9f191155b637391290d7d55ae08386beaad3188c35d86050c0e0d140908034aac30c841918034aabf0e9c212955ea2530c94ab0405180a244a2ab3c3610d7d55962ad85510d7d558e28c954eaac30c9c01a4f059faa1504782555f825655767b58345064200d2107c20f0525556e7ad95598dd2147419386beaaaf16ac37f4e5981363962080c5ab24b503fe07f81010d7d555605d81ecaaa71b6432955518b6212c2aa7c5a50b292e7e18a8313173d55360f681a2a5b3077c063809325b1552e2908596aa9318dc38f554781260ae2aa2c3a901260c0c15c55438a3e120a23cd07d245611e48405541805254e2a9fcbaf028a30daa9ec21304dd54eea96833eaa73006409a94d4aa6f16d49c9516b8b5645ac38455358cee2b3a9bec5050a12320227bc4f709d6031a304c60926f946de21391b6aa67108429b51538386454aa98c4f321dd54be0eb81451de154b6110822f006954ae37382550c12113c32955298ce6312a89acb2f0ce63332270d13509c1549e34392050d2e476434a55258cee19bc59a54918d9e5242a91c677164b19bc59255218d0e518aa8fc30d09fa1a62a7cd4f90f39547634782fb2986031aa8dc7ed21bd5466189811d0661545e18986d5105954560af81a6aa270b7c859526da18e49b419855118f3e1d528c2c4d725ce121a274c4e9230945060349140aa1f043c296550d871a3942a85c5b70bc1542634e950784d211b2962c11d258954160d381a9009a04d2a81c3132599540608e9486a90318843118465290153fe9c685d90e1d53f6083814c8ff31fe482a448589aa1212a7dc4cb090953e68588582824f049c11d8344a9ef11a413a54f5875a4eaaa79c5090b6e4282a78c5a524b551b608e946ca9df135424154ed8b6a177aa75c11d259d53a634684ef0d29507e22a941ea9cf160ca72c5b50e19538e0eb83d6a1e31b3c87854bf8ce62b52878d0f126d51c6e3b1871aa137426c3785453a8a619e43388b12a8a7316c3398afaa88b514ca225255a4aa52fc338867315fd08ce1198626a91f523c65f5497a92e325aa70c47b0955537e24294dd89aa135ca3054db8a124282a6cc4dd0bb1535e05a81ed2401535603f807d0355534e36786cd174d53460f681a8a99f069c0d580e103d953361d6870ca99719c45ef5407a80e12c2a64c2d30519531e06285d8a98b0ffc241545584ba435a4e0c5b713824152a24d4552891530e0ee83eaa9831b9c12a86030c9d52fe592867918d5436628086a721b13fc67f886f0a97b043c71d54bb885a3f3286cd0d90a6d52e60af8586a96f1f0c1eb54b58e3a11b2a59c40d0c4152c608a83348ff31fe440150e5a1ca0cd2a57c1490ac552b633a8bb6a957329c33b8b1aa95307340bf54a78cee2be2a52c04d01c6027221ac5ad013210d425954a3a2c21bc2111c6070446188a9ecc6f104264f62a50c6711769527e17393f6a93b19c462f549b8b42144c02b80530a6d526639086eea92f19cc58a546585ce519264fc503193d525608e8526a913132ca445493860246b2a48c313107e438aa47c673164d523627990aca91704749f0548989ea1212a43d2c50a59521640887d8a90719cc56b548184ce1a72a38c66f28e151fe18986d30e3d51f633b8acca8f70c3434e5479985e19cc5774b119622)) (q (ReplayFast.packedGroup 6 0x10b44db867513ed00563cf831522ae423441f803d022218dc1fd918f00290d4e1a58a090dc20d4c371893f06261b7c4fc85b5079a1b2403480650de24a84424884f108e0eb43cf87bf0f4e1c3c1ac867d048208fc1fc8a290c5618b479e43f9838221a402c86a30c5613141fc84430fa61f5c3dd880f077a172484691570a1e011438b462b8d921acc03480651e4e18ec32c948113ed0d4e37186df0b6a0d2c0fa8a090d9216dc2de862b129a284c189905f2542211c3d3835913a6140c1a989dc93a70b3c3fa854b03f61c7c1fd92028c5728241a586c913a61bc442387a70fea152c315831306b228a631b94908c571b2437888470fea152c507862b0d925522315c06700ca1c7c3158f12941f1b8c18a892c93a707d42db8a090b6a1bac37086a30d4e14ec4e983530af1274e03480650dc61b2435980c312823c9c82f92a1109e0eb43df94ff0cfa18ec32c9481141d0d4e35586b513a50d2e0fa86e10d561ad44838a290b6a16dc486834b0a06274c480434b8dc2241c5148a090b6a1b243788849109e211c3df87a7145a0d2c37188eb0dbe247436486b300ce0194783835906a61a941d6870f0cfa18f432c9481122d0d2e3fa86c90a961b8c47586df123a019431c86370c6a0d2a516c6e3028a23aa514c6e311d62824370890700d2019c0328a29145a05147864e8f8a06151a516c6e1141228a437188eb120e1b2437888470f4e28b4353853d06b128b63648a090dc2241c37188eb0de2211c3fa90a094531b8c47586df123a241c3648065145218e431b86350dda2124423834b0a7a0d3438f4a298dc623ac36f891d00d2019c0328a290e02051487b4a2980d201940a28f3a9413282436b892694131b8450486d70af1289641f87a906b128262ba8a08944310fc220910c94131b8450286ab1e0a0e144ad814513df4cec0fa80b700ca008c00b88af025e079c0e681151cfd274e2d0899d8b2e008c37f83a302d925ce33a8a3c92930c1434e4937926e19d44a44945a91624ea489c6e100d2019446ac519145121ae374886a83eb07d44f788d5128a1ba4435891303ea159c4f7491393a6244c747948b1459235646a8e8f145a282451286cb03ea27bc03380630ace274c4b98273042628844ce838b122604741898ff09453174c2b14a2186923a3c1e68a21072125ce7478a2d05ce0c2c4ce905d10a61f241e883af12e523567478a2d14122894365806700c609dc13a8301042623548a6891304624d82435c381261107d651481f5144a1b7c98341f583ea3d2c4354a21846208ac510867711a93d2e0fa8e8f145a1b3429c806700ca018c7a5838507022674489905f1092214c3f687c92646196451095a90d761acc1be83ad07a20f4c173815127b209ca991cf4b1d1e28b482f88530f9221243f6879f070a26741c08913016e07b40fa86cd0a72019c032806326464f541d690e50662084c188827306fa0c0435988d52b52085c51053d582a605446e2532380ce018ca4c83d305ce0544139821321c93d2e7a58f0500ce01941b983ad00c609dc17385390602235499193618cee2882991c99d27aa56a27a5c06700ca1aec35983789e0b019c031830b04ed26fe18a871e90d705144a241f59e0a3a3c29c8579145a1b3437888470fea21243f6886b03ea01a403280630cb218c431a8a211e7e152c2a693bb2b52140428485b525a626fa504c6df260e28a24dfca090b421652435c9bf10d60c6c4b94f3381aa034c1ea486b9dda28949b0843f03ea18dc4df823f1d1e14e42bc8a2d0d9a1bb4428875910921e7c4108065107e14042868509141216847998f4b10d6034c0ac810f0a6e11947a2486b90d6019402c871324f200ec01f83330c3a244c510920f84623c0a7a5c86b00d2018c02c84df1e161c4c93c803f0c3a2884216846c8e2700f4389920e9e6701940318da89e17035c06d815a86973d2c38187011e663d241a5853b107d26fe4df8f059dda28924dfc9451d1e14e42bc8a2d0d9a1bb4424884703ea3c149b08637137e3c2c1c08913107e0c544b94f0b80ce01941bc83110e3d26fe0328f2d1d1e28b42848a090b421b3437688490f3e0e0448990d9085a26fc5104f058dc62512392c4c50b8907d6032806300ce36646888e8f145a1b3429c80c30af23c1c0fa872502ae3c4477585d924d6227e2d086fe8e4b019403480671e1a131429c8e8f145a15e40318d990d9a21ac02c81f50076055c775932307be0f947848f0503820354162917e83eb019c03280691e1a018c6cc80b71d0614d478583f1007e07d4489838b025626740f6889f03963baa0fac06500c6019c6cc8e8f145a21ac05b80590e4a25141c2899d03da3baca068e3b03a607d418c9279a4f201b2392c3130e4a0d62747c06700ca008c00b8e8f2aa615d44e995b1071a244c09a811d1d0556c6aa9806700ca3a3c78355538ff6554c4a24e8f9d1e1fec4a24e8f9d1e554e2b7814513dd3a3e7478913071a01a40328f2d1e4e18d47338a249d1f0cac2ba89130046005c4e98135023a01a40328e8f1d1618d45129553145156be13d82b4ab5b0c1434b49bf8fda104433a89bf212e109c4e955a993de1884208842d212e274aaafc06900ce0194373955f0d760df2aa9c60300d2019caa955918822522626f846ca4575224915557185be55461068292a7670e849d954b78b6a) (ReplayFast.packedGroup 6 0x2960a2834903ea02dc033806500c607b41c8932d133a3bc46ce8f07021e14d418981d7038e075479289af007e4a842a282cf077a46f43dc401583ea02dc033806500c600542da8351014a07b42bc80a911d621841c8893312b64cb498581d720be1b3408785351de236e47c281d9281a3e6409f8d7e8153030c00a85d90b6a0d440fa80a50af2144c2d0834b015223dc4d7895f0d9a0ecc213842d102a2622054c1d70152249c056d16120bd02a60eb806700ca018c056898312e614dc08780a8815b075c82f86cd1092214c9fb879f0f920b9c86383ad06fa0c444e9832e8153432c84640a5802a16d41a880c30bb207d405288eb12b6417c42488510fda206c97e90ed127621f436285a1213d02961c29302802b0d2c0fa8023004a0c642db80150e123fd44758941065224b40528575258a24ea052c57912b61b142d085130d9a0ecc2ca86bf084e4b4a00ac31903ea16dc1a580b700ca018c0f683b1002a17740e681d7110e265c2d2895f258a262c2ba89af0d9a15141d9815702a211946d2401583ea0d2c18c80b703da0ec4052895f015200542ba92c5131502a6034806500c6365c2a08dbc802b21940fa85b7132e02dc0f689550b7a01a403280590af226bc2d0905f0d9a15141d9884902a610b43cf8ef51346455c29d82150029029618c80b703da25540fa834b076216dc2df806900c6008c00b80a50a86150409f8dbd02a63ab409781350a6a3e9c01f8a2d015203549fb82a7130502a60ba806900c636f4060802500da1c9c394875d222a1cd40b3917d1eaa3e440c7828d1c960a5404540a5863202dc0f6806900ca3bd429d853f00c6365c77881f506960ec44aa805910c6431c3e287c10eae07ec0ac8119022202940368727222a090c12380ad087e49e2052c06503f6018c6cb80691dea016405480a501aa090c777877f04ce1c5c77483fb065a1c7a431c34b29990ec62de85bf00d2019c032806310be23ac47b81d711e225545078ef51b2e218c29f853b07a60f5c1d683b1108a03549d5837d25ee249c1889340941f075c42f85bd0b7e01a403180590046005c2a08dbd02a6218c75683d307ae04d429a83b101aa45547d3495580d2019c0328eeb0a823e22431c06900c61f0c3e287c70fda212c40d905f124e15d448090972b22179a2a2c6cd22950ece375914b0af2043c929431986a207d405b806900ce019403180590af20ecc18c895b10e23fd44d781ed141e260c0eb810f0a6a0a9c77b8dc31f1a3ec47d5908d01aa14f409f8545007e0fc43ce81fb24f10c661d986c503ea417c3668851103643b418c887d0b5e427c1a881f5016e0e4449981ed12a90c66424879f03ea02dc034806700c63fd40f68a29021e14d48a5895f10c6075c0ec8331066a370c7c68fb11f560c646bfc3f10e250ece0fa8351016e01a4033806500c60164493885f11d6417c3668ff5108e214442988f703da23c440d87c903ae28a49fb83d31dee17946e18f8d1f6214d416280d5076614f409f84b91f561d040fd803f23a528b601180170aea04d2514c0651afe28a475981551d1928a60a981571ded283e0fa80b700ca07b44d78d7f03ae3acc0a98ef692e7109c21689731389216e854817e902b19d44d1434b90b6283c514834b016e008c00b85750dea04d440a4a298dc22812507c34b10b6283c0fa80b700ca1b5c371895b03da0e44a974a0f8dae26ba42dc34b10b623dc37586c90dc624cc1c88313297a369a42dc6e30d9207d442d86f110a61f24375834b00ce018c0eb83d705ce0e446d3810f2a7a5032504c3d713ef513c2f349d3842609ca42dc85b0b6a07d435a86e311d6417442488530f621f2437089070b6e24344e983af11e1274e4e985a511e2165c18d92c093a7430443b41d990a61f24428881b03b2179406e83d690b71bac1a586e30722369c42d86e30d92043c3708907285624fa42dc6e310b525560eb8f9e90b707d41a580b703da1b2437586f1108e1fd43d388490f3e0e44032930b265a043c4ce8955211a1c044968313028a42841998f2f06b2142c26381f110b5267603288f72a5e23aa4aac0651b2518ae795927f1bed0d563d8850e86a71bac2bc434b86a628240fa834b0e021b2437888511036177c26f8694869728240fa834b0dc20d4c35586b506aa18ac2d2899c8c570d5435a802302da165c2d086c90dc618ac507887d1c7a24ea315c313254e38ea1aac6c90dc61bc44248801016e005c1aa83a107460274315893f128224b443e866b82c645ba315c6c90de2214440d85e1004643ec42387f5062638ec31583ad0cd62264a6d88928cd7019c032817702fa38da315c3130d921bc442387a706ae21243cf915c86ab1b2436f86e30de2214440d88470f4e212431583ad0e06177c2f080db13a60d5440087b10d9224fc496850920aa0c548e7883f0cd625521aac7f50f4e20043d8879f00b20c4c1aa835713ee27e44bc850920aa45bc8469157239e151c0fd83f7097e0114164937493ef055403480631c0a18e470349d393d2250418990b88c571b2437888511036454c2f04353869607d450486e106a61b8c364862b136e051443e8a0f2b1d26de49f88930d470c4cac7462b8dc60e8c31586a3127e16dc4a046a38d921bc442483a30f3e05144b786ab211a047490589ca8c571aac987450f862a0e621fcc537084e)))) (q (q (q (ReplayFast.packedGroup 6 0x453a702c3af20b20f4413d94409bef024c15e4dc38d8a0ea4905440b8816163c24340ff81fe00d26d2c3a1078a49026c9c4dd2b1135fe1c88270887715c421d4b0781aa2c1a18bc31706612c1e06c80dd1b8123c606a88f0913f1b1444f4b05809e495a581c5af0a6d2c061c091f095ff020416f959c95f71bec37c81a695db407431a8fd695ab0b3c1244ac3858628b631a87cc941f131c9cb47cf807e0fcc24987cf1413032c03649ef85be0a4a4e9c38504aa09c24dbd5870e1926be4d78e1c933b267470849af9d5a05e474e499d9d2a05e47514997948223a410b892a8e6f3a9c750808f80820a8439b808e932300bc097498b874606a24b9c20d0519257e77085411db5255624e84cb298924ce18d8398925b01e403b8e3885d307cc14b82e88f13385470787891c2523de0a88e1691e30b0417748cd8206052a465c04b0269231e07381ec910f134c20284588f9b48dc22286dd801e004c42b46db8ce61a0a308c05d00be0d62286c3a105fa0ad220cc59f0b9a165a1abc0fb02990d0e85490ea808f0d5c58486db15fa1b341a18ac31196231c2868aed20be212442388530fda1fd43e486110dba2c0427d888705ce0f5c0e181cb14aa3fdc2da857115f6140c08e85490a8e14a471d813f07e2011c30c8419062e1f32443c6dd235a2c0236ec8870a1a18441ab8b090db62bf4576905f10a61f24428881b0eb221243f683431586075c97e90c707ae2bec16286dd2a162bfc2d08537021e057401e88c981aa446403646dd910e184435c86210c2e2c0a308c35716121b6c57e905f10921e7c1a186dd158514361a18ac306ae2c2444386db15fa143458186270426417c424879f0db91436185834315860d5c58486db15fa1964582905f10921e7c2868ad5070a095446482708a1b0d5c584865906862b0c4668219042a184436d8afd028a0d0c561831306ae2c2436688cb118e417c95088470f4e0d6416782450efe5244285850d0e2d23361a18ac306ae456458448c984261b72443c3571612221c5828659160610b457d84110db62bf4391c723212d221e46488cd2b491b768ab8ae089c712dc27146db86ae2c241a18ac30ace522c57d405780ae08f21abc343158639441c78aed07122b54189835715fa1b6c2b6856916022bec966811d15fe49b42e994cc86af39441a18ac30aea2bec281838915aa04740a283130daa0cc43ce86d70f4e1fd41ab81c70a910d0e1a1950d1611107e1c6823123e6188a1a1c34315aa1b745828659160641d411184110862107c2168afb110e2bf4464905d10921fb49b58aff254a0e0c52a4887a1aa417236ec8e3160619bc5834383822e14b21a1c34316121b741c14343863e0e0444383431609221e4718c7487070e0c86b4343919223343658659160608c419f83430c46189c11186fd021e3d6c21680fd15f6218c8b18afe90cb04ac93848638d72165c2cd840d29dd21863f987ed0f92205c5044815a8d614b23e0c4d509011ee62d684b28c670e7c31947a9873e08c4319471b86fe436a319c37f23e116fe1d0924c8a87015caa5453f8ba6558a1fdc5b529ea0f4a1fcc4c10976132482943f58c7218c481443e585864e2a1edd439284102461fb84bf00c201ec0db87490e821f8c88d873508e645b40b180908767037427143b180b645fa1aac4bf07ee110a1a8c3db0dfd0c660df91c883fb0d543e141d98b424dfa0eac3a306a1005600a81f5016e019c0ec81d5132207b40eb930b1f4207f47c241d583b2075405b8319265a15e493581e706a31b1490541d9802a075450289070696030c033806503b20c641d8870d0bb20ecc1be955f062227e43658e3b2b1e047444989cb0b4a0d421d9c0c303b20d2c00a81d5140a0ec438685d90632241c49f86cf20ba26dc424879f12de16941d180b700ce018c8a59157023a084c4e5827307ca0bf41d981ad084e4a721d8ca05120e019c03183dd078a24fc196c6cf13a6453218cc023002e04bc09a9349267507660fa801503aa2814483834b13220e444b7831503b2043c8a5926d0d960c620ecc96f132207d40eb80b703da28142bc832d022a224c2d78351075a0f4c3e2884b0de21b2c0ec435180ce01941be86bd07f10cb618a81d700d2452c9368eb51d5a18cc18cc3ad2abe27e20eac015120e0d2c0fa806900ce0d442da870d145a15d44e5811d1ca202940ea8eb51d5a3a8c0fec63503b33bb44fc41d58b6a1c340eb81cd1322224c7fa83d9127e540ca7889e8814b02dc77d4015802a1b541a581f500b202941a885b50b7e16dc38683ad028a075442f85751202140c478831906361ea441f87b10fda437c84b811b022e044c1fa8399072e059c0fe871a83ab05141a583510b6a1c341d681f50b6e1b5418983570f521e7c3f692fd069215d44e790bd06960d442da870d254e169406083cb0746496a054d2d5211902962bc8015014a02a40ec892703ea051482f834b0d8a214440d81d486331c341d688f106360d5a0ecc1f5018602dc2d085af0a66176448681e70b6e28a20eac6ff11e20e8c18d8877254243b40e3c3ad29c902a600a8579014a051436289ef002a0c4c2bc81450daa0d2c0fa80c320be4a84424884710a20eb43cf87a70fea206c38683590b6a176416790a10a9a168428590d908ca17840328063038e075471d81571b4a36a425c86352825) (ReplayFast.packedGroup 6 0x1a1c328886f10fe129447488c713660ebc527827d118b397401c80cb010602048029227200521fe03e80810456499c13082b690df1adc35d864c85030e0418f926711c6209a048c08701220a0418083bd14821a74279867513910a060438091050223a2413cebd11d10a060438ec3012300a43fd8149050221bc05e80b500320f2c43f812f03ca209c0488904904f020c03e807300fe209c7058e9f1d363a7474880cb00720b2c0d984bf076121fe05e886f0ff60f2c014807d003201fc43f81a3012204d245ecf790c6a3d82140c86f017a01f4014801900fe0a0443f81a3026a1fec1e5809181224eaa43fc86f016a15dc0f6428190de02d40f2828090df4cdc7aa428190fe0064014812f010601f403f8281070e1e5403e802900fe21bc2b7814b12164ca473e8389028a23ba437c86f00fa00a403f88bd0ade15d40a58995131e4ca473e854125fe0e2449a48bd817a01f401581cb1c1a3aa406580390712489c314863504b23a8a140c019005204bc4378281110921be0149337071e05249944281817a00a43fd81490796209c1ca8280904f020475281551d090a0675581551d1109fe7a88e9282f7390c7a6817b1d4105e602d808300fa01cc040807f1fa23d847298fdd1e123f6c7db81f3019600e407c83f724f1024605f92c70ae615a42ec4087810e1fec0bc8827077a09fc0408a4f149623a4048898704fa25f434e828104d6119c313409182f2209c1de88e9149e261c13e886f012209746f2486f80fa020413289fc904f021c3fd83011d89107e1d4920085033f3c31a8ff884ff021ca1e8178810f05e40438281267a096c13f4281810e05e405e807d010200ac12c882710de3d5446388cb04ce24e4140897d13520a6c45e88c1083e23124d4cdd10c6a37224becdeb0c6a374a49cc8c7010225f44a889a9148a238413e83af1bd1232e0bc8087104e02f401582591ca2292c6eb86351be121be1808086904f09a4136830b0c461acc86b80bd079600ac12c895d1366261c52583af15d9187e9868e6a870f38fc4d742819afa18d46ba4087810e05e41de88c684ff1b7c982409180fa02046bb80911ae60a5c6bc409185320a6c6e6408782f2020c03e8073010201fc4658827070e21bc4ae8a4f13664a8c4c38939075e36c46f48d7b1bfa37b46cf827f04fa0a0406784bf07ee06dc07c8091016644342388763010e059a20fc939075e18d46ec438782f2209c46580bd0056107c30f82591352258c49c8635070e376220fc179104e107c9d588cb0d3a26e4442807d0102260433988c107520ae24dcc5e902ea47844c089b903a225d24dcc083010236fc3338db6883f05e4413841e9273020403f8deb1bf636ca30fc6030db2194ca2a933c883f4eac72888cb016a020c03e8029003201fc20f89390d3a47b4a40861f137215bc2ba8135034624144458d911ae2124c6c649b980520064040807f096216b42d88135120a361c6c083951b1524e605e802b126309cc99e8258904f209c728826b08d2189a465c07d01024af42524827949e39941dec07d010224c20bcc179077a209c82948c7817a12941e54827aa1a3944014826d071e209c46385751195231e03e807f034646b44634827810209b403e826b056e0e3c13280b50ade0794413887f8aea241243ac4672731209e00c8029025e0524413887f114621ec43a8897042e0514740482780fa01fc95d899d135e18d43be865d104e1e1a445c019005204bc0a4807d00fe24e44dc888b11fe05149804a359c1e186470d49fd84be3a620bcc179077b1fec8294387810201fc6e983951b5905e61c38d8f017a00ac12c8083010205e41de8ddd1be6378c3178a44877b00a431a8a4b12a20ef429c814d0106020452281451b46366a1dec6350ade27f20bcc1790c6a28d431a866f148905e605e802b04b205e49518d9882f302f401582590106377425f807d1aea01fc6d680811ba6018405f807301f206dc6fc8de10e0e37641658395077a14e40bc85d90af605a43b180b3019e03446ea86931bbd05e62f485eb1bbe36d40688179221d0ef60408dd300fe36b46ec8395059606dc07c80831bba12fc03e8d7500c202d403983550fa61f5c898875f0f7644cc0b283bd019a05d41e681e51b6937e603f8dad036e020c6ee83f7097e15042bf85c9101a44c42214df39ba619a46f14de78a72052a6f2c0811bcd0e1e1c387ac9b970e1444e4387870e394452780830102379c6f986870cd237e21c3d0531b960e1c44e4dcb9b961a1c3284dcb817a0d8c1e54d779aee372c1508de49bf70e546fd4d8f816a00a48298e511bfe0e3c1c68389029236846c78dbd203a07b26c7c0290032054487e8d8e9bff020c03e8d7d1c0237fc24990a109e612b2850c029071215bc0a48939137205146d05053949e19bc520501d805a006427d88b7087611b27f8c5190b393f5e27986fd085212cc31382af05653ec6019803106513eae2d6843326be290a7d3c47b0b9616527cfc3a504560ad27ccc5d323013d5695584a49e97164c2ec41f983e207e41974f3d83e2091a795c6cf22765162792c3010565129e253922c9df708042a14ef78d9e564a770c5d723f53ace338888a954b2a9408e8a729d4f043c37c86fb0d8a1b1ca6a89049d2b1a3c34b4e8d89fa51ea71ec4fd0d3938de37c86af017e560c2ec4e078716)) (q (ReplayFast.packedGroup 6 0x26bc442458f8766137c4ea855d1c1a06bc0da858e93ab134c034863124fa384c0fb877d2122445414b87271c1e507424e8e1b244a26e66b889b384d6385a1d9ce210db6387484989b3076638624d9c1c10372163e71185931c150ece71086db1c3a10140348631015e00841618ce71366382c0db81bb1c12388c2b0858f0b16221c0a5814f00360d24ab682490f0e218c3f48489076526ce2c98e23037e38249bd8e168abf388431482c3135e008403582e719ce1cfc25c84bd097638747138e2300d226a470680f320fe38640aa855f1c1126be000800d1e2926a626c80691c4a008434580c71c4a039c6b886491c2218a467387071c32157c704845d069e386c56a910b2449157e2278455004218fc31480690abe0d2456a91150e4e01b401b814b020e55b22afc14d0abe041490648258e0e38640dc81bd1c1638242c991008f97389436dc2c701ba1f2c175862f0972209441986da904b0b1c06e87cb05d618bc41286770cb51f2e31782c709721e4c3e58684931f385416380dd141e38444c7899d84ba385a4c7ce151c4a0b1c25c80dd1c1e00f403687270e621f2c3f492170ce20eca4bec1490206053c70581bb12c71554711495da43a382a4a8c2ef1c29253e97a8e1c927318e41f884c7089524ae513850e92170ea414548ff8752024c0d64745818e29243a291fa867f0cfc86d8053026123be1808f9e91c73b2c13c48e19a1e0a6c67448cb8cea2c2245ec8bd14ae047452848bd822a045c56248ad8b6212aa451c0d725e2122a448c55909c7054c68a448b8916138a442c2d10e7d20c644b82ba905f0b2c870473d8a0a253c2c043e38bd203bc1f181ec8cf7074487543bd82560ef220fc25504ed0ef61d385af29a9066600c802b047a225c44240918cea19c451d408786020ef2023c5052b2d00860cc8795010e0064048807d0056008401681991f7216c402341998122021c33d841f2559021e0cc8087258e1bac46992b10af111d682e90af20b106660cc873d08e91cde13e87368f2b01f404092a88e7b01f404092a9008d11d60cc867b012200a400c812f08e91cde041807d010201fc0448e611c7211c40b1898088eb244443d88ff124a11c43ca438789e622f20ccc4f3010601f42568429003200a425785ad02621a5445b84890122021c375807f03324aec3ca845d0af20e1c29c84bf08e9066634381988cf722442b888a3022a0064014832b02ea04bc0488795257601f44568a2b039a3aa4706829f092a20bc33d873d106205746c1875504d609b43cf83170e6d20be95d807d1c1a0a7c043807f0cb2185c4178ea104ba2672456c11511c11e56041807d00fe1e544658f5702fa3902451c891012201f403f88a310fe238c0d18eb31159238e44888a310fe0cac0488029003204bc20f804691472244195809100fa01fc45181a30b5e107c29a84b1008d228e451866f115911d61aa83f70fa61f7433384749123021c195809100fa01fc00c8029026a068c482889100fe0cac03e8019005204d40d1890511c64f844f048e386560064014813500fa01fc0d1890511c3232c33392ba9197020c03e807f0f2a3a7a448d3e1112121fe2d684330961024605a887f03da079c1d192ab012200a402385b125a254e2454c07d0102476a44bc0190056232a442c3a9259121fe45b91ad0602011e5018e2b008d1c6e36386fe8123024405a82a583da07941d386c72aad02461cf8f1d0e36024491e4199810e22a432c88a2812302d401480190332079c2d38130810f021c43f888501220a9450f4179a58e008403e802d00520064015813102f204d2152d2c7010601fc2bc854f0aa616720bcc5a51f7102464428897116621fc0bc82a51e32024425242a5874e53442d889c91c5619d411b8a4082f3221443f8897130e22cc518807d00fe24ac18a88e10346480420f810f074623a44d981d724da0a940bc48e1816a21fc0f692ab11c2221473248e1910a293a44bc885149e221443f8a31039a02d40ba81e700fa020403f88971e9e23844c3827d255223a2470c1750052006403f892b025e045474848cb860208f2462c08300fa12ba45ec08300fa10a4256489782c6261a442c087017e00b4442856f08b122169c888c50aea021c22a887f016a07b403e807f003200a409a81a3120a020c470889711960c544428975117a2602470c8fb132a263c9628962912f01f403f8019005204d40d1890511960cc43d1879f0ede1f0c44288e112ea275496289f2910b225c44892c51109238604181d125764ec475783d30cce0e544c048cb80fa01fc0d18083122a21ec49288bd83a24aec3338eae90ff15dc45b87a8904f1a1ca2847a9939219c45274281861646b2048c8e90f523af2043c091010e1fec1c0831f24ce3b120bcc07d010201fc71983951c8d021e04880872a1a261a043c0911e3a021ca8689b2810f0a0405e802b04b202449518087016a01fc1e683cb10fe54344ae83af117a209c46581790c6a3cc40a28155140e3e948f581ec91970244043806b016a01f403f8231067a40740f681a31c9222ca413c0bd01220a040158259010e01ac13a82310456209a43fc0bd01220f341e5828100560964043806b149625441c683af04ea21fc11588e104fa2912140c091050223161c68e6690ff01f404088c4850318a4048808700fa02044c3828112ba) (ReplayFast.packedGroup 6 0x11da141c1f7096a040c70582cb25ea18e43c389fd0fb606ec1418e2307ee135470f41c9839e38641668103020e036c3c68e21099e132c2ce81c91ae203540698e151c1a0f8489241c99c16036c71084cb1c3e133c711857f099a389c07381a30ca2039c7068e1101b638842668e1d0c7207245574283896a11120e7c1031c1603d401781cf0f321d8c14184dd09ae3a2471142838f321d8c0e7878d0206382c1668e11020e04140178ce7050618a49068e1d1ca63a460dc82cb01ea00c41ca89fd1b7f05a425f878f8af6121c70f42838062073c3c681031c1601dc16581b9059a384402f80290046031c6df915f0f1e00bc1498e1303ee0a0c33991429d13387c97683951ca53a1624384830b46165a6dfcdbf1c4613142608e1d1c3e37a69d08dc89b7f1f8470e84b91c4236fc25f8e1e9b7f13e4a7747e18ac237223ccc1cf0f1a040c70581b9059a384402f8077020e04141658ce701661f847118799097212dc70e8e1f0ac248344434799839e040c70581b900ee0b2c1668e1100be1e340598029004612d406387e11c461e64710855d236236fc70647e1897613146f4478d804600a406480db018e134471041cf8206382c0dc80f5004600a40178e270f1a032406d80c71c42133426784cb1c3a388c70f857f039e1f8441e8e52839f036c71084cf1c46132c70f857f01561d8c40781670b8a05d42ed81cf211238323c6ce27059a38443c68e818c62389273ec1050206132426384c31c46387470f9095110d1e360818e0b03720b34708805f059600bc1498e1303ee0e543c682870cd2387c4fe8031004600a425a84bd090613a4710478d80ee0b2c07a878d22361d8c3a08169098e130c2bd8e1d2126387a166c6830599399601e83b09cbb131c5628e499ae21c644bec62f1c490b360838105005e339c12c82cd1c3a190e321864b0d7d0b366738107020a00bc12c86411c4e040c70582cb1c9225f401780db1c42132c2678e1f1c4638942bf82cd1ca70a4c709497d946a25f46b84e4999ce041c082802f04b2190471380230052031c7248d71158a03ac7104e498052008c06380c9020e041401782590206382c165897d99ce190471384c70c5201dc4be87189bc7378c7064dd99c421574348c0eb06e338340aa8d70859739241658e27058e37621b7c36f028d0b2e72482bf01ea00bc72984db09ba135c70e8e231c3e1a4412c8349059638242a0831906df421c1aa42cb805e392415f869104b2339c083837106de3864ab882ca8d231a44729c2bf004600a401780c70526384c160830d1c291906320957c9c9338441648e13057e391e01782929c7f12ec2da937b06ca382c0a785390ab2387471f8e1f0afe0d543eb8e43901e172271fd14700620d940a7937b1c7e38549d08e2705a209847084e3f858e4e847134e39838225f41b28e189ba718c416882450f0e20a46e940e981d2031c6b88e3381da38aa6d9c2d10a8218e46d94e2b82aa3832165c2cb1c2520d63148649106a3872700c327020e4cba6ffc2d9229137f603c91b49be7442497240db81ae036c6f94dfb8552384a442c2d1110937e606c80d51be738340738d709be30b1c1774ded89760ec26f5c4c7097a37a66be8e1c9bcb15042244de382aa377651a8d709bb338546eac2611c2d36fe8bd8e148b1f01a401080c724fa0b8416b8e131c22385403c81f71b7e03542c792f89ba70b4425a86849ba3035c1d84dcd8c92372626d845895db03b48f1465b9c360fc432d4ac584c61f2c70a40e781ce28d61328e1681cf039c2318e1c81cf3844712863508d2386c1f88aed1c46131422287d922121df47098a351c2e09ac1368e0f01ce385251ace2508d6118c7108a351c39039e16f808101ce018c57f8e21158a031a6dfc0210c6a18c470e91791c4d1d1e16d8e1300f20b5470a82e31c4e017415f80dd097a1d1a125c8290d0900460de805d069e36fc899911d227e00441254dbf8016003499049b981ba0afc17082dd1c22384c4dc8e0f0efa423c3c84db7857e0b5416b8e111c3207dc1a78db384961d449754db18aa6388a6d6ce0906de38626d1c2c10f213646082956a9b1f442c0364d8d82aa361e0a48e0892bb06fc0dd895c9b031f44503906120ae387431484489afb117c7104d7ba3ce385a6bcce1704ba383a6bbc9b31c1d03a603180e9018d06ce0d982c5103935d603c82cb226526a605584b9096e12ec25e8e1d1c3e388c7138083110e364c4d48e149ae7442c1244401880249da68ace1706ce3822576c06301ce11a470d846308d6387471083f1097238940108a3509ba031c15f82df05c6384c8c58e10958b07c416180dd09ba135c7118e1f00f612e40308ac50fb244c48849133048606fc0dd834912bb25747044ac587ee111452bc6351c492946073855d1ae2291601e8a3b81ae01b251ac4691c360fc471386db1c2a09a432d4a319c2a09b470b4a2b81ba13923efc63504891e4614b82ea8d070d9c70b465b8c5e28d493a94850cb50b361fb883d0fbe44c493a4285859a0a143c88682881713542054a0786c6385a4fec07926a126e64dc868181ba0b44507458f814e18c43be878710521a043348e1f0b1e424a4f9c1ef03ee468c70946818c620b0c34049e18c62275403c800d1c26424416e8295051d2756161805f10ae44840f781f7052a0a2c70948858c62))) (q (q (ReplayFast.packedGroup 6 0xa412582e304a6118625a84b91bb2031a129c05f02de057c12582e30f1a18a402f8e09036e01dc0b78e1d0596385c13287191ae1092eabf886f0c9a1ae4086416f80be382402e846119ce092c0b78e110b1e382c0db82cb00ee192471382530c9618a401180290e121a1426c8829018e03243a4458f8212042c321416f82de017c704814100be38240b7834f1c320b2c125862908c215841a48e170b1e479c70a459d935e1cfa2c7c2cb1bf21184125862913fa384c02f8e0902de0d3c70c83490b1e0f34937458f9bf22754177800d269a1e5a2b0c2d705ba38547098df913f911de51a8e1088c311840b7834900be382401781551bd6385c7068e27250238441a7845b88b6386212fc05f1c12008c014825e8497092c6be425fa3b203c470c919b069e3842125c03104be11646d880db00be38240df84bb049611862318d70849705bc1a4805f1c12055422e8e171c1a386c01f82cd1c220d3c1258e191c4e116e1ef912a859b0b2c82b8e1300f20ec212fc16f0692017c704802f018a12d426c84cd09b609647118e211c4e38440df80db0497118c1668d7082df017c704805d059605bc25a84d909a613347118e1f1c4206fc03d80db0e921fa422e848b1c3505be0b790850e5a118c6b8824b1c22097c70a845d088b489470d425f805246a2125c4631ae205bc842872d0ea64424165828704963854055825e84970b2c125806c850f488c125c005048505be02f8e09088a386414380af037e06dc7118e0b0212042c0b78e110aa6092a0e7c1cf1c4d092e165803119ce1164314920d0492389c125878682df0b840b74287888a386402f8e09059603d401880230052051c29c846308b235c4314815508be3834710939d01b626a4143444580be382416580f50062008c0de92e10a72116431484631ae2055422f8e0d1c4226a406d825f050f0a1c70886490d310a1e4d7885484bf017c704805d059603d4018828705aa0b5c1698e111c32384c0de807904be44cc06d8d7c87671d44972428780be3824011802901d105be0148023018e017c704803119ce06fc0d881b71c463834705816f0212190c2a9845885073754708425f8e9e44fc0a391c525c907263b0913f03ee06ee1a7824280bf0b2c07a80310206382c03b81c90376097c71382d905ca0b7c1718e151c32384c7088df9072a017c14182871c3a1f847118de91c3e4bb42609110850f072412f8e2705c6384414382df1c2607dc1658a5704890a1e0e4825f1c4e0b8c708805f0206382c1728e1905be384c1ca82d91c2a37e40dd80c500ee0b2c07a80310efe44fc3af8dbf22650a0e0e4825f1c4e0b8c70882df1c2607dc16c8e151bf20b9470c80c50206382c08381050596339c314920d1c3a3a443c2824484bf072412f8e1505a60b547098e1105061dfc14386290ef90a1e141877f0392097c70a82d51c220b4c70981f7129e072412f8e1502060b5c082867d018a00c422c90950e210a0e0818e0b0392097c70a82d71c320b4c709839505aa38440fb81bb018a0b2c07a803122361d7c14381690cd21e3a12fc25f1c3a0a0c70881c9018a00c4129855908b1097e1418e1104be35c402d81031c1607241708e1905b6384c6fc81bb017201dc16580f5098e457c887879b02ea0ecc1e683cf03ca38321d9cdf91be1097e0818e0b03920a0c70882e11c320b6c70983951c32039c70683cf1bf20ba412f8e0e850737e40dd81031c1601dc1418e2309920ecc6b88e811bf23bcc6bb43b383760b364428e2485070b2c14184bd098e39f47108e1d0c52158422d84611c3635c49128727222a09241a4814e8507017c6fc81bb0206382c03b82cb22be1e6c1418e19059a35c407388411c190b360dd81031c1601dc16581c9018a00c41668e1d0c721112166c56108b218a439f42839bf2278471241bb8392031405c81031c160b2c0118029014e02bc0dd81af0372388c7068e1920fe039c1708e271ae238440e78a0f1c39073e2c78e248393008c01482cd1c22072406382831c4e167470f89511c1a03bc5768e15039e0ecc71241cf8052008c0e480c712a238342ae82831c4e2bb470a84bd0192073c70c82cd1c22040c705807708ee27524a8c2831c4e00a401181c9018e254425e84fd1c4125460818e0b035e11dc01480230392031c06482cd1c220b2c017895088ef11dc70e859d1c3e18a4419c559110d11de2ce8e1f0506389c01480230392031c06482cd1c22040c7058107059600c431c84c7106638340d784771d0916761418e270052008c0e480c701920b3470881031c160b2c01784c30b3a387431c88331c1a06bc4a8c9fd1ca520ce064879981ce283c6b8459d8506389c26181c9039e38641668e11059600c42ce84590c521a14419913f13e609122cec2831c4e130c01480230392031c06482cd1c22017c0818e0b00ee04141658539212a388c0dd857f1c8602ca23bc077088b21541a491c6850700a401181c9018e03240e78e19059a384402f81031c1601dc08382cb006200bc3838e2303763a1470f84c12526457c3c991090526384c8be834907960f3417d895083930b3470881c91c8e384c0fb84b50206382c03b82cb0506387426c84db1c46389c0dd8e8110ad0a0e1668e110392391c70984b500be040c705807705960a0c71384dd09ae388c70f81bb0afe0fdc3a487e30cce) (ReplayFast.packedGroup 6 0x448d08e190cd20b74709410b818a07ac0868e2300be382407a80a701b637e47108e1504be0b6416981471c4e384c3a687dd021507ae0848e11021a388c0b78e1d0a7207ac06d8df902d2388470a80c50bd2097c16c82d30bb2389c709863925ca4c9c08541eb82de387402f8e090a720424708810d1c4602cc70580230052094c0d881bd1c1a386407385eb0e0e35c471381eb235e38843408e15233a0f84aaa41eb8bd602e406285d9078e05ac0f5425384ca0424708825306920ecc70c816f1c3a295c0848e1100be382402e82cb005e27f442b8e1303e20a2c9378e0f05520a541e690ff1c29094e0b78e1d0212094c70843b382de387402f8e09021238441a7825384a60c9c52b82cb021221547084265821a388c0598e0b006201ec70f84d504c9094e0868e230166382c01880c504a601ec1bbce1f04cb164c24342538212384402f8e0900ba0b2c899913f04a6389c16f917d1c25094e0b78e1d059618e4124410980be38240848de2821702cc705816f1c3a15ec2c9883d1c3d042608482e105c6031405c810d1c4602cc70591750bd605ac9c685d88213043471180b31c16042c084805f1c120b2c07a802f19ce05a413282531c4e19041938259069244740de87071c31094e12983b31ae205bc70e8dd5131d0996129810d1c4605a40598e0b02de387402f8e09059614e40a182651c4e0ecc6b881551c1a17ac1668e1f00f63972132c05f1c12050c12984df021a388c0b480b31c16042c084805d0596008c014802f19ce190419384dd04b2207406387270e0e1b8cac083771c1e09841328a5101e50ece0b78ac51c390b3626a8f4a84a70434711805f1c12008c0148e21235e133c1dd4169804600a406480db018e133c710410d8166382c2da8253021a0d2401781691c220b8412c8ce7021604243209150821b05a4708825305c2017c70481bf02de38742a082cb01ea043488e807922d2384a086c16f1c3a1e34086425382d238440b78e1d004600a412982cd0192036c6fc8e211c2a37fc16a810d9c4e25f408642cd9c3205bc70e80f500be382412983190e9e05a470881bf0a820174165911d1aea384c16d832684a705a4708805f1c1206fc0b78e1d0a820b2c1a48dd51c2a385c6fc826504ba35c4707803d00da1cc416683b10fb618a498a416982d238540b78e1d04a6389c31c83b300be38241ec810d0692163a1d9c16f1c3a017c70480f505a60b5c7098e19069e0ecc18c43d982de38741298e270c72017c70481bf0a820b2c074425382d2385402f8e09037e05bc70e8541059603d416c878d064e44741298349069e38349468e18864f00bc03c8e5284a705a470a805f1c12055447b826d1ae105a602f8e09037e05bc70e854102d235c40738e0d26a638920e4c63901d105a66fc805f1c1206fc0b78e1d0a820b2c01780e90c72389c0b4807913de384a0b4c05f1c120b2c0df8e1702de38742a080f5223a05541a4834f08b63832074d2370dba112a059c0b302d2389c02f8e09004600a416c878d01d205a4713805f1c1206dc03b816f1c3a017416584b509ae13743a48e1f1c461f6c0e440b382d2389c02f8e09036e01dc0b78e1d00ba0b2c70a8df9064e1d243ed80b309ae137470f8e2303930fdc2a08442816738546fc805f1c1206dc165807700ba0c9c3a48813016638441298e17069e38641a481c902d2389c3838e2302de387402f8e090a8206dc0188ce70b92171c2bd857f1c3e12041e583df07b2383437f85dd093e3882193c05f1c1202cc7088253069e38640b48e2702de3874262832684a738540e4816f1c3a017c70480230052118470a82531c3237e40b48e2700be38240db807702de387416580f5223a0efe2a083278e0e388a129c1c91bf200bc19382531ca50c9e0b78e1d00be3824011802908c1092e2ae8370839337e40b48e270166384402f8e09036e05bc70e82cb01ea00c406282e505be3864709834f072a07246df825282d302cc708805f1c1206dc0b78e1d059618e4263824b02d238546fc8327069e158470c4169849603140b78e1d0166384431c805f1c1206dc07a82d305ae384c70c81f71b6e0e541a78db30a7220e41938e230efe036c3af8e2126d205a2125c16f1c3a02cc708863900be382412583bf1bf2043470a858f869e35ec70c43bf82de387426380b31c2218e402f8e09036e01dc02e82cb22be1d2488487db064e4bd4009814508950c9e0b78e1d098e017c70481b7059601dc0598e110c722152125c16f1c3a131c0598e110c72017c70481b700ee0b2c1a48855021b05bc70e805f1c1203d401180290192036c0638e21099e132c71188371c3d02ce0b78e1d00be382407a8023005200bc12580b30192036c6fc8e211c2a0b548cd8dff236209642658e271c460d2470f8e250c5e20da059c58f00be38240db807702de387416580b31c4e385c1328e48816701dc02f8e09036e0b2c02e815f0496163c059908522be1ef4abf816f1c3a03d401782e304b20d24193911d0632043429c8e230a4213742ec87070bd638641bb8e0d077e09841e78e148b1f05bc70e805f1c12008c01484b5098e12e47138e2105c656741ddc691018d094e0b78e1d00be382403b81b701ea0b2c88e85411c4601748af87bd0e821d7c8ee8395237205d41dd83cd22063832125c15f02de387402f8e090046)) (q (ReplayFast.packedGroup 6 0x448ca400380220294057800283630d2400881411b0d02f60088539028602f2052c05f1c22295c0738d7101660b0c6fc92f68007000c6f3800300ca06c425f80a51c3d06c6059805f1c220b0c6fc80e8814b06c4710911f0166017c70882c301ce35c46fc8a0f1c4e389416f86351c261df43c391150fb61c9c22380072445000e0d88e210166017c70882c301ce35c46fc8e091c2e072431481eb1c4e389401092f7109a131470f8e2306e217b410480031c32029483f4003869e2b543c19115210a1c9c9708003244508260d88e210bda14e483d82cd0b160f8c0d5917483d7039c6b880b300be38441618df9141d072670480b300be38441618df903d6389c31c84c7039216240a2885483d738240d88e210166017c70882c301ce35c41738e250c6a162442688451c3e388c1b881eb1c261df488a8727244a119470d41eb95fe009c15994ee836302cc02f8e110586039c6b88df90972295c97b416f80b644cc1d88743227e00140a28242817b052c704405f80be0b8c71380b303d6388425e82db1c2601e41708e19057e02f40338df901ce35c400882091c1e07fc3e58e1d0362388c0b7862908aa095c0a68e09037a1d1a0d8c0e71ae2016c00881c11bda207401b87e50361082601e806d0e5e1e6c6d141eb80be0b6c70982e31c4e02cc6fc80e71ae2267470791071b4619a43cb8e1f0e562554222405f80ce07ac710911f1c3e017c1048e1c80bf07ac7108067099a017a104c1eb1c42019c1048e23099e017e02f80c6841307ac71080671c4a02cc0738d710042031c2688e270c5e0b1c426820784be385a0f5c06701660b9c0738d711c4a008406381eb04a6387436d8e27040e137426b82591c46387c1a482091a2a15041b7835500061f6c3988a3a83d7039c6b88e25016637e4008828b1c3a192426c84d308ae389c7118e1f04aa093c0a6821d03d50a2e31484b501ce35c40598df90db6389c26e84d71c46387c8c687d922621e6c3f38a2b1086176c70681ed079a23c41788e13050b0a5484e42658cd20a1212fce39043b06fc70440b39c2a02cc71241479b1a3832084d1e91475036e0f8803d147608743bd872e81670a0c05980210c6218d47138e1d05b24502059c0e71ae2036c032806700d238240598e111c3a042412f894d069e386470b82671c1e07c401e806d0e4e1f4488a8147048a389c05887071bca388a12fc0db01ce35c40338e1101660d240fb8e0f04ce385a0fbcf3d007a363a084c0db021201a403386510e0e4812084c0e71ae2019c70880691c3a02cc0088e192abe0b3c97b84b91b1a385c71091231c19036e14180db1c4e039c6b882d103ee467c70981090efa4454393825f1c3a131c97b425f81ce35c4036803f08ba386a0fbcdd303ee384c15481f11c1d036e01080e71ae2029c16c8e21018e036c26d84d71c3a387c8c687d92212489c01e8e0f04b638443be8dfa836300d41fe84051c36122c70f40e7946226cc71282651c4e008403181b11c4203ac12f84cd018e383c23b8e25057e37e40738e0d0c6207c41229091227e0a5c3cb8e1310820b7470c42659c4a008403181b11c4203ac12f84cd018e37e417380e71c1a004417182df05ca38447098e19079e26cc707878905d221641a4834f1b0d097e0d88e2101d6389401080e71c1a018c70e825f04ca389c26880c705c60b7c1728e111c2638643be913f0f2e0bb46bb42659c3a06c47108e251366119c32d425f81d6389401080630c6a18bc7088e2705c645220d8c4771c4a00440d88e0904be09948ca8e1c84cb0b0c25c863514561f9c898913f23a106c61618df91c4a039c70681b108c6387425c8a2c84bf039c70680110bba45dc71142079c4e1374711806101b612d40ff82071c1e384c1608dfd04122572129ce151bf2136c2698e271c3e094c0ff82071c1e4a14709425389a6387c26c8e2309b6389c6fc801104b208240f58ddc841306fc0e08dac83d7016c03d82c7096a4f3c1d8928b006e0ff4841416f88ba154c70d8887007e228c70f416984120db412c4147a22a1f4497a801324e9043626f8df90abe3892085c14b029215442ad9566821335c4059c0d31c1a37e470a80db1c42448c70b40a781e237fa02fc0211c490046018816f1c3a02cc7058011096a131425f83771c450046008810d1c4605a40f581091c2205bc70e805f1c120b2c0538e0d036203a652b80e8814f00440538e27064e0434711816903d60424708816f1c3a017c704805d0596008c01480e71b2635c470a874302161f643ed91090e620504143410b82de38740538e27021a388c0738d7100be3824165805d03d600440b483270e860d544128e1e814f00440868e2302de38740848e110c7205a40f5805f1c120b2c07481b10f323832008c1eb021238440b78e1d00be3824165810b014e094c71386390022386416b82dd1c2a384c4dc877d1c421e1c3ed92991272387c8398e1a814f03140f581091c220434711816f1c3a017c70480f5014e036c6fc8e211c2a097c16c82d3028e389c70987530c7237ca129c1eb0212384402f8e09059603d417282df1c32384c0de834f2355042e0f581091c22043471180b31c16017c70482cb01ea164c70f807b0216094c71382e51c3206f48c84253821602cc705810d1c46164c70f857b03d60424708816f1c3a017c70482cb0c72) (q (ReplayFast.packedGroup 6 0xc9c386436f863620fa02ec05d00b6056a105c2550c8e1904105832886db0c241f74369822a04745454363822a0474540435f8852189a19ec6590d9644f2193c3e907ce364c385432389aa092a18cc01d005e04c217cc0b903c90bc619e928285db12cc2d1848709590ba68c1870c85b70b841e542d1859e3742166ca3b09724ce2165c1a9009a069a164c6210c0a501a163c3a1113d027e070804d013d0b0608a81592a2242f215fc6750cde31aa156c3af03963bda145c2f91d290a16ad1822310da3d6c1194209850a1b2c65887ad050a1b2c65882090d9e2f2ca608caf0d9e0a145e583c9141a1b3464c81f504121b2433b8675163e319c77087d5216e1d12143c1cb25b50a1610491170d9a1b3c5e086c90e161c244f689e90ba20f24a8f80c685071bcc0ac875910a1097e80f8fff072a3dda12bc3a504562c02129c2b7057a1bf49f384ae84131a1c104424f873e0c7c319837f22b60f9a125c3ff090d087613e8ffe841308243658cb10d961b3c5e686cd193a173c7fa8c3d181247ac1d68565190a284c50b86a10d921a7c8b58aaf0de6212442987b10fda1f241cc93e30a4d082636580210d0e1a3c3468cb1142632ec06384ff0ce646245914207822e047453541eb8106135406341cf89e241e20e4cf291daa054c6fa41b58746277a0d8c2c913f906361d28323024249420a3c5a3021b1b1cacf40e9874e27ea073c67517dd02f633a8c0e816b19bc60940b388ca2c0a057c0e50139029635d86b306e9017e116933c80230e8c1f5400f89760344247857f02ce1d9c3b187e30e7211cc003808c801b128492b801f2851002e25080a28007017c70480e71ae238ac005800301da38541628e190582384c1638e2705863844058805f1c12003470e800f0e4e0efc6c0400f800603b470a800b058638445288d78801b002c1628e190582384c1638e270586384450390608017017c704800301ce35c4719800b021a12ec71184df001a387400180b701ce03cc2a989a8801b017c704800301ce12e4125400b801a3844005805f1c12000c05c80e71ae2055470b8e0d06c64d8a006c05f1c12003c70781f100221c9c88a82431c2e002c00180c901ce35c402d81550362383440e83df001900460078e0f01ce35c401e8206801f017c7048003016e039c6b8801102aa38342ae800f0e4e072470d80a50f0e44fc3ed80af00f201ec7098efb1c3d02be0738d710006017c70481551c1a15740e48e1b0192016c89980bd08ba38748e58a3a814b000c02f8e0901ce35c40aa8e0d0aba003c39381c91c36029412181b1028a02bc0f540a581ce35c40028a3a801f002c0738d7100be382470b81551c1a0f7c00180c900b600446739115001a20740d881b722fa382c709816d055a063437f400d80f2003470993670485002e02f8e090006039c6b881cf000603240738d7100b6017c7048e19037a003c899913f103a1c9c0058e11069e0a1a005c00b00be382470c81bd01ce35c402d80030192003c40e8727014a386c0598037007a383c0ff8003017202dc05a80e71ae2004412c8629006a552c1fe8e1f109a3872059c05f1c1238640de80e71ae2016c00180c9001e20743938208801f002c70c805f1c12000c05b801100f201ec0068e131c3e003c70782010a86386c0528727222a06ec4ce8e10814b000c0738d71002207242ae8146801f0b9c073821304e6000c00580a51c1a157407780e71ae201e4709800f00020b9c064905700da1c9c3e888350d3102960738d7100be0554704400b80be382470c800301ce35c40528e11016606d470d80e900f6387c00180771c16002c000834900be382407384df1baa03cc10487270e964b8429c845d1c3a0c6471185eb059908260738d71040f000c064806c836b017c704800301ce35c40da81cf9c6638520dac0b300f2384c02f8e090006039c6b880e9000603240da872f0f360a1417541b581ce07246b840b380be38240de80030192039c6b8805b103a1c9c08680b30392386a086c05f1c12376400140e98aba38aa059c05f1c1206f40738d710006032405b80b50022339c70b835f06d202cc7328e0e816707fc20040a58692017c7048e19037a000c06480e71ae20554706855d01da38540528e1b08ba38740b78001001a47d491140a5807e07241d88727001a4454121405f80be0a0c001805f01da38340788e21021a14e42ac85551c3a388c25c81b5015e0b3c70b8e3f1c31017e08680b301d21c9c0528e11021a14e452b855500be388a074c011029238540528e11021a14e41a489630586039c6b88003098a02bc0da8e0d0aba28ec143800724121e1a057c003019203a2052c0110d06052202fc4c50fa21122001c0031c3a017c05284d9040e388a052c0031c3a039c6b8805f014a38240de8e19015e06dc705807f00d206fc711907f039d0436008814a8167156470e405f8412384c04080af0006387403480b300be384416180e71ae237e402d810d226601ec70f84d3018e0b7c713821d0c5226ba10ec05f1c223a042c44209815e02cc02f8e110586039c6b88df900b601e4899810d81ce35c40868e210e56072470d800303d7117470e41c9807e28ea086c00308be3872057c0031c3a02bc71184bb1af902be0018e1d0aa635f40738d71015e000c70e80b300be384425b8e1f021a221a052c0031c3a) (ReplayFast.packedGroup 6 0x198c617424b8dfa0e841d286cf075215ac41487670636144412580c92b1e2a4a0b8c501049605c42458c4482e31b3c378885110360c6c1a486eb03d20e4419181711ea50c8e1918a8f151a15f42f0432382c6563c5ab424b8dd6043c36786f110a2206c42487b10cde19c441c83230496058c6148c21218630ea125c349063624cc1ce83ad0cc2199c1258c2b0f7a1782125c53703d20e447d18f9d09ae092a191c10f0dd60d24367866f0ce220e4378884910021ec418d882502ee0eb4191483995162a449258a8886470e743338323185220de37088358e1a16d42c243238a6e0e44370870d064605c47ba482586362092414c3af06364a24412c1512541208e11683010c4e1a5c253c2270d3a0f6625383d8903b072c1e9481380fa0ada11cc2390c411ff63ea869c8fcf19bc064476382c6047c3b1423990da08e431347e582c653e484647e3823e1f623f0c115022e2d221a1d08d03960d0a3eec3d30f861f143cf884b10451f6687492ce8f97199c06447bd8b6a4a7a3ccd3e117c11e3e84681cb10b51e365528117022a2dc23c4c3af126518362e986e10c1a0ba23c2d215215605b23b3c3a90c1a1d9a3bdcf4f1dca05546d7473f8cde2fca306c5190dfa1bec2e98f9924c61cfc2ca9219081a4b4c0b69249005e18fc7eb860c8ecf0e843a54763ab32100239cc739074215bc7928c268ea74f2c622475188224eda3a7c1d703962a123a6cbab0cde2eba3a5c5d30dc20ba23a4c48b188a072c5594747a5a6165239cc7390912089c11686270862508c180929b07b21a5a3a0d2bf06651cfe28c9263242a504239cc56707520e942b786710cea2ae40648ccd287e324238cc6b70d621af4aa8471182da166a36ed3f3197d1b6e077916483770b3c0dd46d9898a3792348c3a32985182601786088d0b0e8c9e04683877a535a2f6c5ed0f591a0625c91d68cd316b4a99465b8b3e3e9a325c3851b49191e01c8a08813f065c04f46438dc23b82320c0751259129e07284a68c7b0e9cab4462f8db2193a304c01b26f917b677695268bbb006c89c45c791c609da2c7c0e126d9162e02990d08b03033c9a7456185be490a2afc6b52711157609481230c11124621484aa891707340eb8a9288ab426487640c98aba12445cb8455171203245ae848b16ee1b3482f8851103627dc9fb448b89222e5c22a8b890aba248c492855f0b6a178440c884b0de21b2c245455f88aa2e2437080c916ba12445cb855d240a1c345c983ad0d961bc4428885310361f242f3944f07a915760648b5d08aa075c5c4449f8bbe160426f846f1159125e36586f0892311545c480c916ba127c5b3849103ae15bc5bb857516de125c2ae44918aea2dbc22a8b8901922d742488a7103a2179c40b856f0fda3b345bb4491893e15d45b78455171203245ae856f16ee075c248855d90c2425a248c45517122d9c36084910aba27045c0455d8b4a41bca224553875e11da24fc6c1093e13345c7907128f9150e21984250c421ae43038b032806502a24fc49f171e133636b90d70566099c1af449f94e215bc0648b5d08aa2e240e88b77093e16d49d583ad07a61f1c40d85e709be1a7433b83011599127e22a8b8901922d7486788170fda15d47668b6e87770e14193430f828a0a0a064c0c9248d05861878e3c819324944918a4901922e3c187869d09f203949d99444819343d45cb8161240a2e4c80988490bf23fd45a180c916ee1b34a3e84cd06de2d420b0c923124a19dc566830502c2070c2df83c70e0e1c141dd874482c316d422a8b8921ea2e5c06480ad16ed0326a3e86e11dc2248c492816105f60e8406481c307d6561c38383bba77219d427c8b6682c31b8477090f5172e248c4928ff5240a1c344db8b4317262d441d690130cee0c6c4248acd0cea1ec45b3839704f61e2a064c2952b5a43d45cb854316861b3c37084551712127c53889211246249433e868714922e4c06485f90cb2404c424884f10a21ec43df881b0c7a18ec2f08241047e13142da870d16a20eb4499831b02c20eec1cb454388aa2e2487a8b971fea4e3c2da86870bc22e4c40c884b2025133628184cc893f11545c483a3093e16d42a18b770b6e2e049028ff50b4a2e4c5a1858d171e17e436994f1113e2e5c5b78b510a060c6c9b945438746248c49285430aa51556343938e893f127ca2b953116cd127e4928923093e2ddc2a1c3a30dc23b842aa855d0b7e0f1c2a195868abb1b8477083a307be54749c64555860a0e8c1f3926903ba561a24fc3a308aa2e2487a8b970aa6370c24f8b6e8aa72b34a2286770b6216345c74543a782444caa244cd96de14241638b80898f08044f744bd8baa47ea256c6d9267a0974982449f8a061b3437894a31092211c3f687f521f1122ead28b9288ef0c6c7ae44738a0a4b3c2c1810f2a29118e21493b688c3152c0ad875b0ff9115622a856b16ee15c45b78577172e13ec491892522e653a49658a7108b7045c87944558bd21a54491892528f62922225c4331f99111e04b8478888b0e849204401823e05fa1ffd0011cde0a6480a43fd8cde529a1fbd2110b310ca6082832887c70c04111822d0d2e292407283d993de0ada1dfc4fb0af10eee03c914487670e0409942c1828a0b021bfcf851e0e05546eb437785c209621b8c16303960ebc875924f1265093e1e2824e864f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa647e944018b5213d4164c69d095e038c16442398472089c7ad43b9870249c21b8c6bd0a2a145ca9680e8859312bc9bb84aa83fb07f463b8679165d07f633b88ca8373549489a40cd875203320bfc6e30b9a1c320b8c15f03f900262b783a9001205c4066c209019905c62b580090ece15bc16481b902fe305408a817082ff05fc004856f0ece32fc3378209197105fe0bf81630ade00247928bf50ce230720bfc1b902fe047c16481d100121d9c2b784010eda1e843f792cf2b4230320bfc2c900121d9c2b781b90ace32240bf8bfe86d31e7c1b1417f822a05fa1a1c3891d510c5e0b181150f1d0b26004873884130c041048696854f53b42b14253a57e4b3a0dcc56f0ece0e941d4800914e62e0c5a981630372094c40090c90ace2dc2129c009074a0e841d4856b03722d7c5398b8b102e433a0dcc3a5074215ac2da80090ece2e0c5c586e10e1a0eb41d48a7316be07440dc8daa84130ea411684a7276d06e61d28b53075229cc0b187b110020e641cd86a70f96161a0bfd5990cf505c61a18cb4819f42343d1876f039a43aa066cabb0cde2af202ec11d0fb100262b3805d02e20024067908d0f461dbc0668767075205fc33d81b882ff05c402e80cd019e1d9c1d493e1001205fc3018aa083734f84846879f0f861e8c40d8a9d03a2430415383ad05ce1b8438685b52332178a0bfd08d0f461dbc3378aa30cf6321a067c76707420ea402e800902e2159c9f0908d0f3a1ebc858831518522a2c06781630dd20da2067d08d0f461fc418a92cf12da2e92066c05d00120c540b8856b0ece0ea41d08295019e05fc61c8a8f1336159c0b18c2b0a0a06e45d4908d0ec61e743d190b10f5e1dbc3f892390b060e640c1852b098207041dc80cd244106e61d087670ad630e42b38c2b0a0a00244d081f500ba05c42be8c430d960c54846879d0e3e17dc9da417f80ba002418a81710ece05fc10481630371082602e8171001242343d187f1019e15ac3b383a91556159c54f85050ea214aa0bfc05d02e20024846879d0f5e42c418a856b07520e643c483ad041205fc53b85670dd21c3454f85b52191082602e817100120c543b381b9841238ea0bfc05d02e20024846879d0f5e0c541cc83ad0f461dbc85880cf030602140bf8495106d05fe02e8171001242343ce87af062a0e641d690b10ad61d9c2b3817f18ae141437094e682ff1bf421482c8819f0174004831502e215ac3b383a90742033c6208ab1195e058c846879d21621ebc1cc8789075a2f44374870d0b6a160c28285671915033e33a805d001205c42b5908d0f4a214c80980cf1e4a31ba067c05d02e20024846879d0f5e19bc2b5876707522acc06781631965033e18a8399075a1eb2004c5670ad605c402e800927c22fe2004c76700ba05c42b380cf07524f840048a80819f159c02e817107421e62004c1d10012023e1eb93f70f860106350932480130744173804100120cd43d1881b2332179a004c1d10fba0b1430b80cf0de21a8419887a30ede206c0bf8185247e433c2f381b90976126c2c08009011d033e42488510ed61e7c40d8185062e179c24d808e808307443ee82c505ce0a5437990e510922144109876b103605fc0c290cf0bce06e40428041019e137c25d849b0e662594129869a849716d4867405d84960e941d0856b075201745a68b470e9e0dc43e2881907a643b41d687bc86e30e9402e8767169605c43f792cf0ace2d2202ec24b0ad61d9c1d283a102e201745ac8b7b03960dc40b190eb167e1da43b786e921621ebc3e383d3075a1c342da85830b0a1a9c3e5839c80bb092c0b881cd00ba1d9c1d28911091a179c40c884b0bda1bc43658b7e891b0e943b38911121a137c32187fc80bb07340b190eb0eda1da43b8884b0eae42c43d7881f0de201740ae90ed0bce1a7c35080d70b7616e42c38399073a01ec246882e87c70ebc0eb92888497092c1d283a90ece29a42b58a6b074229940b883e30ace299a1f1c861259d092e1d283a90ad629ac1d081d714c905c60b886e90ad60e941d4824b07420f8c010891511f621ec245c1d109150f8e2b383a9074a4a9c33083a5075215ac12585670c2605c437483a116aa075c24583e30bda2db21f1c3a507422d54365865927ee0f8c5b5466184960e941d4856b0ace184c0b886e90742045c53281d7091617b453786cb0cb24fdc53683e385ce0f8c34e4613840e2da20b8c24b02e20e941d48a610ace045c59c424b8ace092a1b4c50f073a0eb441a8667185d092e1d083a906d2045412546039fae2a5a125c6e10ad60ea42b3824b023a2a7c0eb836309161e7c8ab82130c2e2a841af8a9686c7205c3e181d706c6431a2bec6fb044e3f34301955a89171bcc428881b25b60d8e0e385e083fb07f41e9424b8ace092a191c1151509092e1d283a904961f84531424b87520d8a0b8c3a1074a0ea40b8824b0ad60d242458a8520ba075c428881b0bc21b84191448b87420e941d4817104960d242b58115169a4174428881b0dc2433c191c5b505d1092e53e8115168d05c63b383a1075220a436783a502e2092c5468a650a0a4564a4886f10426184c2fb884915221fb492f86248497047c5ab81630a0a0c6c36786f110921ec41b7839d0cca03220b8c56b0ece0e841d488290d9e0e9437e86f1109220040b8836f049630a454581630b0e) (ReplayFast.packedGroup 6 0x18d437892db109220ec3b593b082df02dc0f2806902f615ac0fa87330676074401180170ace04c475680671d46019473f816f1dda07244ee863507020a1c1a7893a82df05ec2b581f50e660cec0e885670ade3bb40e4806700ca4a9c1c8834b02de277448086cb2b1e4ccc3ee416f816e0794034817b0ad607d4399833b03a2008c00b856702624a9c75680671d46018c6c180651cfe3bb4a1f88df123a217c86785e70d9606fc26280d702de4fda19dc17b0ace15bc44688af067621dc95393e0867705ec2b788af0ace07242b581f51dda2294365873303ae528c37888511036179c25d85b510ba008c00b81310a7202dc0f2806900ce01641c0887d067605041b9815301ae3a8c75682410e850dce43e80b703ca01a403380631b7a36d431c834f1b8e36ec38182e8867707241c0887d0abe1cca0bdc1c9067605ec1ea88ae82f70cec4498eed114a05ec0e4873320be211c29992a706e60e0443e81450abd14ce19d889320be21243f6817b21be22321b9c733038a074c44685030da221740e4806900ce019403180590236044c953815702a20e046d08d9910fa110421f81fb0482443219dc17b016e079419d81f50aee1ccc776806900ce01940e5837313ba278c4e593170e66417c42887591dda277436588670046005c09880b703ca0724034806700c6051409f893b07022404953940d0cc6360c7518ead087e1c4a1b9c733039605ec05b81e50046005c098833b03ea15dc776806900ce019408b8e7f1d463ab41b98a470a6318d475a4373822e1ccc0e581c927c21d5c22d893f0702241a19dc1c90bb60ce600a838d0af105ee05b81e51dda0724399806900ce019403185750ae20cdc0fa838102f625344fc8a470d9e05140eb8eeb1b2e3bd49fb80ad0b7a0f920bdc57103ea0cdc2ba80b703ca0724034806700ca0e040bd895b140a4cc498c417b8e6615c40fa80c300d2018c36586f110a2206c0bd85330a6216842ec833906760744a4485e68677224c2db8898867302dc0f28a2882f71b2c19b81c907021ccc2b881f5016e0794011801725a20e9419d8339013a05b41b9887d11720744ac2817a86e70cdc0e492d106721b2c1b987330ae207d4449814503ae157e862888086e71ccc2b881f503a20dca291c6bd0a6d0f561c6873c876f0c4ca36437f875e4f5c82c4373a93e4cd2168c3a924b10a962f0936507a90726728873300d201940318023002e0a940e48523026a36246d385eb0ad60b444938a05023a3a1c76885411dad0b462b582d12916018c03280170046148c09a8d890386019c2af42d180ca018c00b80230a4604d42b58d8903864174424879f2a32241c0a28e87218a4c420e4c2a50e6601a4033806500c6008c00b837f0b76240409a88671b12369c0e191250ad607244e5905f1092214c3cf87c907a60eb41b9893b217a05141db81191e4e367478384b905a116ee15283368abf23ac483837320be0eb450a437f854a39444f183378ace15c400a42a59ca21ccc3b382a5066e157c363837f0e7224ea1bfc86700ca018c985806706fe4174428885310361f2431584c50d0215ac48981f5139e075c2dd8ef11b72179c1a780d702de0f52340c023002e4cb4098932b2aae15e2315c06500c64174428881b108e1fd4367862b0d0215e44e585cd028a273c28485488d0315ac92e81f48abf1ccc19b82a5265a043c03280630ece3944033855f0c561c141b986808e0b0a9403180650abe18ac39983370ece4cb40878e510e0a4c24340c6810ad607d446f925c8d0315e434085cd0de2458c4f488471282140c0a28ee68abf008c3b38017054a4cb40988e510b6a157c2bc85ab0bea0a943b38e510abe15e4996932b0d8e17ba2afc5b5066e0a94996810f00ca018c985806706fe01a49ab855f0dc2158c28085270fe2214482e86f30c6a194c4a6455f80d2019c032855f24910cde152932d021e0194031930b00ce0dfc3b386c71ca21ccc4f18789066e1c6c0fa857903ae3bc46dc87990b6a13140df9357282221c403380650a02157c293895b0fe60d3c3e483d51e6605be161816e8f334cb4087925d0f1f205c3f692cf1226286a38dc767054a4cb40118017026216ac995871a8f131d9c152932d2656394439980c100ca018c8f8895b0796260c1d78dee8edb0564a8d8754854b02dc1524767816e1d9c2b881ec8ecf3944399806700ca018c996930b0ace15c409581f503ae3bc43b38a05028a15044ad862b06e61c14984476780ca07d40eb8ef100c64c2c033837f0eae1d9c1b99309075a1b2451947678d021bc4428881b127e21f42a090ec8eaf0d3c944475182560e9c58186bd06811d3e36793c28e7b15bc2bb80148e731b8c98447338e66268c33a867713123c94461473380d2018c9dd89890ce226aa353c4110a511a86208846c8d031b34367893e8cf7561c193466585be25ca331c1d327ee03540ae46619492561c9c6427f862a1e7c8ab9473107d05ee0bd827e8c2745a415a417d80fe031a0bdc17b02fa05dc71a46038df60fba2f1c07500f639022dcc07900ea01ec730458388e21cf22c0d05b0a6d15f6227886e897f12fc79b84c11e7512fe26284bf1e8514ae35f85210a3e00d2257c4d7090512ae34092292425129e0f887de8937035488c9224892b4b7c37640ff8d8a477a025c063009603fa246ce551faa)) (q (ReplayFast.packedGroup 6 0x3c3477680b700b216240d882431dd6212442881ed224a17ac3f687590ad615c47878f1102b227e44ee80d7097214ec01d81130b2249e41f8852483633bb4033806500c600046cc80691e1a1ccc0bd81c90046075c0e981c502ae07d4741856b0ae20bc44fc89dd1dfa417c3668503007a211c8b1806d0fea1c9c2a4880b0e490006399817b1dda000411f81b103ae07d42b5857113f2277482f86cd0a06211c3fa9385098a15220d8c23f015602c40d88eed00021ccc0bd824310a21d640ac803b00da1c9c88a8249218a25e2121ceed02f602dc0328023002e417c82e89f9129a159c2b5886b13ba07b409a891d023a39fa11fc1b1000205ec0e480b700d2019411f824303da3bd41f28eef04ce3ba40f8833920be41748974339a2e21cca121c001036208fc776873302f615ac2b889f913ba417c36688470fea4e141f293f6847f1ccc0bd8eed03ae074c0e281f50b3a15ac16782c313f21c8482f41b180021ccc0bd8eed00d201940318da1047e075c0fa856b0ae227e44ee905f0d9a140c42387f50a9213140d8423f82f63bb405b806500c6056c6cb875b03da214c2b5905f13f106c6032806319aa01a46d0800102de1ccc01281d703a607140fa87cd036216ac1678d9b1b3e242c37f400180d2019403180011b4218d46d440018e6608fc0eb81f50ae215ac0e281d3038607240bd806900ca008c0ab800106de090c01e83391d160bc477f43398ad60ce2121c1f50ae215ac0b7817500ca01b439487310e6a1ddc3f4833b23f2090c1ea8413098a11044f485cd1e91104e0e4806900ca008c00b8e8b05e204d477f832b25210f560fa856b016e01a40328017052a028424484f10672139c79c436f8d961bc442387f522c6272c22085c10a990cee0bd81c900d2019401180170cb218d4745813506560bc477f81f1043d0ce622089e9063b13ec9e4424380d2019471686351c6100060b781f50b5615c40bd87330d961bc442987c910921fb4410831d0c6e18d419d8001000a00f401f861d067205ec37581c900ca01648998743227e090c1a48391241e27642818528867707d42b8856b02f61b2c37888470fea01b4393880b06760ec4433886912f6140c2e28548867705ec39986cb0de2214c3e48339859e0b0c1e8431d80d2019468b8e8b048f4cac37f423f82f61b2c37888510eb202dc034806502b2056c01d823f1dea07b489285eb0bb63ce479d80d70976042211fc17b0d961bc4428875902b2056c01d80b700ca18d43bc81ed224a176c7a2821b81ae12e4084417b9dda072439980b700d2019c032821b048e05ec2b88567066e07d40f68a050702075c98c895a82f70724776821b048e1ccc06080b700ce018c0bd89e3023a046c08989270702256c19c823f03da0c740a98db5069e0f2c6dd431d80d2019c0329316847f1ccc0e48eed0436091c0bd89e30236044c08e89270702256c19c86d310e201a4033806500c601642b58a050a06051411f8f0d1dd6366421f91251e1e035c93c85ff063a289211fc1c91dda086c12389e302f60474493838112b615ac50281450a06176c399811b02260ce4369887100d2019402c823f06763bd4230854b224a17ac3fb8f391e761fb406b84bb25e649e4209909686770724776821b048e278c0bd811d124e0e044ad823f028a140c399811b02260ce4369887100ca016421f86370c6a1c5c394833b14763be48928f4486770e044ad815b0eaa0dbc4c1433990e201a4033806500c601640ab815103ae074c0e28da11b3207d411f82410ad62884502424787aa072210dc3d5148d05ee0e483d502f60724399806900ce018c011801703ae07d42b58a05043605540a2895b070204d46ca8d8484371ccc0bd81d703ea13ec4f1873302f6075c0fa856b140a140c368816f0b56070c10d87eb0fea15242da85f4843715ac86f8a0482f705ec0fa856b0aee278c502821b12b605143b6421b82f607d410d85eb039244942b58577140a278c03480670046005c1c08135124e091c3aa815906723afc2a08ec086730e0449385030da201a4031833908da3b6c208862d0a521fac38f831513050ce631a895e848f1fb497e421b82f607d42bb856b140a072403480670046005c10d895b070204d4123421b80d2019c032931882f7176c10d856f13c605ec3c785e684370ce40e4417b816e176c0f681c900d2019c0318023002e14e40bd8f891d4636d417881351efa0cac01e8a3b059a1ca4009877704360a9633b821e82f715bc43880b70bb607b439981c900d201940318023002e05ec6de8ef51d5a0bc409a8f7f06560e0401e895b147609040a0834f0e5237443bb84bb273e0a8c152417b8ade21c405b85db03da07240318023002e12e431a8eb505e204d41c0895b048205ec7c18dc5007a37420bdc56f12b602dc0f6806502823be20b7ceed0e6602dc03480670046005c0f2817b0ade159c2b5813103ea0cec0e8816f148e278c08b82479d4614c4756416f82f615ac0fa833b0e6607442b38eed00b205bc12386cb27ee1bc4424885110a61dac40d87c9247e433c2f3837387a612ec06e82c50382448433c90e0848f045c4ee416f82f615ac0fa833b0e66074401180170ace04c429c80b703ca01a4033806500c639fc6c18ea31d5a05bc46f90cf0bce131406b837307ca1c542c893f70d9e091a1b9c1d10d96) (ReplayFast.packedGroup 6 0x245c48e8659000d02de40b88190fda212c378869f0d9e23aca4a893a804b009402bc00100ce018c1c58276804b0094000806900c6015c011838511d61b3c3788849108e1fb43fa8337120202dc2bc86a126d6244c48640b780021b3c19b856b1202241c2818ecd028a21dca9b854880af009402b8001016e0e1419b894480af009403380630659009602b80251479015e034806700c611b41398429045a271433c88e4804b0304307800100d2018c012846d266a252402b40c180020e2c78240b780ce018c13b40b3823a452a056c5230689023e09580e90d7a2c0a02cc15502a2334a013c5031445008e7828000802f04ac58140138b6a43b2007c5a124a5001e032806302a2055c6d44001800e15ac776802713f2003c0e4816f0ae205ec399801710921e7c009800102a21fb44e592cf268e0e0449f8241069a0d3c09e8155038a074c42987c90f6205d40608063004625bc1e590590732362c1e8816705e21d946e7879b0f21009e000801302a2001c2b8817b0392051402c80270a8a25a202cc17b1dda001c2b5801710921fb4000801302a2437a013c93b07022402009c1c91dda05ec003856b002e21443ac88490f3e15c40008013028a009c49d83811202016408c815d007a0cd202cc00f0e660724776817b000e15ac00b88530f9215c401380010026051449d838112020f4c424879f03f206ec88a87270f0e1fa43bf83d710ce277409f86cd108e1fd42ed806900c6016491187170a1610fc6de8547224a380c06e84bb09c9009e003816f0b5656ac399817b1dda001c2b5801710a61f241e9817b001e3bb4003856b002e211c42487ed002600040a290df023a217c48e811b0a0604fc0a186cd100201641d682cf004e24349b581fb03761dfc3c187170f760fcc2fe9239107e0e4c1e04027839205ec375817f0721004e776817b000e15ac00b88490f3e15c44e58013120e04749a240178de2417c36589f8800f003c000873302f63bb405b81f503da075c00384df002e159c013810f0bce206446f884b092e2772013c08f0bce205c40c87ed10961bcc82e863513ba2534489886b142653ac48e4017800e1ccc0fa81d7016e07b4000817b0dd605bc0618579002a044c0598013011e144c01340078e6607d40eb80b703da00040bd86eb02de001c00a81130026417c428881b011e150400b85e4811f01a4031931b1b79005e0bd81f50e66075c003801502de1bac089801320be214c3e48001028602dc0f6800f00c612e41eb8b0715864f5475a4013801e00040bd81c90e660e043ab893e800f02b439981f503ae02dc0f6800f000205ec776806900c614e42b380071b8236f425c8dc50c6a277422487d7102a203c08e891d10d62534367814121e21724a5140078a7202b439981f503ae02dc0f6800102de05d4061806902a6005c00987750eee1f443ae87290c8e001c7588faf1f52393c1aa818f1f6a3d6425181b701f206c2003c5670a72072403480231476001c01e808f1d5a0bc47bf408f8972110a00bc00102a6159c29c873303ea075c05b81ed001e05ec034806300b2008c00b832b026a1f7404793e11d5a3ac40de82cf160e219c25c8742802700040a985670a721ccc0fa81d7016e07b400781c90046086c0df8013000a07c41668eb105e23e020dfc00f03ea02dc0f6873303ae02b42b3800102a6086c0e48023037e08fc1788eb1097214c410f423f9f0212e410f86351f05087e2b3853902f63bb4897874f13b906fe0df800e8437072403480231d5a0bc47bf81f1037f00f4152939e815b01a403186a0804f17642a08a28801f00040bd86eb02de1ccc05b806900ce018c00781f503da075c7c48db502a63a8c0138f8b015a3e1c01f83f1059a14e4089c57902560052056c0b703da019c0318db500d23e240bd86eb0392008c29a957b1f1e15e4178832b0a723df401e8a4506b60b34394865900261ddc10f4027816e07b403380691f1207d40bd84df08ca3e1c01387270fa202b436589a6815b4e1c36c80ac804f02dc0f6806700c636d4690816f0c8e39140d093130dfd003e27d806300ce000400781550ae205446c2932b26ba555c0b7400f8002044c0b785ab0ae2019c00781bf047e054c0138ea31a42091a013c5db02ea030c03380270bd63fac7608187032e3d9472b81b701f200e432392f30e4e1224247875d04363fa211fc06700c636d42f58de0837f0004089816f0b5615c42b585db02f63bb40338063037e15044fc89cb0d961bc442487ed047e054c08e8cd921ba241a11fd2cf0b86203489891d70886141c294400f8bb605d4061806900ce018c0138fe11bb63e240a985eb1d7e3f8c0c38197037e3d8c72a80f90072191c00792f30e4e3f7c244875d043712040d8c57b02cd044e034806700c6044c0d884b90976376c7f181550bd63e220d8c06900ce018c6ef8fe102aa13147c585eb1fd5044e0348067224a17a408981551f1213147c6411380d2019c0318de1098a376a000c73300d2019c03280011e1a044c0eb81f50362131425c8f110bd23c3a0d8c06700ca018c0008d9903921ccc08981d30046075c0fa857102ae3a0c1788efd007a01b439887e909f61394787411382f6044c36586f110a21d64033806500c600046cc80691e1a02dc775815903da449401d85db04363c3a089c06700ca018c0008d9900d2))) (q (q (ReplayFast.packedGroup 6 0x16b42138545236d1a7e185827904ee3b2c17186968d0304ac1d38751068219ee217841d047d1986361909e8cb3032410b915922ae2e8a329c519239a52ba274c10f09d102d605a8c0e8c7b1fb484b94528c6f18dc56c866f15b918de339867717ad0c66190831888a7114c2ec462d89e21a62315d48b14c1181e11885ff8486188c35d81268bfb1b343678bc48b87167c2e1444988920ad22e5c11f290d170e35985ca8453174c8e6417f845205fa1e1c0210785170636786a28b1719cc56345838ce6032223ac27d08e9115e08e858284231a2422b865080c708442c585c1085a00842f6855d00c6189c2128dc909e254222e0c5c10b85172e35c85cd0e8e015a2e4c4f10d390fb60db83ec8b8b50c413942098412505a2e1c58b06a5170637180210b7b15748fe83c38786031a2ddc5d1018d16766e491ef0e11018e010869500c61a5a2c8c1d30d39162e01085818c8615742afce8d018d15761e4868f25dd151e2e9921a848f048c123453b8c0a181c09643d9aa0e189a1bdc22707b2189a175c4e921c50016175800506f61e5a274c7ed0a5a514a259cdc90d29118633880c88893510c15c4445917a19cc8b344238846188221ad5ad12920cdc22242118042084437191fd29260bec8cb8c7487870bec2744211878611842248dc30ace31d46e185af004213cca3191b7084e03fc159843520ce221c259846d033e09a4131853704220002224c6eb089215e2298c503137d1126298853b08923244a4580c904ae31d2224c5310a76151ca458c58878714c423083c3198211242ae943b0a9b13cc2d691b7084e3c942a2c887296a12ca1e1c531078615122a5c67d25dd0f0e29883c30dc615742a6854b194d15362a686e30d9607449fb854b0ce20b9c1598c5e8a9b1b8c230854c8abb159c224454d994a152e82f885110a6206c3e48526889314c42248ab1191633042a58ca1277a2e1412b94688a9711242988cc10a7650ea224c5310892151655c8543a8de3c94a0d44498dd615e41e184490d9614c429d8543287e15142a3c671288e095c5b24545946e28e41b9454393b6275c1b943c38a620f0c625867128e23c9461144498a6211842248257165619cc664453b85160084321853385f6031c27c869c8a63196423085291e4a19d43378c788a57429caac45298cee19bc5984527a19e071c8604403899e1a521b9c6f110a61f24428881b03ae43b42f3837327ed028600d80a087870a0418583c30d3901be217806f08d90f0e20180210785100e1c2830b229e0fb434e83a3080513560ec84d50a450b2e16580a11315149623285368a47144c2d085078e2203f42cd44f7aac648647f843c3878613c627784fd018d13b6208909689470f24063412d825a128a274c4ff0d39139e3378aa289cb1a24229865088c309540108687240a1eb41e4865109b2547c06343fd87fa118223dc51308f512e67fa84dd271d07e62d786bd03f210bc45344ab897646ca251c1250069125e2e585950cb64e4c23f942888f71b14a4d91c288c354a457b4449991e2e34a1f8ab686db078c1b64447874203fa21fc39f1c0d0cee1de833a8873078400840c18b620302209c5d905d103e62e880f885831ffc2c342b7839a0b0211ac1bf056d0896a6383ca815b0e9429b80ad0a2e145411a822500690fce4f782b8804740a4736903520623cb4011902287cb02ec0f243d5878a231c14943c18e1a536438543bba1f6262a1ccc3c703e90e4e1098371934a519416840678752019a1b7d21d299d0c6618c834485e7190c17940a381c6028a1adc21306ab0c041684001800216020bec00102f90d3e000867a869b0004295434b8002162a19dc00106e108e60008238867300042ae433780021b6a193c001064d0cb6000854285f700048d341eb800207aa179c0010cc1029e00080a685e3000489642dd80021d12166c00110d90aee00089b6854f000457f42a580020bca149c0012b0d0a160009594849f0004524424780020a12121c0010c790906000916a847f0004ab0421f800210e210dc00109ed07ee000955c83f3000489441f580024b620efc0012a39074e00084e88393000493e41c580021f520dfc001246906f600081de836f00048d741b180020bea063c001018d00d6000803482ff000482d417baa162064366923a82df173420c95430b3105061d185a50dfe000446985cd0d5645aa08dc365029d04661e8827b05ce3d9a05bc6e3016d044e10993be81f3000445b84f50faa1a6c2238a4881d3141408e87412929037683886ab06020b447b3820101870a4c4f782dd0e1503061d4809b27a606ac23794b8816f00041e283ba80d31b8c127406781360aea032d1130571018e00086e325de476438440578b9a1c22012c0012a75008e2a084aa802b000404d82d105ea0c1c2d881ab02fa13b472c847b2aea00bc87d40079b22052a000c001000e0e3c011400780020c2c033806304ee00041c2800712b6018c03382730426015c493802509be01a4032833713c604749fc87a30fe2206c9678a1b016e07d41a580150a320a9a05bc56b25fa2812003c06300ce09cc02b8025000e13ec01240078426137c00a834b03ea0cdc000838500d2019c0329531016e030c2f385b526ae158ca4086530a02001c06040c3816e177a060c90122b224ea003c93720ba21243f694950a4e) (ReplayFast.packedGroup 6 0x157c3758391030e088c0bd80ac830f1bac1c8855f0cf605ee0a2814f1e59050e0228352827f208c11b818d047102b65788be305220872022c045030e17f4056842d0ae204fc4ab895912a62ebc5e38bd303ae05ec5e78373001e091c53d413f815a10b49db86eb0abe15c40228143027e07a431d817f8396182209fc1870bfa157c3768849008a02b421693b70f3e16bc047813f21b219cc56d93eb15a1050e3398ad2815b01140c385fd0abe1bb4424817f015a254c0a18a7b067615c45e9433b8ed61c920a1c045015a2f5c6e18740815b05fc02281870bfa157c37688490ed602b4337857114f2251c3928bd0815b050c02283bd015a18da0a1c17f008a061c2fe855f0dda214c3e488510eb2213c3df88490f3e0cec3378b4114f2252c5e18bd503960a1c08a866308820f5c0ae833502b20b1401e814307610cee02281870bfa157c37688490f3e211c33785af0bfa2d045ea92870676436421394a0867726fc5d0417f8e9a01161da8045085a023c9db817f032e5112022c3b5030e157c2b88045067651c42fe83a90d0602b41b7842728690dbe2d786ed0cde2d6c3a18c48867701142b883b5030e17f42af86ed10921e7c625833b15f21d4c00b8658867726b4a9f85af0abe1bac1d480ad06de0e447964045876a061c2fe855f0dda0cec022853d0ea21d4c2fd85af0a1514f63a9801682cf2c5c9ac8c02808b0cec2b883b50b5e061c2fe86eb07520dbc34180ad07221d143ab855f0dda19bc42380450bf6059ca3f845d1e5a14f481447578e8a16bc2af86ed108e19bc0b380450e8717ec3a147458e8a109c3a3c66f29391d162af86ed0b5e1d1c2fd850b8e86059a19dc3b5030e17f42af86ed10a61f2442487b10f3e142c3a9801701921d04a2c87451659005e19d80168ea7109c63a474f875e4b72285c571076a16bc37583a906de1a0c28580ad0722157c0a28f2c815b0ea4056450b9946075c9ff8c04876b157c1da842d276e15c4285874f0ea619cc83a8af514a60adc560474f8dd615c40f4842d20ea189c1c882131f424564291c1cb0a4518ee7d090750721142e2af83b50dd615c40f487491f420e44118871a876b142c1da863b28e119ee5788677186918ee1da850b030e17f4337857128de19cc46c88db06e62ca21dac1870bfa0ed455c8c4b147228dc2b8837319810ed628583fd030e17f431d855f0dda214c3e488510eb215c43a483d707a60ed42af8145061e056c01d8677119118ee55489ff140230dc1b987568a1719ec375855f030e142c31d83910ae207a433fc7171f4119ee337850a8c770e941158f6b029a19ec3a7866f028a0a0c31d467b84560e9433d866f1ed605340a285710c7707a438b8ef8888317ec33f84410c7519ee2fe86ed10921dac141866f154e27d43928ca08a17142c2af86eb0722524c0f487491f41142e2af83a504563dac0a6850b2a7e0a0c0f487491df1142e0c3822b0eb60e942fe855f0dda211c3fa87a705061d249ff850b021e1d72285c3451302142ca79867b001e302a3aec55f061d1d6e2af8aa9186e0ab460247578ae2328a3a9c67315e11d462af86ed108e1d1c33780458b1201145c6408f8462023a3a7c66f18691d1e3378ca48e8721243cf884721b251fa022d159008a4d0a39cc671297d1a065db867915b914ee521887f0a763eaa334d47128de19bc2af82ad0c4b19cc57346098c4a29d2141c3a519fd00561d4801481f3173407c421f8d720a0a047c21f077a023a2f1c3bd0d01145e018860888471814211451580ee178a19fc5150cd101860308742865b016c93c41df8746077a0d9c31f067d036606c81b285071034742419790fe0cb20c3c7391b86145a0b3c0c928ce19c43378b65084e523209fc6eb0722157c2b886f310a2206c0648b3716762cfc0eb950b167a144c09f8b03085a50da09fcfa10de621443ac8175021e065c0c3828302ba39b47bb813f0286191c79181668e8b0dfc60b47418abe1bcc42387a70cee1d0457c436f86ae0dba308cbd7022319dc56e4045808a1e9c189861102211d0656e8b1b0aa62ba239cc4d90dd60e442af873902663b642bc916729261cf633988bc8e73136437583910abe15c40f48fa129761cce3a4866f0e2f1c5c0e594090ea51c5e54881d7156119460e68ba88c4b075c53b452383ae29aa26ac6372686045452d421f877a087a17fc09705fd04e6291848302721352300c6bd242a106226cc4d90f2a17b226cc517063e0e04373825506f21a1c902855d0ca24e0c26c951f24c906de3439205078e06dc34c45178f5a231c2f6450b988a328c2a98c1286b30e2c1cf86bd0a2e1454012423b83c216ac90f80fd1315030620880c0822304443d381451eba0d640f882cf048a1dfc38b86010a161c7a0bfd34322b2043c1098b030d721892047c12b011e2c0c11d817e8e4b48fc1b9439d86360e72390c4cf09a21c22217c6cd0d9e2f0a056c5af025602b4217841d045607ea38dc42d0c4d1c5616188c884cb130c13247138d9e1b2c5ea4711980e16dc60147059afe415c15a4703a9260d4a2e2c301074a23bc82b822b0b89184e309827289df13bc34686988abf53a4010828b0abd1b6e22e856285db093c9c642af89e60d7c214926105660abc30282ec8db353a417d46a3992250fc55c45fd8d9617f2350c1270462090a2a2c4f30ace)) (q (ReplayFast.packedGroup 6 0x18dc022c041021200ea020c045002e01043398ad729162afa023c0170c6d011600b803b0dd6056c6e1866f02ce2ef200bc03b002e47ac2e79186802f00ec02280170222157c36786ed10a61f24428881b0e924ffc1e983ad150e304c3de90ce802f044404284d9008e157c36780450dda2124410803b074e005c04782310c4641d435d8411068a0544274408f808e05ec04240178abe14440478565002e33043a78c16802f005c20883bd0256023c1d38c75280610840fd82130c3a17e42944111810a011c2af86cf008a1bb442487ed15f204445498143185e045c29684110cee41d46254143808e011457c808507fa08c431384331fdd04460428045008e26b430383fc810b011c2af86cf008a1bb442987c910921ec43cf803b01920c4c19780850ace04441bf951917f90446a8c8b12810b032485e810f15f25464a2d8c2f1896430c7f74047808a00ec0238111010a01040a1822b00120c6447789ef222d050e115800906020af4964855f0d9e1bb442987c90e920f4c1d686e1021a0bb438680970ba616ca088c04700760024180855f0d9e011437688530f9221243d886eb02b6021411582d11c0a061a084c0090221021601d800906024b242af86cf008a1bb4424879f0dd60324a2c82130bda02b2023c55f0d9e011437688490fda1e7c0848a9311ea032409f8c4b010a30bc33a8047184a051c61f40858076002418080450abe1b3c37688490f3e042454988f5019208ac15e80850ed60a0c622874908aa16d40c0815f03b230fc0b18be88213011401d810909b203242b3948b185d042602286eb0076056c62583010012313c084822b05a25092084c6eb019202b41898213067901163678109028601141188627082204fc0c6855f043a19cc338815128a60bac08b8a54843b08c429d86730ce229541568ae0831b04240a180450462189c208813f0d9e06342af86ed109219cc3f68aef0706294a0c6c13f046214ec339957282871bac1c8855f0212050c01d856702661cf476c4143808a00ec375822d00be050a084c0450212417442487ed031a0e9c11890750c46104435d950f0689042602286eb0076056c0c6808f02110636375803b008a056c11182910abe0e447ff86430cce40bc041942f27d210dc24382290069056e116805f02b6050e00480ac808b050c3348143008a05ee8348c74808b157c36786ed10921e7c0a180452a322b2a0a1c03b001205ec26c8111028505ee01d86eb0722002418092c90bda0a2c34e846b0b8d050e18082b30b890446115830111de043415e81a105161c641a240ad86021c12022c041162201042af8045015a19bc55082ad17f502b602093cc808b011411583a500821b1c9e6905d10a61f2433780ad2aae322a056c1d707ae0b9c0564045808a2c44022803b07fa157c36786ed10a61f2433785650c4a11d41d790c7165101162af86cf0dda214c3e488490f3e01049e6866f16d6516485e8213021e4adc1b88c588083159c01dc045008205ec01d8bbf178e116c53d8111046225642ff411182f600ec0208bc7008a2efc22d8a7b17ae19d45db811104560d5201dc0410286063458d803b02f6054433c8c62828705ec01d82310abe13642fe80410dda211c3d3804502861c8c20886268287050c617418d82f600ec118855f09b217f402086ed10a61f2442487b1074a063461b8e0518090636022804102f613642af85fd0dda211c3d3803b031a21243f684ed276d06366178c7f0287154c5fe403b8082050ca55855f02f613642fe86ed108e1fd4022884902862c440a293850a06152426285b50fda3b3442887590076296a0c3cc170cea2fca0bdc041008a03240bd948b177d05ee02080c9008a157c36786ed10921e7ca2c821302f61bac1c885790c4e4cf427d957929ee45cc12c417b808201140a186110192157c36786ed10921e7c3a095191921050e37580450285059ea458b4082b708dc2ff40b385f206fa056c2d118b1010602280b300821c0c056863702a308c41af40ad816602b43388bb2815b157c02280b30082136405687030bfa1bb442487ed02f618da0a1d4930af102b60598045015a3c94a4140ad8ce22ec2020c55f0de621240598045015a2cec5dd811d008244dc5cd40ad808a02b405986eb0af20efc0a1845b0c561b340a185032926157c37988530f92211c3fa88490fda16ac31b869d05ce0f5c0e185f50b6a3a3c2a4843d02a21a9c1ec4143a926520a059c1430166056c09f823106be19cc3388afc82b702cc056905d10921ec4337815b1e4a059a0adc0b30e8d050e37580b3015a417442487b10f3e01142bc9493028654642c5414396164d645fb40b3a0ba050c05988490fda056c0bdc4ed20e9056e367814520ba211c3fa81430a0615242da9385098a21443ac80450abe00ec22d854280771bac2bc83bf0075050e3758045016615e4a498b11021308c41af94528077176c0a28ff703860c3c0ad814f00763d14785810881671bac1c8855f02f502b6a69855f0dda21243f68045015a2e945d380b309b24bf459b40b38abe02b45d38045174a140c5d6933f0622534c37688490fda3b3453a8935016619bc3508baa824f049c12140b3815a534c0228ba5166e02cc5cc40ada9a6157c3768849008a050ca4980ad030e08c483a835f082218f43388c1e830f050ca4983fc815b) (ReplayFast.packedGroup 6 0x1ba405685110d8a0294048803b18e902b604780a5015a509a004c0090755023e012808f05ee1b1433a82a3009202943378c7513861b8c1388c630a2200ee0048643007509c6138905e811f0bdc33a82a3009219bc0648c2515362fcc371808f062e0afa17bc0250cea0bdc3f3866f287e316a17bc66f15350bae08f83350c36434a16fc1151c51023e36285130b86023a151c0170093029402482df18e90126024864b0545022604484711cf50b7e95585ec859b0c2c4e94235839208d2165c30905ee3d5406340f98b5203e210fc4d7043d082e012820a859300946bf42bd8ace1532156c0252385077e34681de80930a8c286905706164efc02482728547029463a429da5ae06b2143d2c72a810a0ea25870884fb28642d58497018d02b605686a284f30b941f5423f9f624b9a11bc07f01061662115c3a3261d029611f822b0c4e0ea411b83010412184c10780a505be21d2115c71b0c4e08dc3718431082208fc2af86232af21ae435d82790d86145c2d29583045509e692a86f284e3214c3e48851103631c46128527153508fe38d823e8077054401d423f904600942af9453288a090c11f86732899011635c804516050286050823a84af07842d583a3059502968b48623044e468c05242478ba63fd211dc1e10b5608ec1dd4243823e3fec9ef86ec847f517452e4237802e189cabc830b05161a74233893084630a84735422b859a0d320d9c6870365089626884cf0e1d008e4a18022841b31dc65c847119990436370853f0ba604320d9c6df22a2507c229864c82a308340614125a9d20aba02ac24f03621a5a012c4d92a1a01547928125004a06e2092c15100ab01540d9812524cd075e17082ec83670094a869448834332a486f8c928263135c384412da8c208948594123949e22cc4c388e913921cdc50f410da83a194a02ac055024a048c02a822b074a0d14180810c824b23bc1458718824701541c085c4824309641bb812280ab0e3402a410d821a068415e4055804a5122025d067220a1c2a012c02504ae04b2012c02502a2009483a812d063e009437182310702433402a8237240e012c098802901f60de4090826300e20b72090c6d904f1012e3638055024a14bc35f81b70599009626c812d03ae31d4121823f0ad604b411f8c75063e075c02581b307720e9c09092070b62534401284f308361134a8441b3847e31d409681d70dd20c7c02586c70c8614ac0d986fd0c1a4ba427982c8847f31d409681d7047e090e4328544847f31d41a988b7235a5144186824e846f1b8c1e4825106e904a6958812883af012c1c0801680d301a411b81d7156908de0348a94845f13cc21387b884530714139422180623a120b3c167166508763378cce83f7005ca2441b79406279a0c6c8e904fa261a0c3c017037104b6025801680d307340e58c46809701a4025838b073e3c741b6818680970e2c09686e12a1a07ec02541878616453c277829280970e2c096839f0dbe012c78e81870d3d04b61c5804b044208bc78e950d073e06340db812d0af106de0c6838b2a1a06dc0fdc5e30af106de0c6950d0af20e2c1cf8f1d0096061c1ac841d036e0d0419f800f0d761a7c227846d29f6103a0dbc39f0d8e4c7a0c6c38b073e3c74193804b0456088411782310d8e07ec01a823f0bba1474a08818d214e0c240db83ee83f70e2c1cf8f1d064e00c4226851b0292158c0c687072a3d061e0388269030e0a4c1f341d9a992427413b41678ce6333a025c38b073e1b1c31983471d6e3c7435b86bb0642059c025830b087e09c41bb86870af906361a784510bae158a0c3d08907dd05fe2fd954e82f738bc78d82991e4105be1f7833707cd056e0ad9268825b08fc096416b85be0a320b3c38b061609e20add2ab0869051e2a0902a825b04b41a040f989ea03e42fa41438dc6167c2e6805707ee135c241816f027f00c40b6412b8dc6015a094c54724c611f40b58034824f1b8c386412385c61c2a08bd15717390306967936b021e0302088c08100fa20c415c4109915207146fb80c6815b3164a1f941a811f180435f40858b6e127a023c66f2941011609481230599010635a870c8077071415a40178abe005c0208baf0de6214c3e4803b0dd601140238add011e29ec0e583d705ce021411880ad232e1a02056cbaf14f6072c0f482a31f05023e0228017008225643038085802e010402286eb0076011c5d1822305222b742af86f310921e7c1c880c91ffe0a748ab4047801208b402f813f0159011600b804117ae18dc00b8041175e254c4ab803b0012011453d80470d8e13645ed86cb06e62f4c83194ac808f010400b8baf0abe072c18086f310a21d64375839101920454872815d042601ac13c40458602005c020804504560b44a564045802e0104064948b1b862efa020c041008a011c04280170e71021627a88b70802465c4029173061a135c0634047a926011600b8045010a1ce40a88045008d021600b804103d2157c37583911f4218240bf8650808b157c379801700820114042813f052a157c428885310361f243378733128e252c5e88a790bc20a1c2f381c109560f5a042c13f27a1011601d8009002e01042af86eb0de621243cf8045072207a4056805f0cde19fa022c213045a19bc53c94b11681010600b8041008a021411886230d764acc0934085802e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f41af84f3181e00541758a84802b1fb43cf8015215a043c20890d2817b2fbc05280bc828305040a180b4828f25d480985ed1821050e2ba8c1500c600945a694bb0e36304410986cb06d905060128b4d12ea05046078045064505062ba8c15004a2d34031867715ca043c37981151092214c54288210f9207e460885f90cea04fc1c98bee827f187433a8411291a2fba098cae50ce6304a097c24307b104ae33b8ae481a315d42b783d928da300202bc3010749010e3fd8c148047173490280230639010606880428047010409585cd0dc6234c2cf802307ae135c2cc859503161abc98740238082008c0f280ed232e050a020c0230b9a010436b82e88083008c00b85cd0b3e009402e8041025e445c02b81310d6a165444383cb05c20e441fa83ae825f04bc0204131804a008c00b85cd0b3e445c02b86b50d56165420c888724e649bc1bb928f079603141c881e501664de40a383ff163904be011912a8083234c2e6859f0e1a1c3c02086b50d1a1a3c2ca8419037a05b401891970905010607685cd0b3e1c3438786b505b2165426b804081670624059404191a617340be82f100821062011c8d30b9a04bc011828503c656340634023804613fc9e440238ae204bc01183d50b9a4eac9e491eb077d04be01185cd0b3e031405d81312792132c27584d1025e0fda098c0bb018a17342cf81e107ee135c098870f0d560d42011c5cd11a6167c1d0858d0356050412d82812432165409f84cb09ae134c23f816d27921c3c017801b07be163c1f091a30876157c011413f8282234c09f82818b3e0ae4845413f8b3e17340d5825b0b2a04fc241425b8a4205b20d5c3a10b9a167c20c85990506147c83284ae83471fe4a79419b86423d520b3c6d502cd00b6016819b0639028e05184c109924122051d04709864132044c361029900b6016819b09f615dc7fb91ad0ae251440d580250502524c09980a30346096ca40826707224b4c1b980890679096e2af8ed883470094222402da35a0b9ca2882d909ba3a340cd8571004a06ac24288270b9e093c1e1857700fe0064014802d00fa04d41fe91ef0346096c1098267120a0dbc7ec41fb9f660f3c81e41ab89ea10a49f2856b03560d7a0cdc3790be216340cd81fb0852073a0fdc383067a17cc34e837905520824185857703f50e0e2f9869d0be217ac1bc88b7046e099c010808300fa01fc81a9031205e3ddc1c1857f1379022601088e91166293c4e48089143d0de62bb837887fb093c45b80a50f510de68d68627060210a41b9944886df000c76c8eb91da60dbc768427d851614ca097c70901421ad413e404d809a03f40c7812e84d315740e9869a83571a7413486212a1210241bc40c18a0a0302033c5b10752026c0d5806687db117425643d987b22c3c64693a90ce2118c62b43d98ce632321ebc1bd0b9a015c172870c879346fc32340d9908203643c943bd89ba031a169c4b505f50aae169828d85560a32021c49909c2010a1d7c55f1fb10b4668486fe835706ac13d93fc843b08b4052417185a2131c7b341678a0a047c8c9405d9836087402e8c51004a2e540b3817117ba0ebc08c83bc82e30f2410e411982e2043c846879d0f3e1ebc3e18119239d05c62d8809b075226940d581c302e10f263718167004a2e5402e8c512926370c662838119290ef61e48c7a80bb306c02e821d82ce208c10e405d877a0874525805d008a325202ec21d0d8601741158cbc830b045447a81cd0309087610e8cca879319c466743bd804a2e520a3d037028e3cba1ddd2b705f21e32188c4bb0982414215cc5cd0b521abc37d86ab0b2e015c38682e50622086c04b93ad279203b415c43b9804a03221dac5930f810ec626780c6874f14d4abd43a58d3a1194313439f8b6a049a1c7c01d13210e3674682f286370c6c5a9438b8dd6018c0478390870740bc2478e6c864f0c9c5674381823a4e941b142eb8fda1e7c1754345868a208a067c115019d0d1617e822d06890ca61c7815a8407080c1944339a8522554a5941f985f21b9c0fc80250c1e17b40cc88a918e907e617c85af03f21ae421384b106722c0a0fcc4270d8a09540fc86bd0a260e048db41f98b5e12c436281f90d7d0e068c291a486f312cc236437781720f2a1bad2e709010dce1af80a486df18d47cb4049aa6201221b6d13b06690d6626e865686ab00bc00d823c831b0634527434f804201f4040900d1cf20a6c7e3434d8ce2331a022c42d008a18821a3c5a328010d1616880a486831b04838433d8dc616f2157c4f308520d7c835950908a20aba19dc55d06160f147fa83ed0d3906168548184866f2af408f8c96864f2c5408f8a5e864b0ea4a784321897217647fa41f9aa5607e218fc5030da2288a0bbc17722dd014e029823c863316c4239431789fe025423c43118b52560c32d80c6861f0204409424d805e0c94126956e85f3023c00b40998b62026421542f7840a00d216fc5d52b1507aea0290fa826307ac09842a3818e074ca70425781f65412047d531011d028612b80a121f5023e05689490516023a138c66f216902b63078c74811f3d54278403b804a0294047803b16ca02b401d80a5011e018c54c82df17e102b601d80a5011e2a645b285c1176900ee01280a5011e19c41518c170076018ca138ca715720c54366811521cd00ee0128049002e) (ReplayFast.packedGroup 6 0x247c4e841a381be027403b8075111223e448f898c8303037c03b80750302009443c82b9111d067628481cb058106060e58180832723e49ca896081cf039c011801502021b5c0c980e7013a258491f876b06c5064e07380df1105039e06f80e70326009443c93950f62008c45081010dae0d8a0c9c193004a008c02f83090046009408a805e8327039c080807700f248fc3b487af07360eb40c94195804a240a0c9d23f0ee2207c12593aa81cf15ec06f809d00ee0a04444802501ce23e2080c0df116202744d882a9145e48fc3b487af0346261206fc0df130a027406f89b1004a24a408088e700ee01e49ca8309217e1ec408782130f860dc44e386711499040616680df813a040406f41738942495a06fc17300e61b5c0ca94dd032606749d594612b4e012c06f837705e1037e03980c700ee01e43208f69037e037c1b2877a833b064c0ca81730dae1b0403b807903d6067485982db004a08fc320807329de025412742db87123da20cec19302e606540f5864129ba1b5c01286c100e606742e994df25d2420404a84a31f6106760c98173032a07ac320800d0e0e537436b80730bb2169416d8863012a067216dc40b0d8201dc03c86bf05b60d747b442db80f201dc7b882db1ebe18bc2c488870c723db20f5c6d70095064e36b8173009606540c994dd05be164c0f542df80ea01e49d595a707960e2472d419582e61b5c03b807b00f206540258f6e832b05cc16f81938d82064c0ca86fe85bf1b5c03d807500f2012c730417380f601d403c82df064a0b841748e610a2a569c0b942e9a9ba0c9416f86c105d2190436b834124f60dd2174c2e1064a4f9ca3042e1864a0b7c1a084850dae01ec03a80791cc2145487d802f01850b7e1d486c1261e009404d82df1b860ba4170867513750b8603b807b05c248e2174c67513690b86170867511f90b8640487b7272a19d44b342df804a01dc03d82df12ee284448c93950f6a370c403923913b50b7e16f809b044e1b5c03b807b00f2537c0618f6e85bf06541d4925a82030b7c1d4810085bf027401285730ada0b7c170890285bf0b7c01687e712310b7e08e8309117e00b416f42e1931a27344b593950f661eac2a987fb12790b7e08e8677061225da04ec09d0aee0274154c2a9005a28fa0d1d39505bd027604e82e10346287401289290572279401282e1013a068c50e892903aa22c406789848347009418281a3063a0c7c2ba856f05d10c7e40487b7272a15d44b5431d8aea240a0d1c2b900f615bc99b8909034623b2182c90f060a27ac2b489d1023a25c4184ca2727290c1648783050aea2742182d2c512e10bae9ca897085d301dc03d923920aa2732170c09d145e282c2b789f10a1201dc03d80250b0e010c40487b7272a005215cc11d12f5027615c82e1004a01dc03a809d0086005445093950f6a1dbc48f857507b1027603a809d110623cc99b8185125d027604e807705d20d1ca338a5b01cf4e543da876f01cd0ba61948c74813b0ba41a383052b5a2524113833906f627bc04e85b885d30ba4439867311550ba699b807505d219cc064818512ad0ba699b8075116a061445d42e1874653c215cc2b911621694526866f0cc228fa15cc2b905bf009449442b98572239c166c67314990ae615c82c713c90ae603b8075123e1da43d7939513090aa63378a4c85032664011899e847b0414ab2415b82b60a0415482df057200ac00c8f55047a0b3216fd0ef08ce3f3215cc30b0d2e0a0418582a90d121a2c34e80eb018d0aa6140830b083e0a167aa85ec85030a0434f820782b60c2c1e2820706750a061858e4c84bf04140a4425b8f1a3aa211cc5d309ee235210ec6052aed081e010807d010201fc12f89431181021e2c08387010e06da0fcc3090d21079668186fe811353f404486be813b03940279443013a12a4a0041e3820a1b920e3c66f195506f66e183a10ae207a20d5d22b20f9067612780c70e160b5c34d418b8dae104a0bec417063d02ce059818907c905de0bb950a82db00941c841478c861574063414380c61bca0a0cfcd07da399a09fc2532179002e072800a8113041404441318b460b7a084c3a9021104a62d181288257047c28281630fca071c49540e7822a52a206dc22d08c60292068c5fb063d0306ad68949044e4aac1d0823901a203042c640d1860a38f495589492b5a134414940c180360c141d085bf033a0fca05ec4950029017e05e804380be0ca402140b58fda2004060405f81924f1405a8b8700be010a05ac55f0169015e1168056816b2d6402180bd016a0d042ba852303d2034205acb63017a18a406d86750169036e3fd80bc81a30f6409982071d6902f60218b8b017a2d8c33a821d170902f602180bd27e24e9a05ec7e7024a2e1205acb850ade2dcc02182270dae0a5459f8121029e0514789822d276e3c0c23484651b52036c7a240438b062b2200ac0b5002a00945a68b9f0086034460a404386e608b40984015826200545f38043181e4cdc1a28c14808700545f3812b060a0acc0734015808605041ec8025169a018c05e8c0f0cee051c572884910421e7c00a82eb04262a1419786a5027d02f60a193e50179050e098806318221b2c37788490f3e20840a083d9004a2d3400a8213066a0cbc08f86a5150a04fc60793f1017b2fbc3388c12802b00945a6814107b2)) (q (ReplayFast.packedGroup 6 0x16d40c08031098a02c405986931e3d02ce14a80b28163117c018c4bb0062157c7a24031852a131425d85b5017a00c481380b10236049c0a740b1a96e12ec2628d6b0b6a02c490e821f04be5592058c365024d00c605e84c1097602ac058855908ba00c48169021080a221c01f8dcd0c520ebc0368727222a09143be81f11ffa15847df403188ba156426084bb015602c425a80310c52191431f864901ce35b48218fe7011200fc1a48d7300d9039e25a84bb098200c42278559119a16d47428107029502f626084c50976132425a85b501cd001e26084c50976132425a85b5000e02f47a380e7a0660fe482580310ab210144668e850d6a1ae4a7e83670c9d02f600380bd079a131426480ab0162449422f846520563ecc820803f00da1c9c88a8193228e07ec80d80e704c23f940ca834926b6099c7e4419586ae15bc0b64193898a132407d80e782ae3b7205ec007098a1324035c45f1e7d001e26285b5017a001c03580e708be3c7a073c0e70303117c25f40e7852a117c059c0b31e2e15840068eff054238b2059c29505320a5c71681011dfd01ae00380bd00d6130426280e702e602cc22f901081670a540598561213a09ba0b9c45f204902ce059845f0c3d02ce04183cd224a03948ea845f01663e6a080c04f02e5039e00380bd079a130426285b5224a040422f80e702f70a548528f911f5a3e4c14c92d30942392a073c45f052a42940bd92d3043e12840af921d26f60d240598ff31cd20f24073417b879a405c05982e523c904060bd845f079a44942628d2d0202056e0ad9564820304040c040b3879e02cc81c417b88be0f3408084c1098a05ec80b83cf207105ee1e68101098a02cc6a8817b2aca06061cf81810dea05b20bdcd5102b7041408540b3879e02ca080c365029e451c8dd823c81670a54059800d1ce102ce14a82a105323f042b09002800f02f426084c5097602c425a85b50202001c0ad9027296e35ac80c817b0aa2156c05981930d7d02ce1e68295214a087c805937b053240ec73b83cf01663eba0adc83302b5064e1b0825e82b700c48164007815602c40ad90451ada1564322863f000d056e041829502b6409c80c817b0326429410f840d0c16402c081803505320a5c73b804f1f89064e6b581e3021505ee6b588cd043e053c700814a82b718a41e6806b0ab21924322863f08ba056c01f806d0e4e1cbc88a881102f609dc0c0d1bb011105ee1a482491fda018c32e415b9aca001a080c3cd052a3c847948f411e72040431486491e1e056c88a8727244a117479a415b848a1df40f88f1b0ac23c02080cf451a323c8414a845d110e3cd42b785570a9e48940b6872f00c6204432f860f0c323c042b082ad009e05ea05ec4c1097612d434980bd1e82020c17d40bd852a1a4c03584c1098a12ec05580b1017a409c8168559080a221c22e8dcd0c5240841d7803f00da1c9c88a82450efa07bc0ec8ffc817b1a4c1308267017a15642af81008063156444384591ada00c420391f68203233425d80ab0b6a0c446b78fed1f96221c10f86290c8a02241a481f6817b0b6414a8693098a12ec25a834f1f8a031c0718e77053602f480540e79faa3c7c7b980df86ce487205ec0b9051d029e3c68063077502762ea81b0812f02f402f407b8e1e029c2fa4079a9e2112203bc023198501d601683da80e713fc04b81aa80cf043c0334069826607a4034825a8017027400583cd002e01cc03b8079004a039c42488530f6220ac3e480750b12037c1d6810100f619f433883d10736259c173826881bf01d42c480e7109220ac3d88025013a002c1e680170202152c03dc07b00f2064a03ac0730bd9002e04e81810016157c03a815b27de252a03ac09d0302037c04785550329002e2af80df21de027406d819d248e01d403c800b160a1584731400b81be491c87784d10446027406d800b00f601e421184870522403a0cec09d00f601d42af80a50c4e12740288e7a832b404c2c4400b8016056e01280df070a056a005c0df032a1b0c115809d00f601d403c80db21de088c2af82911cc6002c8074195813a037c047818120ba252a0c0c0df030221243d88025032a1ec43378100832b4e6c48c4181804a21243d88181105601ec03c938f0aaa19f40808589032717ec33641818f621e7c03b8079004a06049ca839d11d90606012809d00f601e4479892f28b2084c31390ef0516157c052820f093a403a080c0c9272a25fa06fc0e701be2122073c09d0abe1bca06fc7b1004a064a04ec10101be01ec0738025030206542b4809d1136228443c88950346415204ec101032a15a40c0802501ce02740df819d1416266491f87690f5e0baa0cec09d030204040ca856900ee01d40ce899f132616dc28481cd246506760c08101032a15a403b807b00ea07ac0ce89f083d701dc03d923f03a21da43b790b10f8e0fec2c241bf80ee01ec03a890f11f2017c48481d10a120b020cac181004a039c06f809d00ee01ec03a81bf121e23e443c805f032a14140e882c0837f060408086d701ce02740df81eb13a20f64067896a83d750545058381133106fe07380df00ee01ec44d888f2472068e40487b7272a220a0c0c1010ae6040403b807b03021da485887af034648e42c385090ada27320d1c02501ce0bac4874181804a039c06f807700ea068c0c0889b121e) (ReplayFast.packedGroup 6 0x147c26b870d0906428c14940df9fea015c01284d528cd015e1b9805700461bac2bc82470ba6146406f82af1f321b84969823908be43ba06fc6e10d86009431086bf04061b6a05ec2470219015e06d80bc808700942b7802d00ae031487a86d701be0a2c0a080f1099a3a3402180c7009e26541db88fa82031b4429840b1a2ae0cd40d28671016103060608209060208b48b482c881eb014404340e981d203d463040e9838e329423180e9163103d63388caa81d319cc65540d981b6021c00b404fa8f2013c9d7822d1859013e0278c31275e0dcc616404f985e4ebc6168057099a517a021d4530dae010c01280c9070204741db8ca3027e03640274043804a03a407a804281d30a2c01280870dae037ca17831301d2036474681ed018e01f401081792a9a222c48294871dbe124c00140e9862603a4109862708225402074c31301d2007a07ac6d701be0a2c07a838128a619cc467853281eb0094266944481e30024062802d099a021c01294450dae1ce45d78bd307022efa004c087002e01740048adf0ce62f7a004c025010e005c11186c301ea03c420886270c4208cc10985f70202040ca2c879d020a51fc282944900122c9a082c4110c4e084ca2c879d0c4217dc11980f5044619cc0128087002e1b0ca3f86790a0a31f465f80098252002485d4103804a51da080c0f501e2104431085f70c4e084c0128087002e51dc369831328b21e74080867328fe140c58e4101995a140c38f40f5818a021c00b949681e31b4c043801701e20c4c08080d10ce6314c6568c1d0a0603d484b40d1963a034459a410181e20c4c3698087002e1d2c0808b3502fe2c9a080c087002e03c43a586d30ce6314c60e8cbf0a0a4dac07ac27f0fd61fcc3e187af0f4a0dfca2c40f1804a021c00b947681cf037c063824f0d2e0b5c38540878ff600b404380c50af10366043874a818b159c06c81b7018a1a5c71e824e818b0314016842501be52ec216871b0b3a542434980f10e161c2416b83b1258e176206fc68d080647ea06cc0bd004a03fc0cb83aa818b1b5c05e86e3002e1acc95c9448817b10b40ea80bd0b42003c289850727d2049409c40bd817a021c252838c817b491c34680bd02c20f5205ec0bd005a0f0205ec6b30c4102ce06283c70d1e53fa058cbeb048629fa057c8d111ad02ae1168b150cf23172052c22d292d002e00580d880c3002c03040a380160cb2046c00b226501ae2258433276e065c2a24031823e094c199401f8062007c03586dc8113051c18685c880d71b5c37b86d70aee15d4012804f0cde30ec5be8caf0702320a027c02500d6032200fc04f00ae007c35986d724c2512200fc057291e0094266801f288901ae6598c3f0702321a00fc575099a3154016856f003601ac1b1801f002901ae61992c517c9015634782f50d2d014611386e301860822027c0c1005a00e601c84a5010e066a01cd4e902c20152018c031009e00942af805120d6029410980c1006e1bcc424879f00725112028c031009e049406081b70062491c0188161049d013ea988037011e014201bc385040d00c60188025006e11845b04037806e0afc0278213014a01466348671196d013e18a855f27b500c6012804f00621f9c5be40318abe00c42b391b70ae2014461d8c07193632bc82f806b10a60b9c3e494e280a303fc8db822f0abe19dc0288be515e60ac403540518ae219dc07f91b7045e157c028806b05622c92035d42d090e38a4087833e80a30be43718677002a2b8c06e848b150500c602880310cee3c94586943f14b100c60188c8280a30374a918b210ce632da027c1250b624984279849129d24fb201cd459022d00de605867117d900d605c80bb03e900c6a1f8aac803f1b5c1c092c51931006e08e93a4801b003414d82a11a89003669c82991a75001e003803100d6028c34984c50b6a12d4260801b08be007c00686b506d6156c90e82210299003626285b50982006c22f8295003e419c006804f006a0b8c06f8367043e02242a89565020a082c0b44035898a130400d845f003e0a54833800d009e00d401b815b011100de700810a806b13142da84c10036117c14a9067001a12344aa80ab043e48741a48037006a0f247f940379cbe39cc01f91c0806b16d426284c10036087c08192d30912103435c845f052a419c006804f12aa020c055803905420a647dd9007069608149128ec7006a1ca40ab80370e6a05ec04680ef02ea079a01bc037098a16d4260801b08be007c10f921d0692233414a9067001a013c2f985650bde05ec0288191076501462628295001a01440ba921880a3055c7678ec700061cec75f404f99e6351c14c8d50803f0a54808801f0ac200341188fbc803f404414a8ff90c3e0a5c0808fbc803705cc22f9017003e00a400d80f5020a041c0818f7b009e0dac2ad814e809f35a414a86bf214a402414c8e7501ca014405791d5207e05d481c91dd0ec21cac912401f88be405c00f814b08be405c6b482950aa2156c058900905320a5c73a8fc300fa013c17b40b18ab6154422f8d690cc900cea828132803f00cc22f8295016615442ad80b1003e35a414a8299052e39d47e18051043a0ab2059c033228e40e4466814d1ef60d241b38fdf0f0202c60b5900881471a5c26280310b6a028c04182d28147117c051406b80621314264806b0062))) (q (q (ReplayFast.packedGroup 6 0x54c463e405f8072009c37b404f807200d487a8c968073017c0128039009e00d464b8aa307b20744099916703d20d0a02fc025019200e402783d9004e2efc8b38369217900e601c80250192009c02f86170c2a4d5202fc02500be032201cc0250192009c01c805f95660e045494039804a032408f8749026607a475a4035806a017c012866f2916032201ac05f006a139c0088039009e0f642af80270915017e2af8035004a011c02f8aa100ca2daa02fc047004a00d402f948b14d9017e01c8035008e009ca1f805e80cb004401c8027025e50fc245804e80bf0044012855f00be29b42458b5a806b019401a4073838a0ea4aa382dc809315741d4804880cb0094032808728ce522c5884065804a00e400883a929ae1bac2c085788093051c32183070126019408440478022036201cc039006a011c2ae802723fa00b40118025075204440fa4047808e22dc0db40478aba009c8fe802d007209040638c7500460c5a01cc039005a2c44016803914b600d40168063004a00e41219466807300d4012802d008e22dc01c4047806a157401391fd005a008c01280c700e600e6a0c803b0426050c424879f00c602c2013c6d70dc600d436f805d009200dc01380230dc2327c01c86c90d56011c03d808f20c6033408f8095232609c204acbd91952059c65c408f8dae1b8c01a8049037101ee01a80252745011e01386e3006a011a024c02d004d011e36b80748073009c01686d700724fd2013c02700731b8c01ac011002d009e01a80270d6a168cac1813104f9009e01386d70dc62ee433a8bd90d664ed4a2440278dae009c3598c5d0cea324c0558622804f00e41db802680731b8436b8c650ce232b201ac0270dae1b7c02e86e30dc21b243598c9f006a00e46408bc90626011c51185fb1959011e6328411082e18846544039806a1b5c371803929962ee201cc0350072183c36b83da80731b5c3598039192602943114039803e00e401385b725fd00e601a86d7069a31ca01bc5f90bf6333201ac0350dae3c940dc40358d664982013c6d7004a2dc43708b790dc62d1436f805d0d921acc01a8b910c42032420885fb0636009a01ac0250dae54d436b80250d664ed49d140118022036c008802d008e00e4008c01118ea011c01b80350022015c02484a50166074c127869480af0e8c0ee90a3012a4b5c9b84011802200d4024808f006e011c012809b012e015c1e3872100f607749478293033208d203dc721078e01ec063809d0d09015e2af84df004a089438685b50bb2159c98e8056812f00dc0248035004a157c36486ed108e1fd43d388490dc2004426f808f0746011c04b821305fa0c3c05083ad044a1a4412794fe814302845e8801508ee3282050c7b121361c4405095af239d025e37688470fea21243cf809721361c448ab80a196822df4a798b74813b0f1c39091132a8a0a4a04dc01109be01240478035006e16c46e1809b0abe011c379884910a2206c05085e703860272050ccaf016a0f6202bc05f195e31b4660845707b1004602b8037009200440ee83a305fa0f9c44e80a08023015c01b82fd0021015e02b8049006e07740578f55052502be01b805703ba02fc0504057806e01ec02b80bb0143093c9dc409d87460a744c5407b874601fc03e92b50351015e01b83a3054a0a4c1f7809301e609ac3424035806e0e8c0238a1903c2015c01a93930ba20a941cc83ea806b00dc02b8a19008e17a401a807b0e420aea03dc0370b560e8c9e34057806e011c02b807b0476028407293930e0e1a5203dc1e10b56286421c80df0ba201ea02bc03703c2011c02b809d0e1e174406f409d94320f1c10d823b272602542dd405783c20e8c04e8a1904364e4c2e8870703f2031a024c14310a2206c7fa85b5006e0f141d1864b070a02dc1f481b5015e070c2f04037806e0094023810701e2157c00f808f0e26040c02480250426159c02b4103811e1bac1dd86ed10921e7c3f6940f0209015e2af86ed012e21243cf8801020629b402b8b4e820f03c42af8047003e009401b808f0e2654c401d82130ae2023c37583bb0dda21243cf87ed066a04169678b6a81e31eb41e28284813b0b6413c40578cd62dd2023c02500ae011c0788105258e0b1c04e81070e021a3c23d85910075041e0238105258e027434b4105808e174c01183528207455c8ac8ba081e30e8c01280f1016e011c2ea82cb020a077414981c3011e015c2e9855f085e1bb4428881b10921e7c2d281df0e161ad435590bb020e043ca078102820f16d401180250d32137c29285e500be006c1ec4105804a0e8c07880b7008e17541658011078e1c1c31640f18b4a0a1a06fc3a300220fa46e581b0808f037c0838ff5011e015c082804702be042c74b80f0808f041406f810700ae3fd4047855f021a1aac1158046821b041406f81070abe3fd404780570e1a1c24085868d1d2e16941d6808f00ae0a4c0ee809311fe043c4958ba10d9e0c4c37788490f3e044c199410b8abe011e01d82131e56011c5eb41078b46422c11b8106820b037c7fa808f00ae009448d81050b46422c083c6af0d5604c42cb870d0e120a4c181878b02e24eb2082cff5011e015c081c025284d037e02b8c751fea009402b80df20da04c42d283a3094a157ca338637278e4d2c15d810f03ba02540d640f18b4a165c14185990d6a) (ReplayFast.packedGroup 6 0x84c17f4053804a2e4418a8015003e3fd4902929f17b201741d686d30bf6143c3d9882d0ace141464940158c861b84012802b0a32174c1239205002a4abc0039296806700cc0128b91062a3062019cca90da2142401b857b198620b435491ff100620643f8846f041a000464981a1212e05dc2f085df08222aec0e184df24620c62015c0330055013655d804d00a6306400f85a7022a42340b1959b0f3a1e8c0e587af0ede31349228183053e003c59740538bb601da026c5db00ee007c60c8c930fc62aea020c5a9001d00fe06381c92a2500f68ab908d0426019a003c007047d00be00381508057001c9874015800e1e12007c007211500062ba80012a420af2000c571032e16b4213802b0a6e1404007801f0002159c017801105f210bc3788849108e214440087a7103600540428c3518060f8c5e14015802a3104650855317a100be2d6802f00670ea40dc402f800e1bfa015c22f033e03fa007d521001d00765c88bd9198632a415b8aba801f08bc2898025084e003c026922f0ace221c00e92c70b5a11b4038828b054500762898427001e16b425092e30b3500062d684270962159c27991b7003a003c000909300dd0076012801d071e3c94035822f004a151438e94a500a60954139401d800e109c27985670b5a12c404c91b7045e00040cf86fe8003001c00785370002424c35a86bd049a11b48c29398802f33fc0de80f8801b208c062400b8692005a003c00708d60102003c00b000e00bc38386968017003403d86f924c600bc34e84fd05661bec03d800b0d861b0436286c7006a0bb496482730332048a006c02f0d3a017c03f84fd049d002e362804109f613cc003802f0d861aac37d86c10d8e002c01a802b1c6e17b4090905700ba00740ff82b524ae003456f8b1516122cbc5678313082e0342015c00b008213ec27e80070d5a1aac2e981b3024200ac0eb84f08017010412884f3000e00bc37c86fb0d821b14363803500ca02242e992c92a82048a003c00b00b2010401786c10d8a13f422f84650d2e001c6a98d6701aa4894397879b00664dbc1df4033805e354c0198d61058a21041778d33079a4492003c02f0d2e119422f84f309f613f436086c5077e14e49b7813b0066001c6a78d511a9a00fc1f884c50382110c3e987db0ebe1cc403680d3007a34940f382a7013e05d40c48d451a0234741ca80f702c9001e00384c500b635748eb91272449016e26280d503820b14030400781aa016c6b18d5f244a0704162872b0936001c046405f805e1a5a019c36525464752005c0590082017c6ac80331a4e13f40178d4b00b6117c34b8d5b1aae008426291d500163552019c041224a13ec017860301de1bec37c86c50d8e079caa080330d2d017e02f807b8082019636086c5077d017e020845f26dd01662af8ce4808300bc34e400d805e00346788ced052e33ba01ec02f01aa032c6784033805e1bec0b7402f806600bc0108d5a806700bc04086fb004201f436186c104c209b41338d4319ca352467a8d3f2586063414d83c911ba0d2417c402f80be1be436186c10d8a1b1c049806504c2099c1368033005e04cc0538cfb19fa33e4669803d01a60554036807b0e4e046c2bc91151a0a4e041678349094e471c683845f0be900be049806504da017c37c86c10d8a1b1c0ba802f19ae022c4668cd500b203f40c78579074e33440e785db09f633742368ce30bea010483b84b719c1022e032826d04c200bc66c80930066017c37c86ad0d561bec36086c50d8e2bec0d493fb011e038c66a857909f617d4045864f06b20b64063408b8d861b0436391ef19be18d402e80e900c60e2c0a28bd4805f024c032826d0066099c130805f0df21bec36086c50d8e022c68f8d21012a023c6868579012e54140d4802f0136035c27d8d30813700f40f886c1209e1c9c88a81bb1a520f740b6834923820aac691409780be1b0436285790d8e4fec37c80fd031e0e9c67581cf1a5618643e78d2f076a13ec2fa40958df21bec67c81a702a62334686408b8126017c37c86fb02aa055c04581a7119a33da045c09300ca0554069817504ce098402f86c10d8a1b1c0478d0f0af200f482785db0e521cb439a8773012a03f40c7813519d20074045829511c2532468940959a22034c0ba86f90d561ac437d86c10d8a1b1ca8281a91a1600bc0d781db079a05b41a4837d23820b5c1468d12811f1be437d86c50d8e233412b403380be1be437d86c50d8e34d4672808f02ae346c16888cd01f600ca049c0ed0d56039a047c15504da339202fc30b0d861b0402f8301030d01ee36186c10d8a1b1c68d80a719ed017e02f86f90df61b14363825504220bec00c802900423a9caa0813705a1017e02f826d00cb157c6ad405f80be0c2c360807b00ca0174047821304ea46ec1868146811f0c04047809304ce34dc31a86311a7a350426d82fa81271be436186fb0d8a1b1c13a8cdb075e0d5431a92831aae22440f2408f9a7e099c6ad407b8d8a00d2032c3010d861b043638021112e265c69f405f84c2098c16a86f90df61b143638cdb00be096400e802f026a07940a484e280bf09841868d5b0042051a027c66f0771006e01280c9006a017c19b8abd198e013c01c801b039a1d540ac815d00ca085c10a8219166a192c5ef8313030a04f42e580cb082a028a032d355082e)) (q (ReplayFast.packedGroup 5 0x3b24001829b03e60992007d5210bda003c00e402b8aee00b400080058cde0012007c67100010016002800e80470014193401d800a272200dc00514bd005e0028b14802b00145754013800a2b7a008c0051639002e0028ace800f0014a244001800a3074002802501920c540058011198e00046298abd022a033c198801f0f461dbc40d94a902be001c0098ff4800f00140088cc700162af401280c917be0adc65686e11f32174c957929509ae001c2414011805a0014007800118a6002c0dc83db0022010400d4011800a06e422383da801b00140dc4001800a0004006802d198d00360028c1d004a03240058abd03a2003464b8337004e56843b180a90f3e007c65687c30ba653341e9400d8002002c0064001800a003ca3a8005183a00046638011000a008c00f80250192002c55e8015192d0046002801700e90006002800b001e0f342ed8039000a00041ed400b800a00940648a4f183a0c540088c53003a03d4005800f075a19dc3d68b3500ba03746e18049006e31f464b817d195900760028011149e007406085ed00110076002800f0cee2cd406e83da80230014008801d1b86325a008c0050022512200ec005002200940648c1d062a4b34a36801f017a32b2008c00520d603740dc400b800a0094064800b023201441ed400b800a021c0dc4005808e00d40008c750abe524c017801103d200ac00e803b045a1c5c180800b052a3e847ca825d04d63e3c6e282c30e2a0354002402f806a370c0178035000231d2017c035000206dc0228034805719d4015802f0e7d00ae0278315006200bc01a802b27b6084c6e1803a8063018c17c402f80560004017804f05f2050c42487b10f3e00f433780310caa04745fe403180560d6c017c02b292654c4000804f065604cc17c806303d219bc8b387491d6900ae056801d800200d2007c01d0dc600945c8802b157604540078c4d005e330c60c8369211900be0128b910056013200ec025172200ac017804d003900be007816d004a00ac01783ad23d6159c034402f804a2e440158abb17b223d43cf87c3001e2074626402b983200945c883150056007c9668c93005e00040fe402f804a2e4418a802b003e4b346e18c92802b009c095400f8372192c5ec8025172230640078a41199a005465485ed00ba17ec0188c93004e0404017879d286500c665485a10b4e007c66185b7006500be286827b277e0c54061802f05121404a8b87b3072e0eb42df870b0e1a03841de401594821b8432182f30172005460c803100ae07f40399113021100c60128b911576005400f8a4105e60c540b180530b9e19cc59783a10ace003c64985b30062) (q (ReplayFast.packedGroup 3 0x1e00180090086001c63a40098b46000c36b84bd28c613cc34788c50a65001e79283012846000c27e800700f2000c02a86d7004a0ea4015942309fa0e840f6856f097a010c06380911115001e00186d7097a45a402580c30402508c040803f01d608a2001c001004a004400186730015000e0088003094a19cc0068007002a004c062924721de41ac013868d09f2003c15d40038022000c004800c80230304002400f802e009c012802300364f7409580110ba6007a001c6870d2e000c0078e6705f6098427240038d0e003c97d8575008618a4015802501020064014807d0106008444b81352a9a241475d8edf1dc6) (ReplayFast.packedGroup 1 0xc3fd8001000a03d4001c02b0006001c004800b025a1a340c5400b8ade000a004d0f50005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31258 : (runProg 6 (evenMask 217) (s31258,get4 s31258 0) p31258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h93 h100 h108 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31258 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R Z7651 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z4607 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z5552 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2524 57),Z6863,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4066 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1041,(R Z4969 u93 93),Z1041,Z1041⟩,⟨Z1919,Z5759,Z1919,Z1919⟩,⟨(R (R Z2847 u56 56) u63 63),Z7039,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4274,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5261,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨(R u127 Z3254 127),Z7210,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4408 u93 93) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),(R Z5393 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6732,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,Z7406,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3776,(R Z7743 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z892 84),Z4650,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1743,Z5600,Z1743,Z1743⟩,⟨(R (R Z2607 u116 116) u118 118),Z6896,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z296,Z4095,Z296,Z296⟩,⟨Z1088,Z5015,Z1088,Z1088⟩,⟨Z1954,Z5796,Z1954,Z1954⟩,⟨(R u57 Z2941 57),Z7068,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z472,(R Z4297 u117 117),Z472,Z472⟩,⟨(R u121 Z1270 121),Z5286,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z6298,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3333,Z7243,Z3333,Z3333⟩⟩,⟨⟨Z696,Z4444,Z696,Z696⟩,⟨(R u126 Z1541 126),(R Z5425 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),Z6757,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,(R (R Z7451 u28 28) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,Z7802,(R u1 Z41 1)⟩,⟨Z935,Z4688,Z935,Z935⟩,⟨Z1782,Z5632,Z1782,Z1782⟩,⟨Z2652,Z6926,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z328 71),(R Z4200 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5195,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R Z5839 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7104,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z499 12),Z4338,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1337,Z5321,Z1337,Z1337⟩,⟨Z2207,Z6398,Z2207,Z2207⟩,⟨Z3384,Z7278,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),Z4535,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1579 u63 63),Z5473,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2412,Z6788,Z2412,Z2412⟩,⟨Z3614,Z7532,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3915,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),Z4937,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1851 100),Z5720,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u54 Z2723 54),Z6976,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z362 71),Z4236,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z5224 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2052 u36 36),Z6006,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7170 u116 116),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z602,(R Z4371 u93 93),Z602,Z602⟩,⟨Z1370,Z5365,Z1370,Z1370⟩,⟨Z2233,Z6590,Z2233,Z2233⟩,⟨Z3445,Z7323,Z3445,Z3445⟩⟩,⟨⟨Z800,(R Z4576 u117 117),Z800,Z800⟩,⟨Z1640,(R Z5511 u93 93),Z1640,Z1640⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6815,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3666,Z7613,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3741,Z7667,(R u1 Z10 1)⟩,⟨(R u65 Z851 65),Z4622,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),(R Z5561 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z6884,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z267,Z4071,Z267,Z267⟩,⟨Z1050,Z4980,Z1050,Z1050⟩,⟨Z1924,Z5766,Z1924,Z1924⟩,⟨(R u120 Z2857 120),Z7044,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4279,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),Z5266,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2095 57),(R Z6162 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7218,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z680,Z4426,Z680,Z680⟩,⟨(R u84 Z1429 84),(R Z5399 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2321 u61 61),(R Z6738 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3517,Z7416,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,(R (R Z7752 u28 28) u116 116),(R u65 Z28 65)⟩,⟨Z899,(R Z4658 u117 117),Z899,Z899⟩,⟨(R u100 Z1750 100),Z5609,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2613,Z6901,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z4104,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R Z5025 u117 117),Z1103,Z1103⟩,⟨Z1965,Z5805,Z1965,Z1965⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7072 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z484,Z4307,Z484,Z484⟩,⟨(R Z1282 u93 93),Z5292,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6314,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3352,(R Z7252 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z702,Z4452,Z702,Z702⟩,⟨(R u126 Z1546 126),Z5436,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2388 126),(R Z6762 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3574,Z7463,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,Z7822,(R u65 Z62 65)⟩,⟨(R Z942 u20 20),Z4703,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1790 u36 36),Z5638,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2658,Z6937,Z2658,Z2658⟩⟩,⟨⟨Z334,Z4210,Z334,Z334⟩,⟨(R u7 Z1141 7),Z5201,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z5853 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z7116 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4346,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1341,(R Z5330 u93 93),Z1341,Z1341⟩,⟨(R Z2212 u44 44),(R Z6486 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3390,(R Z7290 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z769 12),Z4548,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u127 Z1597 127),Z5479,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2427 u63 63),Z6793,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3619,Z7551,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3939,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),Z4944,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5726,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2735,Z6985,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),Z4248,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),(R (R Z5231 u93 93) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2057 100),Z6034,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z3060 121),Z7188,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z625,(R Z4382 u93 93),Z625,Z625⟩,⟨Z1376,Z5375,Z1376,Z1376⟩,⟨(R u108 Z2271 108),Z6630,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3451,(R Z7333 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4590,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1655 u128 128),(R (R Z5517 u93 93) u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u108 Z2485 108),Z6820,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3696,Z7620,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R Z7690 u28 28),(R u1 Z15 1)⟩,⟨Z859,Z4627,Z859,Z859⟩,⟨Z1712,(R Z5567 u93 93),Z1712,Z1712⟩,⟨Z2564,Z6888,Z2564,Z2564⟩⟩,⟨⟨Z271,Z4084,Z271,Z271⟩,⟨(R (R Z1074 u93 93) u117 117),Z4985,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u54 Z1930 54),(R Z5775 u117 117),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u127 Z2868 127),Z7053,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u12 Z443 12),Z4284,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1235,Z5271,Z1235,Z1235⟩,⟨(R u121 Z2112 121),Z6182,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7224,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z684,Z4434,Z684,Z684⟩,⟨(R Z1443 u76 76),Z5406,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2334,Z6742,Z2334,Z2334⟩,⟨Z3525,Z7427,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R (R Z7761 u28 28) u116 116),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),Z4668,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1754 100),Z5615,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2620,(R Z6915 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z316 7),Z4115,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1116,Z5036,Z1116,Z1116⟩,⟨(R Z1975 u118 118),Z5818,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2953 121),Z7077,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4316 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5303 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2173 108),Z6330,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3359,Z7258,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),Z4463,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1555,Z5454,Z1555,Z1555⟩,⟨(R u126 Z2394 126),Z6770,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3591,Z7471,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R Z7835 u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z4921,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1796 100),Z5645,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2662 u116 116),Z6959,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4220,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5208 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z5954,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),(R Z7130 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z547 12),Z4352,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1361,(R (R Z5336 u93 93) u117 117),Z1361,Z1361⟩,⟨(R u108 Z2219 108),Z6506,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3427,Z7296,Z3427,Z3427⟩⟩,⟨⟨Z774,Z4559,Z774,Z774⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5488,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2435 127),Z6799,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3642,Z7569,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3967,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4948 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1879,(R Z5734 u117 117),Z1879,Z1879⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7002,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4258 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5238,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u100 Z2067 100),Z6058,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7192 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4391 u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1387,Z5380,Z1387,Z1387⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6713,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3458,Z7342,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z814 1),Z4595,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5536 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2493 108),(R Z6841 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3713,Z7634,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7713,(R u65 Z20 65)⟩,⟨Z884,(R Z4636 u117 117),Z884,Z884⟩,⟨(R Z1735 u36 36),(R Z5575 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2576,Z6892,Z2576,Z2576⟩⟩,⟨⟨Z291,Z4090,Z291,Z291⟩,⟨Z1079,Z5006,Z1079,Z1079⟩,⟨Z1937,Z5789,Z1937,Z1937⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z7057,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u12 Z454 12),Z4291,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u57 Z1245 57),Z5280,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2121 121),Z6214,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3322,Z7232,Z3322,Z3322⟩⟩,⟨⟨Z691,Z4439,Z691,Z691⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5418 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),Z6751,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3548,(R Z7445 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,Z7776,(R u1 Z36 1)⟩,⟨Z909,(R Z4679 u117 117),Z909,Z909⟩,⟨Z1758,Z5625,Z1758,Z1758⟩,⟨Z2632,Z6920,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z4194,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u118 118),(R Z5043 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1984 7),Z5826,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z7085 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4328,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1325,Z5317,Z1325,Z1325⟩,⟨Z2189,Z6354,Z2189,Z2189⟩,⟨Z3376,Z7273,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z4520,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1564,Z5462,Z1564,Z1564⟩,⟨Z2403,(R Z6783 u28 28),Z2403,Z2403⟩,⟨Z3609,(R Z7502 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z969,Z4929,Z969,Z969⟩,⟨Z1817,Z5711,Z1817,Z1817⟩,⟨Z2668,Z6971,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z342 7),Z4229,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5216,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z5978,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),(R (R Z7135 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4356 u117 117),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R Z1365 u28 28),Z5345,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2224 108),(R Z6558 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3437,Z7302,Z3437,Z3437⟩⟩,⟨⟨Z778,Z4566,Z778,Z778⟩,⟨Z1633,Z5497,Z1633,Z1633⟩,⟨(R Z2449 u79 79),Z6809,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3649,(R (R Z7595 u28 28) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4059,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4960,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1898,(R Z5743 u117 117),Z1898,Z1898⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7020 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4263,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5243 u117 117),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u120 Z2072 120),Z6110,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3205 126),(R Z7200 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z654,(R Z4402 u93 93),Z654,Z654⟩,⟨Z1391,Z5388,Z1391,Z1391⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6720,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3491,Z7363,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z825 1),Z4602,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1674 1),(R Z5544 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),(R Z6847 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3719,(R Z7645 u28 28),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7653,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4608 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z5553 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6864,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4067 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z4971 u93 93),Z1044,Z1044⟩,⟨(R Z1920 u117 117),Z5762,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2848 u56 56),Z7040,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4275,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,Z5262,Z1222,Z1222⟩,⟨(R u57 Z2086 57),(R Z6130 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3255 127),(R Z7213 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4414 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1424,Z5395,Z1424,Z1424⟩,⟨(R (R Z2318 u46 46) u61 61),Z6733,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,(R Z7409 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,(R (R Z7746 u28 28) u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),Z4652,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1744,Z5602,Z1744,Z1744⟩,⟨(R (R Z2608 u116 116) u118 118),Z6898,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z297,Z4100,Z297,Z297⟩,⟨(R u54 Z1089 54),(R Z5017 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1957,(R Z5798 u117 117),Z1957,Z1957⟩,⟨(R u57 Z2945 57),Z7069,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,(R Z4298 u117 117),Z473,Z473⟩,⟨(R u121 Z1271 121),Z5287,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,Z6302,Z2136,Z2136⟩,⟨Z3337,(R Z7248 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z699,Z4446,Z699,Z699⟩,⟨(R u126 Z1542 126),(R (R Z5427 u93 93) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2382 126),Z6758,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3569,(R Z7452 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3840,Z7803,(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R Z4695 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1787 u36 36),Z5633,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2655,Z6932,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z329 71),Z4202,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5197,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7107,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z500 12),Z4340,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1338,(R Z5323 u117 117),Z1338,Z1338⟩,⟨Z2208,(R Z6442 u116 116),Z2208,Z2208⟩,⟨Z3385,Z7280,Z3385,Z3385⟩⟩,⟨⟨Z758,(R Z4540 u117 117),Z758,Z758⟩,⟨Z1584,Z5475,Z1584,Z1584⟩,⟨Z2423,Z6790,Z2423,Z2423⟩,⟨Z3615,Z7546,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3919 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4938 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5721 u117 117),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u54 Z2725 54),(R Z6980 u116 116),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4240 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z5227 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6010,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7172 u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z609,(R Z4372 u93 93),Z609,Z609⟩,⟨Z1372,Z5366,Z1372,Z1372⟩,⟨Z2241,Z6602,Z2241,Z2241⟩,⟨Z3446,Z7325,Z3446,Z3446⟩⟩,⟨⟨Z804,Z4582,Z804,Z804⟩,⟨Z1644,(R Z5512 u93 93),Z1644,Z1644⟩,⟨(R (R Z2478 u46 46) u64 64),Z6817,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3670,Z7615,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,Z7668,(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z4623,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R (R Z5562 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6885,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z268,Z4080,Z268,Z268⟩,⟨(R Z1070 u93 93),Z4981,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1925,Z5768,Z1925,Z1925⟩,⟨(R u120 Z2858 120),Z7046,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4280,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5268,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2097 57),Z6170,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7219,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z681,Z4430,Z681,Z681⟩,⟨(R u84 Z1431 84),Z5401,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2323,Z6739,Z2323,Z2323⟩,⟨Z3519,Z7418,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R Z7753 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),(R Z4660 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1751 100),Z5610,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2616,Z6905,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z306 7),(R Z4107 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,Z5029,Z1105,Z1105⟩,⟨(R Z1971 u118 118),(R Z5807 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2949 121),Z7073,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z485,Z4308,Z485,Z485⟩,⟨Z1288,Z5298,Z1288,Z1288⟩,⟨(R (R Z2161 u46 46) u58 58),Z6318,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,(R Z7254 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z703,(R Z4454 u117 117),Z703,Z703⟩,⟨(R Z1547 u93 93),Z5437,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u126 Z2390 126),Z6763,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3575,Z7465,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,Z7826,(R u65 Z63 65)⟩,⟨Z943,Z4704,Z943,Z943⟩,⟨Z1791,(R Z5639 u117 117),Z1791,Z1791⟩,⟨Z2659,Z6939,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z335 7),Z4211,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5202,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z5855,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R Z7118 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4347,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1352,(R Z5332 u93 93),Z1352,Z1352⟩,⟨(R Z2213 u44 44),(R Z6494 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3422,(R Z7292 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u12 Z770 12),Z4554,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5481,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2429,Z6794,Z2429,Z2429⟩,⟨Z3620,(R Z7559 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3947,Z141,Z141⟩,⟨(R u84 Z1010 84),Z4945,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5728 u117 117),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2738,(R Z6994 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z367 71),Z4254,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5233 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2058,Z6042,Z2058,Z2058⟩,⟨Z3071,Z7189,Z3071,Z3071⟩⟩,⟨⟨Z632,(R Z4383 u93 93),Z632,Z632⟩,⟨Z1377,Z5376,Z1377,Z1377⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6634,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3452,Z7334,Z3452,Z3452⟩⟩,⟨⟨(R Z808 u79 79),Z4591,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1656 u128 128),(R Z5532 u93 93),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u108 Z2487 108),Z6822,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3707,Z7624,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R (R Z7695 u28 28) u116 116),(R u1 Z17 1)⟩,⟨Z864,Z4630,Z864,Z864⟩,⟨Z1717,(R (R Z5568 u93 93) u117 117),Z1717,Z1717⟩,⟨(R u54 Z2567 54),Z6889,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z287,Z4086,Z287,Z287⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4987 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1931,Z5777,Z1931,Z1931⟩,⟨(R u120 Z2914 120),Z7054,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u12 Z444 12),Z4286,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u57 Z1239 57),(R Z5273 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),Z6186,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,(R Z7225 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z686,Z4435,Z686,Z686⟩,⟨Z1459,(R Z5408 u117 117),Z1459,Z1459⟩,⟨Z2336,Z6745,Z2336,Z2336⟩,⟨Z3545,Z7437,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,(R Z7762 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),Z4675,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1755,Z5617,Z1755,Z1755⟩,⟨Z2621,Z6917,Z2621,Z2621⟩⟩,⟨⟨(R u7 Z317 7),Z4116,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,(R Z5038 u117 117),Z1119,Z1119⟩,⟨(R Z1976 u118 118),(R Z5819 u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2955 121),Z7079,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4318,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5305,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2175 108),Z6338,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3372,(R Z7263 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),Z4464,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1556,Z5455,Z1556,Z1556⟩,⟨Z2396,Z6772,Z2396,Z2396⟩,⟨Z3593,Z7473,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,Z7836,(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z4924,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1797 100),(R Z5648 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2663 u116 116),Z6962,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4224,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z5209,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z5958,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R Z7131 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4353 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1362 u28 28),(R Z5338 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2220 108),Z6522,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3428,(R Z7297 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z775 12),Z4562,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5490 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2439 127),Z6806,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3644,Z7571,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,Z4055,Z194,Z194⟩,⟨(R (R u84 Z1019 84) u116 116),Z4950,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1893,Z5736,Z1893,Z1893⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7009,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z386,(R Z4259 u93 93),Z386,Z386⟩,⟨Z1210,Z5239,Z1210,Z1210⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6074,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7193,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4394 u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1388,Z5383,Z1388,Z1388⟩,⟨(R u108 Z2280 108),Z6717,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3472,Z7346,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),Z4596,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R (R Z5538 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2498 108),(R Z6842 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3715,Z7636,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7717,(R u65 Z21 65)⟩,⟨(R Z885 u20 20),Z4642,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1739 100),(R Z5579 u93 93),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u54 Z2579 54),Z6893,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z293,Z4091,Z293,Z293⟩,⟨Z1082,(R Z5008 u117 117),Z1082,Z1082⟩,⟨(R u54 Z1940 54),Z5790,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7059,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u12 Z455 12),Z4292,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u57 Z1248 57),(R Z5281 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z6226 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,Z7233,Z3323,Z3323⟩⟩,⟨⟨Z692,Z4441,Z692,Z692⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5422 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),Z6752,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3550,(R Z7446 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z7777,(R u1 Z37 1)⟩,⟨Z910,(R Z4680 u117 117),Z910,Z910⟩,⟨Z1763,Z5626,Z1763,Z1763⟩,⟨Z2634,Z6921,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z322 71),Z4195,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u118 118),Z5045,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1986 7),(R Z5828 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R Z7093 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,Z4330,Z493,Z493⟩,⟨Z1326,Z5318,Z1326,Z1326⟩,⟨Z2200,Z6358,Z2200,Z2200⟩,⟨Z3378,Z7275,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),Z4523,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,Z5464,Z1574,Z1574⟩,⟨Z2405,Z6784,Z2405,Z2405⟩,⟨Z3610,Z7505,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z4931,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1845 100),(R Z5713 u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z6972 u28 28),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z343 7),Z4231,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5217,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),(R Z5990 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3047 121),(R Z7156 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4362,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R Z1366 u28 28),Z5346,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2225 108),(R (R Z6562 u28 28) u116 116),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3439,Z7308,Z3439,Z3439⟩⟩,⟨⟨Z782,Z4567,Z782,Z782⟩,⟨Z1635,(R Z5499 u117 117),Z1635,Z1635⟩,⟨Z2454,Z6811,Z2454,Z2454⟩,⟨Z3651,Z7598,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4060,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z4962 u117 117),Z1023,Z1023⟩,⟨Z1899,Z5745,Z1899,Z1899⟩,⟨(R (R u54 Z2795 54) u56 56),(R Z7025 u116 116),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4264,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1217 120),Z5258,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6114,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u126 Z3206 126),Z7201,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z657,(R Z4403 u93 93),Z657,Z657⟩,⟨Z1392,Z5390,Z1392,Z1392⟩,⟨Z2295,Z6722,Z2295,Z2295⟩,⟨Z3495,Z7377,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z827 1),Z4603,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1675 1),(R Z5545 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),Z6849,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3722,(R Z7646 u28 28),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,Z7654,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4614,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R (R Z5555 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6866,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,(R Z4068 u93 93),Z247,Z247⟩,⟨Z1046,(R Z4972 u93 93),Z1046,Z1046⟩,⟨(R Z1921 u117 117),Z5763,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7041,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4276,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1223 120),Z5263,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2089 57),Z6134,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3256 127),Z7216,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4415 u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1425 84),Z5397,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6735,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,(R Z7413 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3795,(R Z7748 u28 28),(R u65 Z26 65)⟩,⟨Z895,Z4654,Z895,Z895⟩,⟨Z1746,(R Z5604 u117 117),Z1746,Z1746⟩,⟨(R Z2611 u118 118),(R Z6899 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z302 7),Z4102,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u54 Z1092 54),Z5019,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1961,Z5802,Z1961,Z1961⟩,⟨(R u57 Z2946 57),Z7070,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z476,(R Z4300 u117 117),Z476,Z476⟩,⟨(R u121 Z1276 121),(R Z5288 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6306,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3339,(R Z7249 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z700,Z4450,Z700,Z700⟩,⟨(R u126 Z1544 126),Z5433,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2384 126),Z6759,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3570,Z7454,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z7818,(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z4696 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1788 u36 36),(R Z5634 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,Z6933,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z332 71),Z4204,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z5198,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z5845,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7109,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z503 12),Z4342,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1339,Z5325,Z1339,Z1339⟩,⟨Z2209,Z6450,Z2209,Z2209⟩,⟨Z3386,(R Z7285 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z764 12),Z4546,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u127 Z1586 127),Z5476,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2425 u63 63),(R Z6791 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3616,Z7547,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),Z4939,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5723,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u54 Z2726 54),Z6981,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z364 71),Z4246,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z5228 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z6022 u116 116),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z3058 121),Z7176,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z620,(R Z4377 u93 93),Z620,Z620⟩,⟨Z1373,Z5367,Z1373,Z1373⟩,⟨(R u108 Z2269 108),Z6610,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3447,Z7329,Z3447,Z3447⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4583,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1649,(R Z5513 u93 93),Z1649,Z1649⟩,⟨(R (R Z2479 u44 44) u64 64),Z6818,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3689,Z7617,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3753,(R Z7671 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4624,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R Z5564 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),Z6886,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z269,Z4082,Z269,Z269⟩,⟨(R Z1072 u117 117),Z4983,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u54 Z1927 54),(R Z5770 u117 117),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7050,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z436,Z4282,Z436,Z436⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5269,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u57 Z2099 57),Z6174,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7220,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z682,Z4431,Z682,Z682⟩,⟨(R u84 Z1435 84),Z5403,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2325,Z6740,Z2325,Z2325⟩,⟨Z3522,Z7420,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R Z7754 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),Z4666,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1752 100),Z5611,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2617,Z6910,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z309 7),(R Z4108 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1107,Z5030,Z1107,Z1107⟩,⟨(R Z1973 u118 118),(R Z5812 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2951 121),Z7075,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z486,(R Z4314 u93 93),Z486,Z486⟩,⟨Z1296,(R Z5299 u117 117),Z1296,Z1296⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6322,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3355,(R (R Z7255 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z704,(R Z4456 u117 117),Z704,Z704⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6766,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3579,Z7468,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z7831,(R u65 Z66 65)⟩,⟨(R u84 Z945 84),(R Z4715 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1793 100),Z5641,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2660 u116 116),Z6940,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4212,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5204 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R Z5858 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z7119,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4350,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1355,(R Z5333 u93 93),Z1355,Z1355⟩,⟨(R Z2214 u44 44),Z6498,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3424,Z7293,Z3424,Z3424⟩⟩,⟨⟨(R u12 Z771 12),Z4555,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1606,Z5483,Z1606,Z1606⟩,⟨(R u127 Z2430 127),Z6795,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3632,Z7567,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3955,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1013 84),Z4946,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5732,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2745 u61 61),(R (R Z6999 u28 28) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4255,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1206 u56 56),Z5236,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2059 120),Z6046,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7190,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4384 u93 93),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1381,Z5377,Z1381,Z1381⟩,⟨(R u108 Z2274 108),Z6654,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3454,Z7336,Z3454,Z3454⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4592,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1657 u128 128),(R Z5534 u93 93),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2489,Z6830,Z2489,Z2489⟩,⟨Z3708,(R Z7625 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7696 u28 28),(R u1 Z18 1)⟩,⟨Z873,Z4631,Z873,Z873⟩,⟨Z1720,(R Z5570 u93 93),Z1720,Z1720⟩,⟨(R u54 Z2572 54),Z6890,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z288,Z4087,Z288,Z288⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨(R u54 Z1934 54),Z5781,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z7055,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u12 Z452 12),Z4288,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1242 57),Z5275,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R Z6194 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,Z7227,Z3318,Z3318⟩⟩,⟨⟨Z687,Z4436,Z687,Z687⟩,⟨Z1461,Z5410,Z1461,Z1461⟩,⟨(R Z2342 u125 125),(R Z6746 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3546,(R Z7442 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R (R Z7766 u28 28) u116 116),(R u65 Z34 65)⟩,⟨Z907,Z4676,Z907,Z907⟩,⟨Z1756,Z5619,Z1756,Z1756⟩,⟨Z2623,Z6918,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z318 71),Z4191,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),Z5040,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z7080 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4320,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5308 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2177 108),(R Z6342 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3373,Z7267,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),Z4515,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1558,Z5458,Z1558,Z1558⟩,⟨Z2401,Z6780,Z2401,Z2401⟩,⟨Z3595,Z7474,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z4926,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1799 100),Z5709,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2664 u116 116),Z6964,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4226,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z5211,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z5962,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R Z7132 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4354 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1363 u28 28),Z5342,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2222 108),(R Z6534 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3433,Z7300,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z776 12),Z4564,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5494,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 Z2441 127),Z6807,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3645,Z7581,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4056,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4953,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1894,(R Z5739 u117 117),Z1894,Z1894⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7016,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z387,(R Z4260 u93 93),Z387,Z387⟩,⟨(R u120 Z1212 120),Z5240,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2070 120),(R Z6094 u116 116),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u108 Z3107 108),Z7195,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z652,(R Z4396 u93 93),Z652,Z652⟩,⟨Z1389,Z5384,Z1389,Z1389⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6718,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3488,(R Z7356 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z819 1),Z4597,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1669 1),(R Z5540 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2504 u128 128),(R Z6843 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3716,Z7637,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7734 u28 28),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z4643,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1740 100),(R (R Z5582 u93 93) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2584 u58 58),Z6894,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z294,Z4092,Z294,Z294⟩,⟨(R u54 Z1083 54),Z5013,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1951,Z5791,Z1951,Z1951⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7061,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u12 Z456 12),Z4294,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u57 Z1250 57),Z5283,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2125 121),Z6250,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,Z7235,Z3326,Z3326⟩⟩,⟨⟨Z693,Z4442,Z693,Z693⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5423 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),(R Z6754 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3563,(R Z7447 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,Z7781,(R u1 Z38 1)⟩,⟨Z915,Z4686,Z915,Z915⟩,⟨Z1765,Z5627,Z1765,Z1765⟩,⟨Z2635,Z6923,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z325 71),Z4196,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),(R Z5052 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1987 7),Z5830,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z7095,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z496 12),Z4331,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1328,Z5319,Z1328,Z1328⟩,⟨Z2204,Z6374,Z2204,Z2204⟩,⟨Z3380,(R Z7276 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),Z4524,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1577 u63 63),Z5467,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2406,Z6786,Z2406,Z2406⟩,⟨Z3611,(R Z7524 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3899,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R Z4933 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5715,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z6973,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),Z4232,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z5218 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z5998,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z7157,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4364,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1368,(R Z5348 u117 117),Z1368,Z1368⟩,⟨Z2226,Z6570,Z2226,Z2226⟩,⟨Z3441,Z7309,Z3441,Z3441⟩⟩,⟨⟨Z798,Z4570,Z798,Z798⟩,⟨Z1637,Z5501,Z1637,Z1637⟩,⟨Z2463,Z6812,Z2463,Z2463⟩,⟨Z3663,Z7599,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4062,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z4966 u93 93),Z1032,Z1032⟩,⟨Z1902,(R Z5748 u117 117),Z1902,Z1902⟩,⟨Z2825,Z7037,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),Z4271,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),Z5259,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6118,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u126 Z3209 126),Z7202,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z663,(R Z4404 u93 93),Z663,Z663⟩,⟨Z1393,Z5391,Z1393,Z1393⟩,⟨Z2308,Z6724,Z2308,Z2308⟩,⟨Z3498,Z7398,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z830 1),Z4604,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1689 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z6850,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3724,(R Z7647 u28 28),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z7660,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4616,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z5560 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6882,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z265,Z4070,Z265,Z265⟩,⟨Z1049,(R (R Z4975 u93 93) u117 117),Z1049,Z1049⟩,⟨(R Z1923 u117 117),(R Z5764 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z7043 u28 28),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4278,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),(R Z5264 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2091 57),Z6142,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 Z3257 127),(R Z7217 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z679,(R Z4416 u93 93),Z679,Z679⟩,⟨Z1427,Z5398,Z1427,Z1427⟩,⟨(R (R Z2320 u46 46) u61 61),Z6736,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3506,Z7415,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7749 u28 28),(R u65 Z27 65)⟩,⟨Z897,Z4655,Z897,Z897⟩,⟨(R u100 Z1749 100),Z5606,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6900,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z304 7),Z4103,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u54 Z1095 54),Z5023,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1963,(R Z5803 u117 117),Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z7071,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z483,Z4306,Z483,Z483⟩,⟨(R u121 Z1277 121),Z5290,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6310 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R Z7250 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z701,Z4451,Z701,Z701⟩,⟨(R u126 Z1545 126),Z5434,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2386 126),Z6761,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3572,Z7461,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,Z7820,(R u1 Z45 1)⟩,⟨(R Z941 u20 20),Z4702,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1789 u36 36),Z5636,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2657,Z6934,Z2657,Z2657⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4209,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1139 7),Z5199,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R Z5848 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7111,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z519,Z4345,Z519,Z519⟩,⟨Z1340,(R Z5327 u93 93),Z1340,Z1340⟩,⟨(R Z2210 u44 44),Z6466,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3388,Z7286,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z765 12),Z4547,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u127 Z1588 127),(R Z5477 u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2426 u63 63),Z6792,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3618,(R Z7550 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3935,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),Z4942,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z1857 100),Z5725,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u54 Z2729 54),Z6983,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z365 71),Z4247,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R Z5229 u93 93),Z1182,Z1182⟩,⟨(R (R Z2056 u36 36) u56 56),Z6030,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u121 Z3059 121),(R Z7178 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z621,(R Z4379 u93 93),Z621,Z621⟩,⟨Z1375,(R Z5369 u117 117),Z1375,Z1375⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6618,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3449,Z7332,Z3449,Z3449⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4584,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R Z1654 u128 128),(R Z5514 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6819 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3691,Z7618,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,(R Z7676 u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z4626,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,(R Z5566 u93 93),Z1706,Z1706⟩,⟨Z2560,Z6887,Z2560,Z2560⟩⟩,⟨⟨Z270,Z4083,Z270,Z270⟩,⟨(R (R Z1073 u93 93) u117 117),Z4984,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1928,Z5774,Z1928,Z1928⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7051 u116 116),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z440,Z4283,Z440,Z440⟩,⟨(R u120 Z1228 120),Z5270,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2102 57),Z6178,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7222,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z683,Z4432,Z683,Z683⟩,⟨(R u84 Z1438 84),(R Z5404 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2332,Z6741,Z2332,Z2332⟩,⟨Z3524,(R Z7421 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R (R Z7757 u28 28) u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),Z4667,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1753 100),(R Z5613 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2619,Z6912,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z315 7),Z4114,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,Z5031,Z1114,Z1114⟩,⟨(R Z1974 u118 118),Z5817,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2952 121),Z7076,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4315 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5301,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2171,Z6326,Z2171,Z2171⟩,⟨Z3357,(R Z7256 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),Z4462,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1554,(R Z5439 u117 117),Z1554,Z1554⟩,⟨(R u126 Z2393 126),Z6767,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3589,Z7469,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,Z7834,(R u65 Z67 65)⟩,⟨(R u84 Z947 84),(R Z4716 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1794 100),(R Z5643 u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2661 u116 116),Z6941,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4216,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5206,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z5864 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),Z7121,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4351,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1358,(R Z5334 u93 93),Z1358,Z1358⟩,⟨(R u108 Z2217 108),Z6502,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3425,Z7295,Z3425,Z3425⟩⟩,⟨⟨Z773,Z4558,Z773,Z773⟩,⟨Z1614,(R Z5484 u117 117),Z1614,Z1614⟩,⟨(R u127 Z2433 127),Z6797,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3633,(R Z7568 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3966,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1017 84),Z4947,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7000 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4256,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5237,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z6054,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7191,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4386 u93 93),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1384,(R Z5378 u117 117),Z1384,Z1384⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6682 u116 116),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3456,Z7337,Z3456,Z3456⟩⟩,⟨⟨Z811,Z4594,Z811,Z811⟩,⟨(R Z1658 u128 128),(R Z5535 u93 93),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u108 Z2491 108),(R Z6839 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3710,(R Z7633 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7712,(R u65 Z19 65)⟩,⟨Z882,Z4632,Z882,Z882⟩,⟨Z1729,(R (R Z5573 u93 93) u117 117),Z1729,Z1729⟩,⟨(R u54 Z2573 54),(R Z6891 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z289,Z4088,Z289,Z289⟩,⟨Z1077,Z5002,Z1077,Z1077⟩,⟨(R u54 Z1936 54),(R Z5784 u117 117),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z7056,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u12 Z453 12),Z4290,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u57 Z1244 57),Z5279,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),Z6206,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z7231,Z3319,Z3319⟩⟩,⟨⟨Z689,Z4438,Z689,Z689⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5413 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),Z6749,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3547,(R Z7444 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3824,(R Z7767 u28 28),Z35⟩,⟨Z908,(R Z4677 u117 117),Z908,Z908⟩,⟨Z1757,(R Z5621 u117 117),Z1757,Z1757⟩,⟨Z2629,Z6919,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z319 71),Z4192,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),Z5042,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1981 7),(R Z5824 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z7083,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z491,Z4326,Z491,Z491⟩,⟨Z1322,Z5314,Z1322,Z1322⟩,⟨Z2187,Z6350,Z2187,Z2187⟩,⟨Z3375,Z7272,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4518,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1559,(R Z5460 u117 117),Z1559,Z1559⟩,⟨Z2402,Z6781,Z2402,Z2402⟩,⟨Z3596,Z7492,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,Z4927,Z961,Z961⟩,⟨Z1808,Z5710,Z1808,Z1808⟩,⟨Z2665,Z6968,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z341 7),Z4228,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z5212,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z5970,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7134 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4355 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1364 u28 28),Z5344,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2223 108),(R Z6542 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3434,Z7301,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z777 12),Z4565,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5495 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2444 127),(R Z6808 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3647,(R Z7588 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4058,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4959,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1897,Z5741,Z1897,Z1897⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7017,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4262,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1213 84),Z5241,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2071,Z6102,Z2071,Z2071⟩,⟨(R (R Z3119 u116 116) u128 128),Z7199,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z653,(R Z4399 u93 93),Z653,Z653⟩,⟨Z1390,(R Z5386 u117 117),Z1390,Z1390⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6719,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3489,(R (R Z7360 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),Z4598,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5542 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,(R Z6845 u28 28),Z2507,Z2507⟩,⟨Z3718,Z7642,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R (R Z7739 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R Z888 u20 20),Z4644,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1741 100),Z5599,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2596,Z6895,Z2596,Z2596⟩⟩,⟨⟨Z295,Z4094,Z295,Z295⟩,⟨(R u54 Z1086 54),Z5014,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1952,Z5794,Z1952,Z1952⟩,⟨(R u57 Z2940 57),Z7062,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z459,Z4295,Z459,Z459⟩,⟨(R u121 Z1265 121),Z5285,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z6294,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3327,Z7241,Z3327,Z3327⟩⟩,⟨⟨Z695,Z4443,Z695,Z695⟩,⟨(R u126 Z1539 126),(R Z5424 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2377 126),Z6755,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3564,(R Z7450 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,Z7797,(R u1 Z39 1)⟩,⟨Z932,Z4687,Z932,Z932⟩,⟨Z1779,(R Z5628 u117 117),Z1779,Z1779⟩,⟨Z2651,Z6925,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z326 71),(R Z4199 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z5193,Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R Z5833 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7100,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z497 12),Z4334,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1336,Z5320,Z1336,Z1336⟩,⟨Z2206,(R Z6394 u116 116),Z2206,Z2206⟩,⟨Z3382,Z7277,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),Z4526,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1578 u63 63),(R Z5469 u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2408,Z6787,Z2408,Z2408⟩,⟨Z3613,(R Z7526 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3911,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z4935,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5719,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z6975,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4235,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5220,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z6002,Z2030,Z2030⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7161 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z599,(R Z4370 u93 93),Z599,Z599⟩,⟨Z1369,Z5350,Z1369,Z1369⟩,⟨Z2230,Z6574,Z2230,Z2230⟩,⟨Z3443,Z7320,Z3443,Z3443⟩⟩,⟨⟨Z799,Z4571,Z799,Z799⟩,⟨Z1638,(R Z5504 u117 117),Z1638,Z1638⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6813,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3665,Z7612,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4064,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,(R Z4968 u93 93),Z1038,Z1038⟩,⟨Z1908,(R Z5757 u117 117),Z1908,Z1908⟩,⟨Z2837,Z7038,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z421 65),Z4272,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),Z5260,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u120 Z2076 120),Z6122,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7208,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4407 u93 93) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1421,Z5392,Z1421,Z1421⟩,⟨Z2310,Z6731,Z2310,Z2310⟩,⟨Z3500,Z7404,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),(R Z4605 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5549 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),Z6856,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3733,(R (R Z7650 u28 28) u116 116),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31258 ok31258)
