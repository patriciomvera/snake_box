import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771235573788) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 8486403088396713525292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5973286983) (lf 1053968763756265556) (lf 5973286983) (lf 5973286983)) (node (lf 1974385) (lf 855785095276511268) (lf 1974385) (lf 1974385))) (node (node (lf 11611021453) (lf 1035947767908483083) (lf 11611021453) (lf 11611021453)) (node (lf 3154468903) (lf 8412697181293080428596) (lf 3154468903) (lf 3154468903)) (node (lf 5704933397) (lf 134702523645972) (lf 5704933397) (lf 5704933397)) (node (lf 16577847487) (lf 118759604551760) (lf 16577847487) (lf 16577847487))) (node (node (lf 98966516703364) (lf 1117002666804314136) (lf 98966516703364) (lf 98966516703364)) (node (lf 11437260579116744491030) (lf 1080969471201902650) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 120410617757850) (lf 828744804203675660) (lf 120410617757850) (lf 120410617757850)) (lf 3195173)) (node (node (lf 4228112411) (lf 8412580074508629049372) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744801) (lf 8855464081656258527296) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108016365720846534) (lf 909808494898135060) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3293521))) (node (node (node (lf 1597573) (lf 98965375107124) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 8486511174787770613804) (lf 12416589989) (lf 12416589989)) (node (lf 14698537163) (lf 9150611998930776129622) (lf 14698537163) (lf 14698537163)) (node (lf 679987) (lf 882806693175001126) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 85767544340504) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 8855491096656953032756) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1103490771363348516) (lf 119311441649815) (lf 119311441649815)) (lf 3187075)) (node (node (lf 18143619768341) (lf 1080983764853276696) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925142) (lf 1080981565829988410) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018337) (lf 7010528436916257636364) (lf 53332690018337) (lf 53332690018337)) (lf 3457325)) (node (node (lf 87045020344130017658339344) (lf 1026906483659014172) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161584323) (lf 8265105225299742343240) (lf 14161584323) (lf 14161584323)) (node (lf 1621357445350457416) (lf 101165136740374) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3514795))) (node (node (node (lf 1220741) (lf 126450682773515) (lf 1220741) (lf 1220741)) (node (lf 8633859947400709554314) (lf 8855256909476329340980) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 9150666044325327929434) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 972878685991010346) (lf 2023543) (lf 2023543))) (node (node (lf 1450129) (lf 1116987273641295896) (lf 1450129) (lf 1450129)) (node (lf 132504104607917) (lf 8486403093894271664182) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882121) (lf 134703329247300) (lf 66526426882121) (lf 66526426882121)) (lf 3293453)) (node (node (lf 711654513434574986) (lf 774704903452196892) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 32439015923739) (lf 1117024657037197370) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 7453160227091591118868) (lf 15504023779) (lf 15504023779)) (lf 3359035)) (node (node (lf 1008911880453062800) (lf 8634085118581622439964) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907571876035) (lf 9150593976835685220424) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071985919098699946) (lf 7010528444612839030810) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3342703))) (node (node (node (lf 106507) (lf 123151745449991) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 8043681235024925491252) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540187664) (lf 9150666049822886068324) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577650871) (lf 909823888060923952) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 5637619736) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 8855419040162426601526) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 5903624713299868942348) (lf 136904298930391) (lf 136904298930391)) (lf 3293463)) (node (node (lf 86322065875085) (lf 819740899725983772) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 1080969471202066496) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1099008066820260036) (lf 7453232284685629177876) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195205)) (node (node (lf 10773132750418740527108) (lf 9150395803058917769260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118211393167559) (lf 1117010363385823316) (lf 118211393167559) (lf 118211393167559)) (node (lf 13503516619794991923246) (lf 909828290536620064) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3416479)))) (node (node (node (node (lf 155655) (lf 1008892087766876188) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 981879282807242796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973352521) (lf 1117021358502264916) (lf 5973352521) (lf 5973352521)) (node (lf 7583965233) (lf 909817290051633188) (lf 7583965233) (lf 7583965233))) (node (node (lf 6346382602072256233604) (lf 1035951066443415563) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 8412724202890844700724) (lf 7449468967) (lf 7449468967)) (node (lf 5704818709) (lf 134700107169812) (lf 5704818709) (lf 5704818709)) (node (lf 17181819070) (lf 909831583702794302) (lf 17181819070) (lf 17181819070))) (node (node (lf 84022336846697872777953286) (lf 125351037141016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503480342) (lf 1008916274136809530) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 794709) (lf 6272586616372495335436) (lf 794709) (lf 794709)) (lf 3227943)) (node (node (lf 6375858207) (lf 900805693018800156) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695649) (lf 8855491103254022799424) (lf 141300197695649) (lf 141300197695649)) (node (lf 1108016365720617126) (lf 7453178242589612261398) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490133))) (node (node (node (lf 1335443) (lf 1080962875944468532) (lf 1335443) (lf 1335443)) (node (lf 101166882275492) (lf 8486529189186280128556) (lf 101166882275492) (lf 101166882275492)) (node (lf 15772377291) (lf 9150666042126304673878) (lf 15772377291) (lf 15772377291)) (node (lf 2007251) (lf 972878685722574886) (lf 2007251) (lf 2007251))) (node (node (lf 927837191354318986) (lf 1035913683047514136) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11216124826914795126800) (lf 100061195747382) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 972895731106496662) (lf 1103490771497566246) (lf 972895731106496662) (lf 972895731106496662)) (lf 3252619)) (node (node (lf 10330573015638421454868) (lf 1053965465221333016) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115288719541) (lf 1117012562409111610) (lf 106115288719541) (lf 106115288719541)) (node (lf 141302345441441) (lf 7010555458514021908492) (lf 141302345441441) (lf 141302345441441)) (lf 3309873)) (node (node (lf 106113677910173) (lf 1116978477548601372) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235342531) (lf 8855401035659521736776) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 6051252716781923729434) (lf 61030076604459) (lf 61030076604459)) (lf 3539301))) (node (node (node (lf 11074117765) (lf 1035933474257109003) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1035926877187293236) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 9150612004428334268512) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 8781541985277836836906) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 1026919677798285336) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 981884780365381686) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769429) (lf 134704671424600) (lf 66526963769429) (lf 66526963769429)) (lf 3244303)) (node (node (lf 1286173) (lf 8855211860285916020764) (lf 1286173) (lf 1286173)) (node (lf 1414162721943142426) (lf 8265042170506912530496) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772475619) (lf 6493947549655459119124) (lf 15772475619) (lf 15772475619)) (lf 3522875)) (node (node (lf 2886000675) (lf 8855464061865049227292) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 9150611991234194735176) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726061) (lf 909828290133966874) (lf 15906726061) (lf 15906726061)) (lf 3424627))) (node (node (node (lf 1155211) (lf 125353654517844) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 8633977045384704884788) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 9150666053121420951658) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 972881985465417790) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29138736029701) (lf 105558753935384) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347742228) (lf 8634085132875273601078) (lf 169328347742228) (lf 169328347742228)) (node (lf 123159866687688) (lf 6493920523659648335884) (lf 123159866687688) (lf 123159866687688)) (lf 3162395)) (node (node (lf 103914386137229) (lf 8486322014807327686684) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 8855401031261475225664) (lf 12819292335) (lf 12819292335)) (node (lf 1099008066820014244) (lf 7010528441314304147476) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3162439)) (node (node (lf 12148056227) (lf 900814488306401324) (lf 12148056227) (lf 12148056227)) (node (lf 127008023109831) (lf 1053962166686400596) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507192090799) (lf 7969885240535582031904) (lf 132507192090799) (lf 132507192090799)) (lf 98965375057944)))) (node (node (node (node (lf 548875) (lf 1116978478823964700) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 1053936877918912556) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270277) (lf 8486484176279750525014) (lf 14564270277) (lf 14564270277)) (node (lf 132507124990128) (lf 6494019617145101828134) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647179) (lf 1035953265466703883) (lf 647179) (lf 647179)) (node (lf 12819243183) (lf 9150593965840568942644) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 134702523695130) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105569) (lf 1071967769371213898) (lf 2105569) (lf 2105569))) (node (node (lf 118208171532435) (lf 136347495596056) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 1117002666804314170) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034767) (lf 7453205258689818394636) (lf 53332690034767) (lf 53332690034767)) (lf 3162411)) (node (node (lf 10671579287) (lf 8412616103305648078876) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595480224) (lf 981894675970031688) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913040457) (lf 828753600967917590) (lf 6913040457) (lf 6913040457)) (lf 3211609))) (node (node (node (lf 1089541) (lf 1008906381418037302) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 8855473077860397006892) (lf 58827831894059) (lf 58827831894059)) (node (lf 13624713357) (lf 8855446081551400173658) (lf 13624713357) (lf 13624713357)) (node (lf 2023603) (lf 7453367402570055188518) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 94561892663320) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 8043645207327418089526) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108003719927611542) (lf 1103478677137915946) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3449251)) (node (node (lf 85231410240267290920763402) (lf 1053967664244621336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 1080987063388209210) (lf 136902151184567) (lf 136902151184567)) (node (lf 17181712544) (lf 101164465651724) (lf 17181712544) (lf 17181712544)) (lf 3424565)) (node (node (lf 123705863938193) (lf 9150548916650155622428) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 8486484168583169130568) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 6272631660065350516762) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359083))) (node (node (node (lf 13221798021) (lf 963880277192015879) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 864790090139303988) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 8855491120846208843872) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 8781623050071129653290) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 1116991671687872536) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1053942375477051446) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 134703328395332) (lf 66526426865689) (lf 66526426865689)) (lf 3178773)) (node (node (lf 15944730714125) (lf 8043591149838238384156) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 8855337980866691924032) (lf 12685058221) (lf 12685058221)) (node (lf 15772442787) (lf 828750302298767380) (lf 15772442787) (lf 15772442787)) (lf 3309887)) (node (node (lf 15235063971) (lf 8855491083462813499420) (lf 15235063971) (lf 15235063971)) (node (lf 56630151012419) (lf 8855491107652069310536) (lf 56630151012419) (lf 56630151012419)) (node (lf 1941733) (lf 7453376403172240179226) (lf 1941733) (lf 1941733)) (lf 3375481))) (node (node (node (lf 1155085) (lf 131950724382804) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1026919677798547508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151171) (lf 1103478675124649996) (lf 5839151171) (lf 5839151171)) (node (lf 2105589) (lf 108863999836230) (lf 2105589) (lf 2105589))) (node (node (lf 83418980732527781374738436) (lf 1116998268757737496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 8855464076158700388406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 7305577262904345001996) (lf 1794139) (lf 1794139)) (lf 3293467)) (node (node (lf 846763051944411276) (lf 85767544586268) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738356162593) (lf 8855419045659984740416) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449927719) (lf 7453277320681902964756) (lf 7449927719) (lf 7449927719)) (lf 3293511)) (node (node (lf 11611185285) (lf 864785692092792876) (lf 11611185285) (lf 11611185285)) (node (lf 1035945575865450695) (lf 1035951066443415636) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040943847) (lf 6272640672762163413028) (lf 16040943847) (lf 16040943847)) (lf 119856096296984)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328809004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368229) (lf 8265123224305089069100) (lf 1368229) (lf 1368229)) (node (lf 12175328513094792527882) (lf 8855446079352376918102) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 828759099599880230) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 1117019160754192486) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 9150611980239078457396) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 1103475378200330276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249018049)) (node (node (lf 117658348609682) (lf 1080981565829988376) (lf 117658348609682) (lf 117658348609682)) (node (lf 135802505322647) (lf 126450682986554) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913153249393488019486) (lf 828753600296828940) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309867)) (node (node (lf 1318945) (lf 9150485866255372320796) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 1053952271081701448) (lf 5033730115) (lf 5033730115)) (node (lf 8121098341) (lf 765694406333644822) (lf 8121098341) (lf 8121098341)) (lf 3211615))) (node (node (node (lf 2483200005) (lf 109960491499578) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 819754093865517108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13557596300) (lf 9150612001129799385178) (lf 13557596300) (lf 13557596300)) (node (lf 1108019663920054450) (lf 7010555475006696325162) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187981) (lf 963864884028997656) (lf 1187981) (lf 1187981)) (node (lf 12953460909) (lf 7896107283534492270646) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882133) (lf 1103500667370799146) (lf 66526426882133) (lf 66526426882133)) (lf 3178765)) (node (node (lf 87421711769747) (lf 1117019159478976536) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 1117018059967332410) (lf 16711622837) (lf 16711622837)) (node (lf 7181475939) (lf 5682272796012252938260) (lf 7181475939) (lf 7181475939)) (lf 3359031)) (node (node (lf 1008894837821505680) (lf 8855419025868775440412) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681115941660810297348) (lf 8412724213885960978504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071986469458690250) (lf 828753601236353050) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3539307))) (node (node (node (lf 1646725) (lf 1026930675532202056) (lf 1646725) (lf 1646725)) (node (lf 97318390292645) (lf 8633941016587685855284) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 8855473108646722584676) (lf 16040714439) (lf 16040714439)) (node (lf 2023639) (lf 101166881570864) (lf 2023639) (lf 2023639))) (node (node (lf 14161207443) (lf 1026920777309929496) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 8855401025763917086774) (lf 12148170915) (lf 12148170915)) (node (lf 66526426767385) (lf 1103512763877933126) (lf 66526426767385) (lf 66526426767385)) (lf 3162391)) (node (node (lf 1946329101) (lf 8633886960198017777692) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 1008911876090396736) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 6493992585651732906004) (lf 6778560549) (lf 6778560549)) (lf 3440961)) (node (node (lf 8338730055520019054755) (lf 7379508371979579588652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 1008923970718318676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929895) (lf 828753601639006240) (lf 62129856929895) (lf 62129856929895)) (lf 3506553))) (node (node (node (lf 9887652997286160605194) (lf 1117010363385823243) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3288719403) (lf 1116991671688134708) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 1103472078591655956) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 111063023091786) (lf 2007229) (lf 2007229))) (node (node (lf 85771907383428) (lf 1008916274136809496) (lf 85771907383428) (lf 85771907383428)) (node (lf 9002857885867424645268) (lf 9150639002936354357302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698561738) (lf 666609716973174796) (lf 14698561738) (lf 14698561738)) (lf 3244321)) (node (node (lf 2214846487) (lf 1116978477548388380) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 8634085138372831739968) (lf 175926222913568) (lf 175926222913568)) (node (lf 127008828350631) (lf 101165002522644) (lf 127008828350631) (lf 127008828350631)) (lf 3342667)) (node (node (lf 15369281669) (lf 7896107278036934131756) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964805) (lf 1035953265466703956) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943791) (lf 7010528450110397169700) (lf 16040943791) (lf 16040943791)) (lf 136348770959384))))) (node (node (node (node (node (lf 155653) (lf 85771235786780) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 8855337969871575646252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 1080990361923141716) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584211025) (lf 909828290805055524) (lf 7584211025) (lf 7584211025))) (node (node (lf 10537246853) (lf 1053962168901124186) (lf 10537246853) (lf 10537246853)) (node (lf 4228243499) (lf 8486484157588052852788) (lf 4228243499) (lf 4228243499)) (node (lf 5973385285) (lf 1103489670777962516) (lf 5973385285) (lf 5973385285)) (node (lf 17181884654) (lf 118759604600920) (lf 17181884654) (lf 17181884654))) (node (node (lf 1237015) (lf 117653516222488) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 109956800512058) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794715) (lf 7453160222693544607756) (lf 794715) (lf 794715)) (lf 3227941)) (node (node (lf 6375596059) (lf 8486367050803601473564) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171361) (lf 9150611986836148224064) (lf 106115557171361) (lf 106115557171361)) (node (lf 1108016365720846502) (lf 972858889278717972) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342673))) (node (node (node (lf 1204363) (lf 98965375320116) (lf 1204363) (lf 1204363)) (node (lf 1450149) (lf 8634085127377715462188) (lf 1450149) (lf 1450149)) (node (lf 15772278987) (lf 8855473100950141190230) (lf 15772278987) (lf 15772278987)) (node (lf 1666396739890462770) (lf 891813892429758502) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433759) (lf 981870486713761816) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 9150639001836842729524) (lf 62126769446957) (lf 62126769446957)) (node (lf 118211661586583) (lf 134701180911652) (lf 118211661586583) (lf 118211661586583)) (lf 3195139)) (node (node (lf 48929945346069) (lf 1117012562409111576) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 1008926169741606970) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332689952801) (lf 7305676342096147333132) (lf 53332689952801) (lf 53332689952801)) (lf 3178801)) (node (node (lf 87046200935750735069642768) (lf 1035913683047972892) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235326147) (lf 8412679177889687191624) (lf 15235326147) (lf 15235326147)) (node (lf 1621361844068073544) (lf 972878684648833046) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3391845))) (node (node (node (lf 1351813) (lf 126453166161978) (lf 1351813) (lf 1351813)) (node (lf 1053937981860438154) (lf 900818886352912436) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436465227) (lf 8486529217773582450784) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 7453340383171314171946) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 900818886352863256) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 8633977046484216512566) (lf 12953460881) (lf 12953460881)) (node (lf 48934106505241) (lf 134703463465030) (lf 48934106505241) (lf 48934106505241)) (lf 3326221)) (node (node (lf 8043492070650799079562) (lf 8043555121041219354652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629418) (lf 900825484228100160) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772459235) (lf 7969669061156398088212) (lf 15772459235) (lf 15772459235)) (lf 3391803)) (node (node (lf 1335331) (lf 8855446047466539712540) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 8486529204579442917448) (lf 15369543875) (lf 15369543875)) (node (lf 16175177963) (lf 7453250302382673575962) (lf 16175177963) (lf 16175177963)) (lf 3482023))) (node (node (node (lf 221195) (lf 123154631229524) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 8265042163909842763828) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716473473078771728) (lf 8855491124144743727206) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2039929) (lf 8781560002974881234992) (lf 2039929) (lf 2039929))) (node (node (lf 29138736029715) (lf 123151745237016) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347856932) (lf 9150566945342316298294) (lf 169328347856932) (lf 169328347856932)) (node (lf 136903762043081) (lf 6051198665889813790732) (lf 136903762043081) (lf 136903762043081)) (lf 3326231)) (node (node (lf 88521223348365) (lf 8043600157037493141532) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575607) (lf 1116998268757901376) (lf 12953575607) (lf 12953575607)) (node (lf 1099008066820260004) (lf 7969741118750436147220) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227973)) (node (node (lf 10773348923200854310916) (lf 7379517379178834346028) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486189767) (lf 1008926169741606996) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507192090855) (lf 972878685319921696) (lf 132507192090855) (lf 132507192090855)) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 1026906486276390940) (lf 548871) (lf 548871)) (node (lf 12282290339) (lf 1008900880974118956) (lf 12282290339) (lf 12282290339)) (node (lf 119310502125765) (lf 1117024657037197396) (lf 119310502125765) (lf 119310502125765)) (node (lf 141303419363505) (lf 7969903257133114802212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 385041) (lf 1053965467436007520) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 8486511179185817124916) (lf 7449600047) (lf 7449600047)) (node (lf 12544182333624451366932) (lf 1103500665894404116) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16510730430) (lf 909835981749305414) (lf 16510730430) (lf 16510730430))) (node (node (lf 84023517438318590189256710) (lf 126450682986520) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091763) (lf 1026930672914726970) (lf 105015777091763) (lf 105015777091763)) (node (lf 794653) (lf 6493947545257412608012) (lf 794653) (lf 794653)) (lf 3260711)) (node (node (lf 10805829787) (lf 7896107269240841109532) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 9150639008433912496192) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870067985174806694) (lf 7453205264187376533526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539285))) (node (node (node (lf 1597587) (lf 1116991672963498036) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 8634103141776224976940) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 8412724223781565628506) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007219) (lf 101166210596902) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 1053928081825431576) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 981884780365168694) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1108004270019068054) (lf 1103492970520854566) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3260675)) (node (node (lf 1261056276323049494) (lf 1080987063388209176) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 12416639157) (lf 1026943867054456890) (lf 12416639157) (lf 12416639157)) (node (lf 17181712600) (lf 7453277316283856453644) (lf 17181712600) (lf 17181712600)) (lf 3326257)) (node (node (lf 123705863954589) (lf 8043744272225569259548) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161633475) (lf 9150548940839411433544) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 6272613645666841002010) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3228009))) (node (node (node (lf 13221601413) (lf 1080969473014235200) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 1053941275965210676) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 8634112177562782056544) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 909820588586516522) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 1035926877187244056) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 1008906378532257846) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287332377) (lf 16443179102) (lf 53332287332377) (lf 53332287332377)) (lf 3260687)) (node (node (lf 18143888236565) (lf 9150359765465805717532) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559221) (lf 8412616123096857378880) (lf 12953559221) (lf 12953559221)) (node (lf 15504007363) (lf 7453178241490100633620) (lf 15504007363) (lf 15504007363)) (lf 3211583)) (node (node (lf 87650737709102135901454371) (lf 9150611967044938924060) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15369543813) (lf 8634112164368642523208) (lf 15369543813) (lf 15369543813)) (node (lf 16175177957) (lf 972878684917268506) (lf 16175177957) (lf 16175177957)) (lf 3473779))) (node (node (node (lf 1269899) (lf 126450682986507) (lf 1269899) (lf 1269899)) (node (lf 6936768500368374268044) (lf 8855337974269622157364) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 1103463281961631756) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812229816) (lf 909834889216999492) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46732801155093) (lf 981890277923356696) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 8855446061760190873654) (lf 103916265447589) (lf 103916265447589)) (node (lf 136354476007638) (lf 828743704692031500) (lf 136354476007638) (lf 136354476007638)) (lf 3195163)) (node (node (lf 720662262378037388) (lf 8855256896282189807644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819292319) (lf 8265123235300205346880) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 7453250299084138692628) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 15369281699) (lf 94563637608492) (lf 15369281699) (lf 15369281699)) (node (lf 963883583378350274) (lf 1080983764853276756) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16175194343) (lf 909815091028377632) (lf 16175194343) (lf 16175194343)) (lf 100064886702104)))) (node (node (node (node (lf 286739) (lf 810742500255236140) (lf 286739) (lf 286739)) (node (lf 1035927981531652258) (lf 1080958476085788716) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118760746303684) (lf 8855419057754612645974) (lf 118760746303684) (lf 118760746303684)) (node (lf 1153054011731837104) (lf 828755801064947750) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 81605370723245044590002182) (lf 1117018061242564708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 8486529193584326639668) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 134702523744288) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105537) (lf 972888576495386698) (lf 2105537) (lf 2105537))) (node (node (lf 118209782145171) (lf 1008923970718318616) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 119852807913530) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909938767) (lf 7010501415318493364236) (lf 52232909938767) (lf 52232909938767)) (lf 3195179)) (node (node (lf 12819095707) (lf 8486403079600620503068) (lf 12819095707) (lf 12819095707)) (node (lf 9445602263833815416992) (lf 1008916274136907848) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121098343) (lf 7453232285785140805654) (lf 8121098343) (lf 8121098343)) (lf 3227993))) (node (node (node (lf 1409392645) (lf 1053942377691824182) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 9150620983040286703660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906463885) (lf 9150593986731289870426) (lf 15906463885) (lf 15906463885)) (node (lf 1859795) (lf 909818389563260966) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 864785690750451736) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 8265006136212335362102) (lf 12953460911) (lf 12953460911)) (node (lf 1777753) (lf 1103489672254357546) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 85232590831888008332066826) (lf 1080989262411497496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 1117015860944044090) (lf 16711622839) (lf 16711622839)) (node (lf 140752589619360) (lf 7453340366678639755276) (lf 140752589619360) (lf 140752589619360)) (lf 3473717)) (node (node (lf 123708011454621) (lf 8265123215508996046876) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042054213) (lf 8634058121173113978952) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411962059) (lf 6493992588950267789338) (lf 131407411962059) (lf 131407411962059)) (lf 3391851))) (node (node (node (lf 188423) (lf 963880280748900424) (lf 188423) (lf 188423)) (node (lf 1351106279510458404) (lf 8043645206227906461748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 9150639026026098540640) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 855785096081817648) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 900819985864507416) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 1080963973643927606) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 1103500669115629636) (lf 66526963769417) (lf 66526963769417)) (lf 3195157)) (node (node (lf 1946378261) (lf 8264952078723155656732) (lf 1946378261) (lf 1946378261)) (node (lf 12685058205) (lf 9150485886046581620800) (lf 12685058205) (lf 12685058205)) (node (lf 8634112179769926238370) (lf 7453205263087864905748) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3350935)) (node (node (lf 11476983971) (lf 9150638988642703196188) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 9150639012831959007304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 909811792493494298) (lf 15906676909) (lf 15906676909)) (lf 3408249))) (node (node (node (lf 80999653353768227677749252) (lf 136348770959444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 1035926877187506228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586627) (lf 134702523580428) (lf 6107586627) (lf 6107586627)) (node (lf 2105581) (lf 972886383511928902) (lf 2105581) (lf 2105581))) (node (node (lf 99516339626131) (lf 109956800512024) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 9150611981338590085174) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107521051) (lf 7453151215494289850380) (lf 6107521051) (lf 6107521051)) (lf 3326235)) (node (node (lf 846764701413179532) (lf 981870486714007580) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 175926223028272) (lf 9150566950839874437184) (lf 175926223028272) (lf 175926223028272)) (node (lf 6912794663) (lf 882806691967041556) (lf 6912794663) (lf 6912794663)) (lf 3342663)) (node (node (lf 15369347237) (lf 8265006130714777223212) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575865442498) (lf 1053965465221333076) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131407411994831) (lf 828753601907441700) (lf 131407411994831) (lf 131407411994831)) (lf 123154631229464)))) (node (node (node (node (lf 1138821) (lf 1008900883859898412) (lf 1138821) (lf 1138821)) (node (lf 12416589991) (lf 8855419034664868462636) (lf 12416589991) (lf 12416589991)) (node (lf 12175328519692063694858) (lf 9150593984532266614870) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974899) (lf 7453277330577507614758) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 1117021359777448042) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 8634112153373526245428) (lf 12819226791) (lf 12819226791)) (node (lf 103367511405016791359471638) (lf 1103478676735262756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17248952545)) (node (node (lf 117659959222418) (lf 1117010363385823256) (lf 117659959222418) (lf 117659959222418)) (node (lf 135801968320663) (lf 128649974677562) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913148743045081579550) (lf 7453232280287582666764) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326251)) (node (node (lf 35736342732825) (lf 963856087936303132) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 1080973869248577608) (lf 5033746499) (lf 5033746499)) (node (lf 7584129097) (lf 7453277321781414592534) (lf 7584129097) (lf 7584129097)) (lf 3277151))) (node (node (node (lf 4630683653) (lf 9328820282) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 8264961099116549947444) (lf 129204361732267) (lf 129204361732267)) (node (lf 15839346828) (lf 8855473103149164445786) (lf 15839346828) (lf 15839346828)) (node (lf 2040053) (lf 7453277332776530870314) (lf 2040053) (lf 2040053))) (node (node (lf 10805715085) (lf 1008900880973791256) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 8043681236124437119030) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603545) (lf 134702523875376) (lf 48934106603545) (lf 48934106603545)) (lf 3195149)) (node (node (lf 120407194837147) (lf 1080992560946429976) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 1080990361923141690) (lf 16711688377) (lf 16711688377)) (node (lf 6778806307) (lf 5903633724897170210836) (lf 6778806307) (lf 6778806307)) (lf 3408183)) (node (node (lf 1008911880453079196) (lf 9150566931048665137180) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11953940565910645915652) (lf 8486511190180933402696) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1071986469458690218) (lf 7453232287984164061210) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3162479))) (node (node (node (lf 1646737) (lf 1080973871060746312) (lf 1646737) (lf 1646737)) (node (lf 97318390292621) (lf 8855301945472603127860) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 9150621013826612281444) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023607) (lf 7453340386469849055280) (lf 2023607) (lf 2023607))) (node (node (lf 12013756563) (lf 1035927976698888216) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 8265123229802647207990) (lf 12148170899) (lf 12148170899)) (node (lf 103971162662587912732344344) (lf 134704670638160) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3211543)) (node (node (lf 88521223397525) (lf 8855247889082935050268) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244535) (lf 1026926274868314176) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603336999258325028) (lf 7453223277486374420500) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3522881)) (node (node (lf 1351717) (lf 810742496564248620) (lf 1351717) (lf 1351717)) (node (lf 113812943986883) (lf 1026938369496236116) (lf 113812943986883) (lf 113812943986883)) (node (lf 110620845065368920025317422) (lf 7453232291282698944544) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539321))) (node (node (node (lf 9887652997285959254020) (lf 1117010364661170262) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288719399) (lf 8634040095779488186420) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1103473178103300116) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 972888582535184458) (lf 1941693) (lf 1941693))) (node (node (lf 98966516703378) (lf 1026930672914726936) (lf 98966516703378) (lf 98966516703378)) (node (lf 1499191) (lf 9150666024534118629430) (lf 1499191) (lf 1499191)) (node (lf 14698561690) (lf 8781316788803793485836) (lf 14698561690) (lf 14698561690)) (lf 3277089)) (node (node (lf 4228128799) (lf 864776895999770652) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421873) (lf 8855446067257749012544) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805726941383) (lf 972878684514615316) (lf 135805726941383) (lf 135805726941383)) (lf 3178833)) (node (node (lf 125906229436549) (lf 8043681230626878980140) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528773) (lf 1053967664244621396) (lf 4899528773) (lf 4899528773)) (node (lf 16040911055) (lf 7453250307880231714852) (lf 16040911055) (lf 16040911055)) (lf 774704907143184412))))) (node (node (node (node (node (lf 286725) (lf 963856091493089308) (lf 286725) (lf 286725)) (node (lf 10847144912192639614982) (lf 9150485875051465343020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436416069) (lf 1117019159478976596) (lf 5436416069) (lf 5436416069)) (node (lf 7584210993) (lf 7453340379872779288612) (lf 7584210993) (lf 7584210993))) (node (node (lf 11610988677) (lf 1080983766665396314) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 8855419039062914973748) (lf 7449468971) (lf 7449468971)) (node (lf 5973385237) (lf 1103490770289606676) (lf 5973385237) (lf 5973385237)) (node (lf 140753999085758) (lf 7453367415764194721854) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 30238247673875) (lf 119852807913496) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 963880277192015930) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 745557) (lf 5903651734897633214476) (lf 745557) (lf 745557)) (lf 3162407)) (node (node (lf 4228112407) (lf 8855301932278463594524) (lf 4228112407) (lf 4228112407)) (node (lf 106115557105825) (lf 8855473088855513284672) (lf 106115557105825) (lf 106115557105825)) (node (lf 1071983720075411622) (lf 6051225692985136201750) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391829))) (node (node (node (lf 1335435) (lf 981883684142137396) (lf 1335435) (lf 1335435)) (node (lf 1515685) (lf 8855446056262632734764) (lf 1515685) (lf 1515685)) (node (lf 14698504387) (lf 9150621006130030886998) (lf 14698504387) (lf 14698504387)) (node (lf 2023669) (lf 909828290939273254) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 1008892084880637976) (lf 1695903) (lf 1695903)) (node (lf 62126769446929) (lf 9150666023434607001652) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116066455) (lf 1103500666968145956) (lf 135804116066455) (lf 135804116066455)) (lf 3219847)) (node (node (lf 48930482233367) (lf 1026943867054456856) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651826838) (lf 1026940568519524410) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510223393) (lf 7453250294686092181516) (lf 6510223393) (lf 6510223393)) (lf 3211569)) (node (node (lf 87046201075363972919820304) (lf 1053928081825890332) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624729795) (lf 8486466154184659615816) (lf 13624729795) (lf 13624729795)) (node (lf 1621361844068057160) (lf 909809593470238742) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3424613))) (node (node (node (lf 1613957) (lf 131950724382778) (lf 1613957) (lf 1613957)) (node (lf 1053936882281627786) (lf 98961684119604) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465223) (lf 8634103170363527299168) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 7453367404769078444074) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 98961684070424) (lf 1204243) (lf 1204243)) (node (lf 16174817457) (lf 8855337975369133785142) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882073) (lf 134703731900490) (lf 66526426882073) (lf 66526426882073)) (lf 3162383)) (node (node (lf 981871590655615114) (lf 8264916049926136627228) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1414164371814629402) (lf 7896107289032050409536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 6051225691885624573972) (lf 15369789635) (lf 15369789635)) (lf 3440955)) (node (node (lf 2617548835) (lf 9150593952646429409308) (lf 2617548835) (lf 2617548835)) (node (lf 15369576645) (lf 8634103157169387765832) (lf 15369576645) (lf 15369576645)) (node (lf 15906726117) (lf 7453277323980437848090) (lf 15906726117) (lf 15906726117)) (lf 3359091))) (node (node (node (lf 352267) (lf 125351037140999) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 8412616116499787612212) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 9150639029324633423974) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 206716307161176) (lf 891817192172601406) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 29139004497941) (lf 131948912001048) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347856916) (lf 8412724203990356328502) (lf 169328347856916) (lf 169328347856916)) (node (lf 136904298930377) (lf 6124985642184786214924) (lf 136904298930377) (lf 136904298930377)) (lf 3408153)) (node (node (lf 103914654638229) (lf 8264961085922410414108) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575599) (lf 8043744292016778559552) (lf 12953575599) (lf 12953575599)) (node (lf 1099004218327990436) (lf 6494019607249497178132) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3260741)) (node (node (lf 10773348927598900822020) (lf 819749695819005996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023060679) (lf 1026940568519524436) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194347) (lf 7453340377673756033056) (lf 16175194347) (lf 16175194347)) (lf 85771235328024)))) (node (node (node (node (lf 155659) (lf 1035913683047514123) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 1026915279752036396) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 8265123247394833252438) (lf 13490512069) (lf 13490512069)) (node (lf 140753663541484) (lf 909817290991157284) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 647185) (lf 1117015860944044043) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 8634085131775761973300) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 134702523662358) (lf 1761367) (lf 1761367)) (node (lf 2105593) (lf 972888576092667978) (lf 2105593) (lf 2105593))) (node (node (lf 84023517546408279781031942) (lf 128649974677528) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 1035937872303685690) (lf 101717107957911) (lf 101717107957911)) (node (lf 696349) (lf 7453178237092054122508) (lf 696349) (lf 696349)) (lf 3309863)) (node (node (lf 10805829783) (lf 8043681221830785957916) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545776) (lf 9150666030031676768320) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584145509) (lf 6272631657866327261206) (lf 7584145509) (lf 7584145509)) (lf 3359063))) (node (node (node (lf 1597603) (lf 100064886734902) (lf 1597603) (lf 1597603)) (node (lf 58826892337187) (lf 8855464070661142249516) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634058124478159274122) (lf 8486511200076538052698) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023651) (lf 1071957877524906022) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 1080949679992307736) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333661712) (lf 1008906378532044854) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9076770979996205891734) (lf 1103500667102363686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3318163)) (node (node (lf 1269787) (lf 1117015860944044056) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 1035951066443415610) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101264032) (lf 855785093665898508) (lf 15101264032) (lf 15101264032)) (lf 3375413)) (node (node (lf 123708011454623) (lf 8265105201110486532124) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 8265123239698251857992) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 6493974574551758274586) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3309929))) (node (node (node (lf 11074183301) (lf 1116998270033264704) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 1080962874132086836) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 8855473106447699329120) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 7969903260431649685546) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1053941275965161496) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 1026920777310175286) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 134706147819630) (lf 66526426865737) (lf 66526426865737)) (lf 3293455)) (node (node (lf 18143888236557) (lf 7379508363183486566428) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 8486403099391829803072) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 6051252713483388846100) (lf 15504007331) (lf 15504007331)) (lf 3244351)) (node (node (lf 11476967587) (lf 8855473069064303984668) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 8855473093253559795784) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974509) (lf 7453340374375221149722) (lf 1974509) (lf 1974509)) (lf 3539315))) (node (node (node (lf 1400971) (lf 131948912214023) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486564) (lf 981883680853753908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 1103472078054785036) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 972885284000301124) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801187861) (lf 1008911876090232856) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 9150593966940080570422) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354006221000) (lf 7010429357724455305228) (lf 136354006221000) (lf 136354006221000)) (lf 3244315)) (node (node (lf 846764701413228692) (lf 9150404801462079504412) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 864796144030826654) (lf 8412697187890150195264) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024039) (lf 7969759133148945661972) (lf 6913024039) (lf 6913024039)) (lf 3227975)) (node (node (lf 125905692565667) (lf 1008900880973905964) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177416278210) (lf 1117012562409111636) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 16175194319) (lf 909815091967901728) (lf 16175194319) (lf 16175194319)) (lf 9328607256)))) (node (node (node (node (lf 548883) (lf 819749699509993516) (lf 548883) (lf 548883)) (node (lf 11879637157) (lf 1116987273641623596) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 9150566962934502342742) (lf 1663051) (lf 1663051)) (node (lf 140753663541424) (lf 7453250308979743342630) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1187979) (lf 1053968763756265483) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 8634103146174271488052) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 1103489671583268896) (lf 52232641372183) (lf 52232641372183)) (lf 17249018097)) (node (node (lf 118209782210711) (lf 1026938369496236056) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 123151745450042) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 7453223273088327909388) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244331)) (node (node (lf 12819095703) (lf 8633977032190565351452) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 1026930672914825288) (lf 1597507) (lf 1597507)) (node (lf 7584145481) (lf 6494019608349008805910) (lf 7584145481) (lf 7584145481)) (lf 3277145))) (node (node (node (lf 2483134469) (lf 1080963975456096310) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 9150666019036560490540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906414733) (lf 8486529214475047567450) (lf 15906414733) (lf 15906414733)) (node (lf 1859763) (lf 909818390502785062) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 900814488306286616) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 8855301946572114755638) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348821) (lf 1103490771766001706) (lf 53332287348821) (lf 53332287348821)) (lf 3547567)) (node (node (lf 85232590957989897477251082) (lf 1117018059967332376) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 1035953265466703930) (lf 12953526453) (lf 12953526453)) (node (lf 1859683) (lf 909804095912099852) (lf 1859683) (lf 1859683)) (lf 3506485)) (node (node (lf 123708011454609) (lf 8412697168098940895260) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953868501719538221060) (lf 8855419050058031251528) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407411962027) (lf 7453223280784909303834) (lf 131407411962027) (lf 131407411962027)) (lf 3441003))) (node (node (node (lf 319495) (lf 981894679258415176) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 8265006135112823734324) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893198023) (lf 9150666047623862812768) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 891813893100847152) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 100061195714584) (lf 10403111059) (lf 10403111059)) (node (lf 3959840803) (lf 1116992771199762486) (lf 3959840803) (lf 3959840803)) (node (lf 53332287234073) (lf 134703462613062) (lf 53332287234073) (lf 53332287234073)) (lf 3227925)) (node (node (lf 1946378253) (lf 8412526031313100505116) (lf 1946378253) (lf 1946378253)) (node (lf 12684992669) (lf 963875879145603136) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 7969714097152671875092) (lf 1876069) (lf 1876069)) (lf 3375425)) (node (node (lf 12013887651) (lf 9150666010240467468316) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 9150666034429723279432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941677) (lf 909811793433018394) (lf 1941677) (lf 1941677)) (lf 3424633))) (node (node (node (lf 9887580933094851559428) (lf 1035945568885194763) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707709976289488437388) (lf 1053941275965423668) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 1103489670241091596) (lf 14698602707) (lf 14698602707)) (node (lf 2105533) (lf 108863999950918) (lf 2105533) (lf 2105533))) (node (node (lf 99516339626117) (lf 963880277192015896) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 8855473083357955145782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909905947) (lf 666609716033650700) (lf 52232909905947) (lf 52232909905947)) (lf 3178785)) (node (node (lf 1302559) (lf 1008892084880883740) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 8412724209487914467392) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 891813891221798932) (lf 61029808136231) (lf 61029808136231)) (lf 3162443)) (node (node (lf 12148056197) (lf 8855301941074556616748) (lf 12148056197) (lf 12148056197)) (node (lf 1646665) (lf 1080987063388209236) (lf 1646665) (lf 1646665)) (node (lf 131407411994799) (lf 7453232293481722200100) (lf 131407411994799) (lf 131407411994799)) (lf 125353654517784)))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 1204357) (lf 1204357)) (node (lf 1450151) (lf 9150566939844758159404) (lf 1450151) (lf 1450151)) (node (lf 99740291233317385788735498) (lf 8486529212276024311894) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 8781442903887011250214) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 1117024658312331376) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 8855473082258443518004) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 134702523777060) (lf 119311441748167) (lf 119311441748167)) (lf 17248952513)) (node (node (lf 117659959279767) (lf 1008926169741606936) (lf 117659959279767) (lf 117659959279767)) (node (lf 7010591510958326464662) (lf 131948912214074) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 6494019602851450667020) (lf 1843297) (lf 1843297)) (lf 3375405)) (node (node (lf 53330676293661) (lf 981870486714220572) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 1117002666804412488) (lf 13356277955) (lf 13356277955)) (node (lf 8121000009) (lf 855785094336987158) (lf 8121000009) (lf 8121000009)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 123154631229498) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 8486322028001467220020) (lf 129204227498147) (lf 129204227498147)) (node (lf 129755929673868) (lf 9150621008329054142554) (lf 129755929673868) (lf 129755929673868)) (node (lf 2007269) (lf 855785095679164458) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 1053936877918584856) (lf 11879456909) (lf 11879456909)) (node (lf 16174686381) (lf 8265042165009354391606) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769431) (lf 1103489672657010736) (lf 66526963769431) (lf 66526963769431)) (lf 3244301)) (node (node (lf 120407060603027) (lf 1117021358502264856) (lf 120407060603027) (lf 120407060603027)) (node (lf 1116998273120780468) (lf 1117019159478976570) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7181492323) (lf 6272568606372032331796) (lf 7181492323) (lf 7181492323)) (lf 3424567)) (node (node (lf 8265006124671624773776) (lf 8412724189696705167388) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940565910847266820) (lf 8634085142770878251080) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1071986469458493610) (lf 6494019610548032061466) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3285391))) (node (node (node (lf 13422952580) (lf 1117002668079775816) (lf 13422952580) (lf 13422952580)) (node (lf 103915460059301) (lf 900818887158333492) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716473473078771784) (lf 8855491123045232099428) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577781975) (lf 7453376415266868084784) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 1080963973643681816) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 8412697182392592056374) (lf 12282388643) (lf 12282388643)) (node (lf 103972048137830297449857048) (lf 5534689831825006821388) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3227927)) (node (node (lf 88521223397517) (lf 9150395794262824747036) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 1035933474257272896) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 125909316706469) (lf 6272640663966070390804) (lf 125909316706469) (lf 125909316706469)) (lf 3547567)) (node (node (lf 55528894275619) (lf 8264952087519248678956) (lf 55528894275619) (lf 55528894275619)) (node (lf 118210990497987) (lf 1035945568885194836) (lf 118210990497987) (lf 118210990497987)) (node (lf 13503521126143666798638) (lf 7453250305681208459296) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3187075))) (node (node (node (lf 9731940485) (lf 1008926172627337306) (lf 9731940485) (lf 9731940485)) (node (lf 4228259887) (lf 8855401024664405458996) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1103475377126588436) (lf 14698569875) (lf 14698569875)) (node (lf 140753864851644) (lf 111063023206474) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 98966046916740) (lf 1035937872303685656) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638307581975) (lf 105558753935418) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698496154) (lf 5682272791614206427148) (lf 14698496154) (lf 14698496154)) (lf 3326241)) (node (node (lf 6375612447) (lf 8043645193033766928412) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 9150593972437638709312) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143297191) (lf 7969885233938512265236) (lf 131407143297191) (lf 131407143297191)) (lf 3211601)) (node (node (lf 8412526040113556504708) (lf 8265042159511796252716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 1080989262411497556) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911023) (lf 7010555471708161441828) (lf 16040911023) (lf 16040911023)) (lf 810733704162213916))))) (node (node (node (node (node (lf 548869) (lf 981870490002604060) (lf 548869) (lf 548869)) (node (lf 10847144912193109417990) (lf 963864884029325356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5973286981) (lf 1080992560946430036) (lf 5973286981) (lf 5973286981)) (node (lf 62129856716849) (lf 7453376408669798318116) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11611119757) (lf 1117012563684425818) (lf 11611119757) (lf 11611119757)) (node (lf 4228243495) (lf 9150566944242804670516) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 1103492969312894996) (lf 48933972254741) (lf 48933972254741)) (node (lf 17181884606) (lf 7453376422963449479230) (lf 17181884606) (lf 17181884606))) (node (node (lf 47832447000599) (lf 123151745450008) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 981894675969933370) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 745501) (lf 6051225687487578062860) (lf 745501) (lf 745501)) (lf 3211559)) (node (node (lf 6375596055) (lf 9150449837458353291292) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 9150620994035402981440) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108012517094375590) (lf 6272586621870053474326) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473749))) (node (node (node (lf 1597579) (lf 1053941278180196404) (lf 1597579) (lf 1597579)) (node (lf 1515697) (lf 9150593961442522431532) (lf 1515697) (lf 1515697)) (node (lf 15772246211) (lf 9150639020528540401750) (lf 15772246211) (lf 15772246211)) (node (lf 2007267) (lf 101166210482214) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 1026906483658555416) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 900819985864540214) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108004270019068102) (lf 134702523793446) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227907)) (node (node (lf 48930482233365) (lf 1035951066443415576) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653868811560468630) (lf 1080983764853276730) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287299617) (lf 828759097855049740) (lf 53332287299617) (lf 53332287299617)) (lf 3244337)) (node (node (lf 87046201075363972919787536) (lf 1080949679992766492) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161600707) (lf 8634040106774604464200) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 909809594409762838) (lf 1925227) (lf 1925227)) (lf 3457381))) (node (node (node (lf 10000375941) (lf 136348770959418) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 1008905279020417076) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6376005711) (lf 8855464099248444571744) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 7453376411968333201450) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 1008905279020367896) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 9150485880549023481910) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332425) (lf 16443179088) (lf 53332287332425) (lf 53332287332425)) (lf 3211535)) (node (node (lf 981871590588432522) (lf 8412490002516081475612) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414164371814563866) (lf 8043681241621995257920) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789603) (lf 6272586620770541846548) (lf 15369789603) (lf 15369789603)) (lf 3473723)) (node (node (lf 2885984291) (lf 8486529180390187106332) (lf 2885984291) (lf 2885984291)) (node (lf 13490495621) (lf 8855464086054305038408) (lf 13490495621) (lf 13490495621)) (node (lf 1941739) (lf 855785094605422618) (lf 1941739) (lf 1941739)) (lf 3391859))) (node (node (node (lf 614411) (lf 125351037141003) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 8486403092794760036404) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716473473078722576) (lf 9150666050922397696102) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1153058410315284696) (lf 909831590682116158) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46731190542357) (lf 136347495383064) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 8486511180285328752694) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1117015867454570696) (lf 6272559594774731063308) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3490073)) (node (node (lf 103914654638221) (lf 8412535038512355262492) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575583) (lf 8265105220901695832128) (lf 12953575583) (lf 12953575583)) (node (lf 9003074083391570215076) (lf 828755799856988180) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342661)) (node (node (lf 11611185315) (lf 8264961094718503436332) (lf 11611185315) (lf 11611185315)) (node (lf 127008023044291) (lf 1035947767908483156) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507192090831) (lf 891800692518862880) (lf 132507192090831) (lf 132507192090831)) (lf 94567328481304)))) (node (node (node (node (lf 286731) (lf 1053928084040663068) (lf 286731) (lf 286731)) (node (lf 15503646887) (lf 1035922479140995116) (lf 15503646887) (lf 15503646887)) (node (lf 14564270279) (lf 8412697199984778100822) (lf 14564270279) (lf 14564270279)) (node (lf 1153054011731837104) (lf 8781559996377811468324) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 385035) (lf 1117015862219309152) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 8855446060660679245876) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 1103489670912180246) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105585) (lf 111056983294026) (lf 2105585) (lf 2105585))) (node (node (lf 100615985488019) (lf 131948912214040) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 1080973869248479290) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 6272613637970259607564) (lf 53332690034775) (lf 53332690034775)) (lf 3326247)) (node (node (lf 12819112095) (lf 8265042150715703230492) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545760) (lf 963880277192114248) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121016421) (lf 7453223278585886048278) (lf 8121016421) (lf 8121016421)) (lf 3178841))) (node (node (node (lf 873787397950750852) (lf 100064886947894) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 58827831877675) (lf 9150611975841031946284) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906463941) (lf 8634085152666482901082) (lf 15906463941) (lf 15906463941)) (node (lf 2023635) (lf 7453340380972290916390) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1116978477548142616) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 864791189650931766) (lf 11879702701) (lf 11879702701)) (node (lf 1108004270018969750) (lf 1103512761730449446) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3350935)) (node (node (lf 50031738724379) (lf 1035953265466703896) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526455) (lf 1053965465221333050) (lf 12953526455) (lf 12953526455)) (node (lf 140752589619360) (lf 909828289194442764) (lf 140752589619360) (lf 140752589619360)) (lf 3391797)) (node (node (lf 106113677893777) (lf 8855401011470265925660) (lf 106113677893777) (lf 106113677893777)) (node (lf 8338874188302428700867) (lf 8412697192288196706376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545428901930) (lf 7453205266386399789082) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3342697))) (node (node (node (lf 13221666949) (lf 109960491597896) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 7379562419573154644020) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 9150621011627589025888) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 909820589526040618) (lf 2040055) (lf 2040055))) (node (node (lf 10403094675) (lf 1080962874132037656) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 1035927976699134006) (lf 3691421747) (lf 3691421747)) (node (lf 48933972287513) (lf 1103490773510832196) (lf 48933972287513) (lf 48933972287513)) (lf 3326223)) (node (node (lf 2214830107) (lf 810733700471226396) (lf 2214830107) (lf 2214830107)) (node (lf 12953559197) (lf 8633977051981774651456) (lf 12953559197) (lf 12953559197)) (node (lf 15772442819) (lf 6272613642368306118676) (lf 15772442819) (lf 15772442819)) (lf 3277119)) (node (node (lf 12013838499) (lf 9150620974244193681436) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 9150620998433449492552) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 7453367395972985421850) (lf 16175177901) (lf 16175177901)) (lf 3252619))) (node (node (node (lf 1663115) (lf 131948912214027) (lf 1663115) (lf 1663115)) (node (lf 8707655931444491223180) (lf 1008905279020630068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 1103475376589717516) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410180837560) (lf 909835988728627270) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 46732801122309) (lf 1053947873035026456) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973625493) (lf 8486529194683838267446) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354476007624) (lf 7231790286609372577804) (lf 136354476007624) (lf 136354476007624)) (lf 3277083)) (node (node (lf 846764701413228684) (lf 900805692213379100) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1581121) (lf 8486484164185122619456) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 7010555462912068419604) (lf 7449927751) (lf 7449927751)) (lf 3260743)) (node (node (lf 12148121765) (lf 7379562415175108132908) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575462789314) (lf 1026943867054456916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16175194287) (lf 972865486348484640) (lf 16175194287) (lf 16175194287)) (lf 9328820248)))) (node (node (node (node (lf 548899) (lf 94567328596012) (lf 548899) (lf 548899)) (node (lf 12416508069) (lf 9150548925446248644652) (lf 12416508069) (lf 12416508069)) (node (lf 12175256455500754599946) (lf 8412724221582542372950) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140753663525040) (lf 8781415882289246978086) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1302673) (lf 1117019159478976523) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 8855464075059188760628) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 1103492970118201376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249018081)) (node (node (lf 100066162565266) (lf 1035945568885194776) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015642742935) (lf 125351037141050) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913153249393756454942) (lf 6272640659568023879692) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260715)) (node (node (lf 855771900802187414) (lf 8855337961075482624028) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4765294659) (lf 1035937872303784008) (lf 4765294659) (lf 4765294659)) (node (lf 8121016393) (lf 7453250300183650320406) (lf 8121016393) (lf 8121016393)) (lf 3342681))) (node (node (node (lf 4630618117) (lf 1116992772475125814) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 7379517383576880857140) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15839346884) (lf 8855464095949909688410) (lf 15839346884) (lf 15839346884)) (node (lf 1728691) (lf 828759099868315690) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 94563637493784) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607919) (lf 900819986669961270) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106603593) (lf 1103492970789290026) (lf 48934106603593) (lf 48934106603593)) (lf 3383707)) (node (node (lf 85232590957989897410068490) (lf 1080990361923141656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184565) (lf 1080989262411497530) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913040483) (lf 8781559983183671934988) (lf 6913040483) (lf 6913040483)) (lf 3522869)) (node (node (lf 864779649745649808) (lf 8486484144393913319452) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11953940559313576148996) (lf 9150566955237920948296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407411765419) (lf 6272640667264605274138) (lf 131407411765419) (lf 131407411765419)) (lf 3457387))) (node (node (node (lf 581639) (lf 1008916274136809479) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 8486367063997741006900) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714443) (lf 8634112179761805312100) (lf 16040714443) (lf 16040714443)) (node (lf 2023655) (lf 909828291610361904) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 1008906378532012056) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 8486466144289054965814) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769369) (lf 1103500669249847366) (lf 66526963769369) (lf 66526963769369)) (lf 3326229)) (node (node (lf 18143888187405) (lf 8486313007608072929308) (lf 18143888187405) (lf 18143888187405)) (node (lf 864795044384964764) (lf 981890277923520576) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6778806309) (lf 6272631656766815633428) (lf 6778806309) (lf 6778806309)) (lf 3408193)) (node (node (lf 15235113123) (lf 810742494819418156) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 981902372551442516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 7453223284083444187168) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 9887652990688889487364) (lf 1080981567642140758) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 1080962874132299828) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 134699570298892) (lf 14430134467) (lf 14430134467)) (node (lf 2007277) (lf 1071965575314260038) (lf 2007277) (lf 2007277))) (node (node (lf 810733704834072708) (lf 981894675969933336) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 9150620988537844842550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909840411) (lf 7969660049559096819724) (lf 52232909840411) (lf 52232909840411)) (lf 3211553)) (node (node (lf 2214846491) (lf 1080949679992553500) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 8486511185782886891584) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407143526599) (lf 909828289731313684) (lf 131407143526599) (lf 131407143526599)) (lf 3195211)) (node (node (lf 15369412773) (lf 900814489111822380) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453701) (lf 1117015860944044116) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943823) (lf 828755800930730020) (lf 16040943823) (lf 16040943823)) (lf 128652189450264)))) (node (node (node (node (lf 1335429) (lf 819754097556504628) (lf 1335429) (lf 1335429)) (node (lf 1515687) (lf 8412724198492798189612) (lf 1515687) (lf 1515687)) (node (lf 13893198019) (lf 8855464093750886432854) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 855785095410728998) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 900805692213133336) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 9150620987438333214772) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415303) (lf 1103489671851704356) (lf 135804250415303) (lf 135804250415303)) (lf 17248821441)) (node (node (lf 963870386419851410) (lf 1026940568519524376) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651925158) (lf 136347495596090) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018385) (lf 828755799320117260) (lf 53332690018385) (lf 53332690018385)) (lf 3440941)) (node (node (lf 53330676293657) (lf 1008892084881096732) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624713411) (lf 8043744296414825070664) (lf 13624713411) (lf 13624713411)) (node (lf 8121098313) (lf 909828289865531414) (lf 8121098313) (lf 8121098313)) (lf 3342687))) (node (node (node (lf 1155205) (lf 125353654517818) (lf 1155205) (lf 1155205)) (node (lf 783720904639398026) (lf 8633895980591412068404) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15839297676) (lf 9150639022727563657306) (lf 15839297676) (lf 15839297676)) (node (lf 2007221) (lf 909828291207708714) (lf 2007221) (lf 2007221))) (node (node (lf 1319057) (lf 1080958476085461016) (lf 1319057) (lf 1319057)) (node (lf 106114751766673) (lf 8412616117599299239990) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 1103500667773452336) (lf 53332287348761) (lf 53332287348761)) (lf 3260685)) (node (node (lf 120407194820755) (lf 1117024657037197336) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576050203) (lf 1117021358502264890) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181459523) (lf 7010438369321756573716) (lf 7181459523) (lf 7181459523)) (lf 3522871)) (node (node (lf 1008911880453079184) (lf 8486511165991677591580) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490495683) (lf 8855446071655795523656) (lf 13490495683) (lf 13490495683)) (node (lf 1062978719843958954) (lf 828755800259641370) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3309935))) (node (node (node (lf 1138699) (lf 119856096297044) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 7896107282434980642868) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 9150639028225121796196) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781943) (lf 909823887121399856) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1116992771199516696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8486484158687564480566) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509769) (lf 5682263784414951669772) (lf 123709622509769) (lf 123709622509769)) (lf 3277079)) (node (node (lf 103914654638235) (lf 7379517370382741323804) (lf 103914654638235) (lf 103914654638235)) (node (lf 11732417495893667069982) (lf 1053947873035190336) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 130307497435301) (lf 828753600833699860) (lf 130307497435301) (lf 130307497435301)) (lf 3178821)) (node (node (lf 55528894341157) (lf 8486313016404165951532) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007083520195) (lf 1080981565829988436) (lf 127007083520195) (lf 127007083520195)) (node (lf 13503521126143398363182) (lf 7453277327278972731424) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3219847))) (node (node (node (lf 10537279629) (lf 1026940571136852058) (lf 10537279629) (lf 10537279629)) (node (lf 7449485359) (lf 8265123228703135580212) (lf 7449485359) (lf 7449485359)) (node (lf 981902380672499858) (lf 1103478675661520916) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248936127) (lf 1071967774337515594) (lf 17248936127) (lf 17248936127))) (node (node (lf 810733704834072708) (lf 1080973869248479256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65425170161687) (lf 1008911876090232890) (lf 65425170161687) (lf 65425170161687)) (node (lf 120410617757850) (lf 6272568601973985820684) (lf 120410617757850) (lf 120410617757850)) (lf 3522851)) (node (node (lf 2080595991) (lf 8265006121918684200988) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 8486529200181396406336) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805189808295) (lf 909808493958610964) (lf 135805189808295) (lf 135805189808295)) (lf 3244369)) (node (node (lf 1368103) (lf 8412616112101741101100) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1117018059967332436) (lf 5436416071) (lf 5436416071)) (node (lf 8855513644349823500462) (lf 7453277329477995986980) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 819740903416971292))))))
set_option maxRecDepth 524288 in
private def p29006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ce412482a90c1236927c0c18100aa0bf47c04f459b763d147eec0b71c653d166c980cb0302385419f806504fa3d140a481310dde1ef438b8239038e37d41128e249e8b02e413e8f391e8a092438987df0e4a0aa47edc6091c653f667df84470a461b143ee86f50ef6069c15184629e8b01940348239046e071c1248f451be93f5e031814902c604c40648d408e971c4c3ef874b06c13f5611c87150f9e1c2478c4fd3888e392a7bccf7904713f462f2868f0d113de67bc86ee9f331e7436080768e9b0a1c02a81811f321d3478c4f8b9f161c327e7c28703020cfc78c83610e9b1c243e7874c9f9b389417e8d9e8ef31d4c3bc46e98fba1ba27e5c7cf0fbe1c0c384872503c6080c7e4c58d05513f1e0c680a89f8b0e741e646a58d4a08e2752c06d1d493f0e12880af1e2d3f0656f8ae10b1a2b727b7c0550405145e28b80931ede1e6a7dfc0b7088e024a7dec22504d91b2e36580929f77137c02e4f9580aa3e52103c05505fa081a7dcc1c504013ede15980a8856b0ad40544fb585fa3c627cec0931f3a1b127d9c149036d3ea61cd80931f521b1a7d8c06900de10ea103c20701253ebe1408f189f5b1dac3bbc7df0eed3eae06181b89f531f7c3bb84169f4f147422f4f2f81263cbc085442d80de10b27d2c77b08bd3e8e14780a89f43181c23046cf8d9e024a7cfc5231f0d3e763ee877b08c13e6e12582a69e3b1b1404947e19e3a080a3e3c7e10f8e188a7ccc33f06b93e5e1b882aa8e53148c23242078e52081a3a7c7bd0e9d3e56065817f00ca0cfc17e81311f021b743764f938f3a1c627c6c18100c63e327c8c7cf0ec53e3e0668f5e8ee71d4c3b94f8d86ba04c43a8c7511f171e743784f3b9e76024a7c4c6c701251aa619f80930d5204c275ac0931d6a117a7c3c09308ca3ad675a86c49f0b0a4c3064f83921a0de27c0c0cb021108ce19f82329eff01941194f7d812614440d247438fc21d0a7bdc6dd0df13de63de87169eef1e0c3a986c29eeb01cc7b9c7190f3a1b027b8c069017a09847a2490d8faa1d62357c6af0f0522ae45580e501d62692455c90d01da22aa7b7c7bd0d951f563eb87d49edb1b3404947858fc21e127b5c12105c93b7616882e48e231c4476e82a69e833d0478c475586e61d063aa87409ed3085418f4f679e060b8a7b2c1b307213d8e16882e29e2702ec7894f6181723ce27afc1950622045a7aec37d1eb702fc0db4f5385a23d4a7acc2350d4b024c35287129eaf1f3c3844f5580a6024c797810c9ea70b8c7a8cefd06893d3e3f187409e9b0e7c21f4f4b80c2094403b4f498e263cc41544f4780823b4a35dc7df0d753c5678a82a89e8b01240444f4380ca01540e48f371e8308d43838f3f8fbe1c4a394c7290e113cf602a8f369e771b143ee86b89e7301a401f80888d5f024c35786ce8d931b24049476d8f9e1db279bc1c904053cd60b181b69e6701cc15386bb1e631f7c39246dd8f9e1b72797c6dd0e531f3c36446ad8d5a1ca2789c06902c63c4a36cc7dd0db11a8602986a09e5b1ef43774f2b82fe0422794c29b06453c9e3ee87048dd71f7c37547698fba1da2792c0930d531bac352c7df0d8d051603581448d43032c04986c50d8e1b2435086a50d521bd437586dd034604cc287810a9e47033408b46df8dbe1ef438546d38fbe1b4a74fc2d11d3e1f443f187c49e3701b478d4f218d5a1c3278fc1b30a611ece3f087b29e3b1c3404986ad0d993c6e14b8242828f01ac0a34f19839208020a3c0d5028d3c5e1538f1581261c8c3ee86c49e27011c0444f118a0a27da787c1f71bcd3c3603581468e7f1a3c2f586848d6b1ad439f4efd9dfa1d0277bcef7143d3c2e03f843e9de73bcc3a04f0985a23c1e33282e51e071f4c397c7e10e5d1e3631f8f028d6f1e3435b87d10cc93c161a9867c9e070b5c1794f018c761a5433441cf839e00ba3aac6b70ea93bfe0cf83748e731d54398c7e30e711ac639883750d621d6277ec7e30e593bee16782e49df3041c1824ef78a1228323e4c7c90c453bd632786848dcf037406d86388d671acc3734ef38fc61f42778c63b0ccd3bbe3f1878c9ddb1f5c39842b785920adc0544eeb805200ac2a94ee983ae0a6412044998c9a12fc08384989dcf189c7534ee5852e08fa771c29504813b862e38429086d3ade346866884bb073412e823e9bdf11143048eb69bd301bc22a83a50859379e31f833506960bc2200c4011bd20ffc6f74401881210046f3466f8d2e19ba76fc2a90e0a3b763ee87229db71a4c76cc34d0cf93b5e04d80a503713b561f6865d07d53b4e05f805c9da3001c0018001088a0ff424983d302163b3e3b78ecd8f7a1b7a0e8c0a1005d073e0e781d10c7112a632e84a908aa0fb2765c45507d53b262e685d514593b1e05f818d036d3ade003800107fe0f4c75b84609d8b1a643374ec3817e06340dc4ec1817e104402e41c1819a03e20ddc1c1012e06ea75fc4e50cdd3af631d864f0cd53aee1c280c305953ae622f8eb78ed23ad63ee877a895f12bc31784a89d6718fc0fb85689d631a7c33e4eaf8c8e135c3324ead8baa18a4755c3550cf93aa63148ea7869e19f2752c29904853a8e0e9823e8f471f843d14ea18baa19f274fc5390c453a7632284c50cc93a6e74d8bf50972306274dc4bd09922f7a74cc6470cc93a5e169835b06853a560e982950425) (ReplayFast.packedGroup 6 0x18ec75b466f8c7619ba758c5d11d910976036825c9d4718ec76245638c7a158a17ac63f05e90bde31f82f6848f01b4123423f80da08fa120c06d0481090e03682429c9b01b4751424580da0912044c0690111158631e85608ad318f42b445658c7a15922b3c63d0acd0bce31f82f285f318fc17c42f18c7e0bc2334c63b0cd119b631d866c8cd718ec335414380d6050a0a0c06b028138d61d28eca996f01147604135807e058c09a4c878d2219f2049c0931c691c46388823494973c6473348b18ba219f2455c0cd01f91d2e0c68f228e43018c064814b02611c662a7802e8e271ccc384c7c30e411bc62e186ef8d36185a1c4c3890cfa174419a81fc826b02ec0348089036e04d42ea834d04d9080e05d8069067e3cc40a48089037206dc2ea869f069a19f431f8627190e16fc4558a4a826b02ec0348089037206dc2ea82671d61024e3a581351b8a386c71d806303020cfc14381c904721c643ce86f1012634ac10186c71bbe02b40a68f75049e37fc1128e568d8f063408b420380c60314066813102a235c2049ce3b050e018c0e4833f04721c4c3ef86c70302080c6ef80551cbe02d404983d1888e3982101c18d1d42045c0a480c51e6104d63a5827d0dde04d46e1818107a237741b882031c7e34946e1806300aa08947278dfb1fa63f0a362c2251bf5080e6ee83711b86060413e8e3f007e02e46ee80b31b86018c02a805d044a37ec0e28203019a393c38481491fa6024c3f086c50ae61f7472386f5081e06942908e4c8e1300fc05c8f3901ee0d442ea826c840700fc1128dfb038a02e402e8ddd0166370c0318d6b019200e410182491e7205b433d8675069e393c6ee8e4b0c2e14c4304852316f5199e271866687a30604031827d017e063408e8117003a031406b80cd00ba0f446928e3f1ad600cc05780bf196e08946fd81c504a2080c1b781b711620d4c17b43d19d42059c0c68117003a033406b811d1c7e02fc02e8cb7044a37ec17b88b1071219f472586090b8e10d42e685d11c8a156462e420380aa0a9c78b87270f9e1a9c38187090032078c10183d10ab2391c2068e44916306fc19e869709be199e329866685df015438a8fcb0e2504d613e8065039222c409a82ef1a1a36bc12682350e261f7c3928f3685df072413e82ef1a5e3784057824d029a3dd27ccc24d1a5d3df606280cd1e623de67bc814d029633ca7bccd1102a2354a177c1c905de093412582251a290bbe13e8065067e08e438987df0e4a1c543e787031e6e34440578f7502a20bbc0208d529eeb019419f82390e321e743608f31000601ca79bc27d1e6d0bbe0a48d1102a2354c06680f705c20bbc6eb803503c104d609a8dd59b920724032827d044a36d41258dd5046904d60e4806500aa09f40c0833f04721c4c38c87df0f3a1b1c37b86f11eea04d47bc827d1bc202cc1b881a50126144473e4f798e261f7c37b86c700ca015413e8dd5049608946eb8e0d01660dc47be4f758172052479c82491ba93d066f0814b1aed3cde0598371054d375638987df0e4a375405b80b31bd5375613e82a705520dc46a5c6091bd522c60e4806504fa02fc0c68117018a03346ea88b11a1a352c057824d006608d438987190fbe1e7439286c1054e01cc1b78fb291630724032827d067e3cc411c81490e263b1c3ef8725116234bc0a88d7691630dbc1128383066a09ac45889d7849a092c68a48b1854e22c44eb80af01ca33ca6eac18d022e03140e4827d1d4205247988f370312375279bc27d1b9207240328055044a36d412582350e261f7c3638dd51f7e374a798c06503020cfc7bc81309d4302fc7638ec31e721a7c1a685d51f7a0e32377c27d1c2a36ec0c0833f0dde376c718c37101660cfc13e8e2500ca08946fa81c704961c4411c47639e621c4a377c065031a045c014801d018a035c0668d610dde346c057824d006605447ba82368ddf02fc02e8cab000a3b1c7618f390d3e0d34750400587ea0194655814902ce04c437686ef0f9e1ef43b18717047208dc00b8005038e09246fa822505e607f42aa83c5076e38c23a5c74b1c6b38bc72d8e431c6a373278cc24b044a381271ac0631b1138ce70282251ccd36267338d89016e3a226c4c1c904f60894702824b046a1c4c3ef8e890e4a1824154474b9b12371470d8e3b1b36018c0c0833f050e072417e874b0471362613e85130e0a36246e18d971a4a018c17e870d1b2737ec1128e3e8e1b02bc02a81c504a200d41008f990e19362613e80650392364c6c48d03067e08e438a87130f9e1f7c38187090e4a367c12680af039201541128d8f006a3cdc154858d03c5364e17e81c900ca015413e8d931a1a09347a04d9385fa0724032805504fa0cfc7ea470584fa38546dd8d931a3601940c0833f00a6093411b87130fbe1b1c71a8fbf1c65144e13e8f451e32370c6cb818105fa38fc28986cd816e392a289c0cb00c601547cd870d0e0a1e743ee86cd0dc21bc43918093021a3ee40a481330a26393a7dcc0b91e72092415486091c953e6e02a82251f7237ea78cc27d1f36362417e81c900ca015478c87090f9e1c5411a824b1f6b36d41128dc89f370724032805504fa0cfc11c87150e261c643e787df0f3a1c2439286f11f3602dc7da8da49f370cfc0c0805504fa3c647e682fd1fae08946c58d8f06e23e6a7ebcfd70172)) (q (ReplayFast.packedGroup 6 0x7241128dd70496352c78e42a581260e041524e9186da1964459c29f0d050e0605b800511660e026a9c5731cdd0e0605b8381049638221c0c0bb031e02dc03487bf0ae615c474587111d210a961c082a48fbf0c443ef46c585de08d21c0c00501260e041128d53049200fc05d8f13044a017413c8f191166182401f80bb1e26396c112805d07ea331436282fb1dd21c3c3c18461088e39f278cc1c900ca39e4718cd771b3e05fc0918e7b081e39bc2b98ddb888a1f2a1c0c229039209e47658e3102c608d46ed8f1c854b0e0415288bc9dcb15cc6fac39707a922f605780b71a690a961c080b71bd602dc152824b11663822152c005016e0a94459c2251cf11bc6662867d0ae219fc73f42a5831e02ac114837d1d9622cc0df8167054a37d445e86f1117d37d613685c90b9e24ea459c37d1d9623bc45981670b9209b21c0c09304f200141c0826f1a2209340aac1551e3109be0c7826f044a3e646a9c1c9192f37d478e426f817e0724137836f036e05240e489d71e3a09e4498cdcd1a36182469a4711853e1164054426f80ca32ac388824d1a2909ae137867b04d50e0604980050702354c64b89311ec205a478c824b117a171c33e867f0b7924c60e482490f7e3c747728d6102d209b42e485d30b1a24c26b0c5d504da0d446b04d53839201940c780bb1e26058c124871106de06da1c0c0930702354a78ec2791e9208d26a9cd531baa3c666eb8ee5844a37826eac1c904f2092c6ea82349d7f01941b7871104923d84750c34f02d9396e02480bb04ce393e0b380889bdf171c33e4dd5839209e46ea43819bde001404982491ec2059c718805507011f8630b893a870302ec01f805d07ea063c13c8065198a37d43f0867d070206fc28e8e791cfa119c0c184470d5d390e77486df1dc938c601f80bb0496063c0e4827906fa08940df805d0a3a0fd4704860908ce1dfc7ab82011e7a0bec2b88e0f1c5f0a7c1b64def8126072413c82351e7e1c941548def1beb182473c4def839209e479f8725055208946edcd931b9a375601c82ee9b9b18247044d938c1235fa6c4c6b50c45358602381009a3700d40e380731ee608d2655c0650496071c3884155806a071c11a8f930d820552525c3a3074218e23f1c2690fc2171c45e82a311dd1f862e685c712751f7e08e87cd86da0a7c382c6910d9b1964341409381263892362c03f0176063c363805d0052035c17986c504d219f41c08691037d1b160fe85138ba20c961e28436826b1c0c38a409384f208946fa824b038e3f6c11a8f3f0e4a3f7415440058126001409a8dc51c76396c0e48283067e0bec192420382a21b3209ac203000a144c09a8e431c7e34946ee83711b860534362827b015e00d412887cc8a27024c00281351b86080c692851305f61c123eec237023105560aa80728f9f013407e470d8d7601d2382cd93015e09ec01a81c504a208043838f270d761c8c03982a702920dbc7634513863a0bec031827b044a1c346fd435f9fa6393a11bc661063d080e002809305f60d7c11b800501260bec2898ddd1c8638fc6e1817706e2080a289c5131baa3732366c0c90f91144e0e4827b1dd21c1c79f8239046a0cfc5254237800a024c17d823706bf396c6e28e3b05060cfc0e4832584721c547ab8200863b0c743188324846f00fc05c800501260bec13d81351b86390c289818d00ba0fd4366823706de38fc0df8f9b0a3a1c3c3c18e4b061b182423342379c7e0604101c27b1f361c2c3a7835e826b001413d809305f6072477487071e7e08e411a824b026a0cfc7da413580ca3622002c09305f636ec7178e151c360cfc14180051a36093411b87170e9e0d741b783711bb6389468d80af1c2a09346dd8705044a3b1c6fa8149038e1f3a002cdbb1c5e060470a8283067e386c655809301723d14718803f1bb60634750813500ba35840648203038600141868e248faf02dc7ec46a183061a82388c2790e211f3e1418f748f9b018479947cb80aa1f82254c4a909551f261418f308f8b01547e7423380ca08ca394c4470e511f0e13e8f968f8302dc6f747bf85023d0a3dec63b1d7d04c6031813084030154100407780c201da03dc06100f508d603282348267018c099413780c604da1eac05707a901ce03080728833019c20c43d380ae0f4a1ecc05707b10f5e02b83d6840b0154102420980aa0822086c0530219042e029810a8213014c084441780ce105a20dc067083501d6030807480f3018403c423980ca08e220ec067083908de03282368ccf18ec33347bb8fae1f2239ec7d70e791e963eb87a48d4f1f3c35347ab8f9e1eaa3c9c7cf0f251c0e3e787028dab1f3c36a47a18fba3c723bac7dd0f751d763ee877483971d740e5475b8eba1d6a3a4c75d0e911cde3ae87368f131e843c447b78f861eda3d3c7c30f4d1aae3f186aa8f631f8c3d847538ea61f023d7c7530f5d1e7e3a9879e8f2f1d4c3cb47838ea61e0a3b3c7530ecd1e763ce87be8f5b1e743d6479b8f7a1e6a3cac7bd0f291bee3de86fa8d471f7c35147618fbe1d82380c7df0e01188e3e686228dff1f2c31146ab8f8a188a0e5c6ff0395006635580188d4f1a9c00c46a38d4600621aec33f03020a0c1ae4ee980aa3eba772c0cb00a63caa771c04d01ed1c860bb87209d97063c7ae4ec980da3ba2762c06d1dc53b060368ee49d6f) (ReplayFast.packedGroup 6 0x35ae79f8d6b1f1135fe1138e669ae30a041138e031cd6156401e81349ad7089c73e8d61888e39e269ac2b91ec1325e64b81491a2b22cc14081c900ca01540018d151a660cfc0c082390e2a3cfc36e8f891f021104681818d0fda02a268ac28103923d8412482350e2a1b7415c8ec7044e399c7c08d9e992f22cc00182930502072402a8d15192e34d268ac1491a29356e0c081771bc934ae36e8f809a4b05247b04cab800632ac68dc0a3036d34561578f6099570ac41c38f611a5d325e0328d331a6e0cfc0c084490d490d761b7838706ba0bec3a58fcc93af1a3c33e4931867e060409848ef86fe22f60c781b69167001471247e38b9a19f209ac1c7046a04d40f147e1807e088c7b082630fbf03e408080d105e11f5e2a485be8def0e5c1e945e78bce02a2002c2270007000c0028e568de30bec77446c183460bbe03a86bb0ded001600180051c7d05567b7801707a9024e18c83150c7101e62a185be800b000c6e48093039209ec002824d046a3e4c36080af02aa053403c40058006372400180051a5d06863788f3c800b01a40aa81770166024c13d8003000a02e401f82ef00ba06842b6c34100ca01546cf8195019a045c17d8ee91e423db422080a9053e39fc2248e788683072403281251cf6103c6a98e6f1bb639e2177c3410006024c1778154868302e400181a085df02e41a04003800a000c1778e1b1c7615b46958e1b050237146ef814d015a1a9c1128dfe8d4f093c68d456d9c7607241408d2b044a3b2c6ff8149006a093c11a8f930d8201ea177c00301261a9c2b680b31b86072413d8d0d049a08d41128db5006a0bba362c2d1068515b605986c51a4a0534112856d006a37ea393cf631dfa0d0a2b6c27b044a37ec0e282510ad91b160e480b304f608944eb8f1d0d8a053449846c59a6a1b1468a46a7812609ec00180050d4e370c6868daf049a02bc1128ecb1b6a052468d46a78126000c00281551a4a1a9c6ee4711879a174421d46a7815e09ec1128ecb1bf605240e28251006a15b603986bd0d821c0c7ab86ad03c63f247b740938126385222ec2e30e5e0f463ab837284d30df405d818f0fbe06fa133c26904ce19f21c0c5210922068c7bd810a86bf09ec2b886051dbe3dba001c0050006386c72f80b907a237140318e3b0502015401f805d07ea0d7c6ef8177016a1e843bd845f0a4639821afc0b9007e01741fa8e3b05023714034818f06fa3b2c0df81630a3a1f7c6b88d9b019205fc1af8f3d0e161c3c7668783070211743018e63053e02a41b6845905f6398472e8473892a04321c0c441089202a414f8e6286bf15c42b98e630e223972001c0050006385472580b71b86018c13d8055007e02e402e822507ea37ec3048381049202242398ddd02ee0d7c7ce44738292071430480b71b86018c13d8055031e0df40df8f130a3a1f7c6b584671b2e032401c877f0efa1e040bf86a71eae1bac356813104023dbc09982ab05a6192c2b684731d2e1c6e3a486228703071413d82a90e4e1c0c7ab8f6f0ae6391c2068e45007a0e02001c0031b76374c0e480b7044a36d4362c60911650d060e4803f00ba06641a08249045202240b480690d8a10dc33983930fc51b161df83c508b603f401481fc88b703cc0f4802e868302cc64b426f890e03c20d0c03f00ba055405981770332024c0e4805504f201940d08f6d0f963e4c11a8249011205b433d8437081a354a0d0c03f00ba05541a081a1024e39e473d8445081e39ba0d0c1550682052c01f8093039202cc0cc8ebf02ee0684124808902da08a433d86750fc106860598279046a3c7438b86fb1cf2116c0d1400381720014049815504de3e3c023817700ba08943eb800307ea02cc0e4805504f201940d08f6d0f423e4c3bd8235049638246e68460834314440598e8f088a06846c78e07024a103c70541a18392092c0d08f1c8a23111c2278da51d1604942078e8c8343182474740038292089402e80b300060fd40bb81c900aa14440d04003839209e400180cb1b1e092c36241a1816609e40328f6d0f423e4c37a877b046a068412582a308c23822288c1c904f2144411a824b1c12111c7064511816605dc0e487171e5a1bec09981a30a221c6c2078e8f088a116c70388b384963c723ebcd611ec11c6e74785271d250d0645e8d7e84df02e40e4827904de0d0411a824904961c6a390c8b306d91c6e0598199007e3afc02e8f61044a356c0b68121024e0d4c6c78e0b0622065408e84e306790d0638d878301660d6401f805d044a0fd41a08dcd1c121ca4706434184f21c547ab8f3d0392080432587171e5a1c0c059817700aa01941258cab1e3a066c6c980c902421c8401c81330682078c35383050a6e11cc6c4426f839209e41378235049609243eb47e186a63cac47782a30fc13cae2df85430aa207f23ebc199007e01747b082251c1205b4304867b0cea10dc30b84111c1614cc293892a84df072413c80b302ee0154032822504de3c741258e090fae3832137c27900aa02cc03281771e7e3e2438b86fb1b26052c0d1845b04dd3c9e0e48f271bd7080417d836c9bab193c3414d81891a352e2b583f29a230a947b148bd888e3602152c6ab0e5909be6bf8dd51c1105560498279000a0a941378d11049a02bc0aa426f917a09ba1c0c55903c50a9604982a5070202dc6f543819bc2))) (q (q (ReplayFast.packedGroup 6 0x1a4414081c900d2366c6d782fb0632325a2b6c169000a02340018005011608d40a48d36846b34d4763408b82d2000c04580b51a55022e04580030de205a405588b3000634ac0588227046a0a441bf818f037e14a41b6865b06461a0c31b863505ba0b7c6978cb700d200fc054802f08b20eba11ac0ab011a00fc02e840f0469022e0b488b30116000c2b686a70de3089c6f046a78156089c134837f031e06dc0b1808c84d3088c1348f4702c61c543a645dd892204322b6c2271cf635dc0918d9e8a23021c0b743858aa21c621a0c02b01a2034c1f982618aee15ec31c4203870a0e1c7898163008e09843ef4169840605a211ac2810392354c7338f3d067e177438341698006089c6e480031166089c11183410006022c45980c1046a089c0348169008201741408de102ee15b20b4c23502d20304020805d044e088c6ad86a70182072402a8e671cf2331428886a5081a11246b88e7f0492182a353cd5b02d20304020805d044e072402a838f0ce610dc20685119cce39e473784450d490d061408d2f1bc2380c0a686a6846b03043788227046a340c0b5829100d200fc02e8ea1050207240328e791bc238c40bb8d9b032a11046d242358446030414082271a060a4411a8f790e9508d6681828103920154032803f1ec2017412482351e7e37840bb83410f923e240ca85111b4d340e7a08d9291df0a4416547e18cb61a0a101c20311660a0400182231e8e1f846da835d1a1a00d412781350f7e15642b98dcf081a37423f0c003044e088c459828104d205240b1874b9a5e1a9c701471585021d2a134cf47044e088c06187e104d223bc3a642698502072419f826904720dbc38a8ec71eae340a3a6c2811a66381401a824f026a1efc2ac85731d0a1034743426984d23f343a647e1844e1f82101c003044e3724001808b1166089c1018d6b02e219ec21d4d6b8006022c459822704060524061828100d200fc02e8f19031a34dc148837f1b3611046bf8da49a6f364c4594203818634dc47782029a6f030c140803f1a6a01747638f189a57089c73c43a787520e9c31c46a980ca0a0c354471786a60bc2352c06505060cfc35245dd9e7e08e21aec041044e088c0b481630fbd098e38d83428117000c0458dc283c33f3473341a187160e1433e408b80061bc40f088b300060d740458227011b34bc0588e788117023404581a10e2d05a613181691ec106860b181a0811b34ac113808d1a5e02b46f0408d844e0a440e4808d011602ac1bf818f1ad63b1c111817106aa3aec1b6860105f63ba4383870f1e7e1d4c11a85dd1bb634dc1278e0e9bb717942f687f71b3535ae6b58d9e9a5702ac04587171ad60dfc0c7829100d202a411381c91b3e36bc0df82fb06321a4464bcee90d061c1c2f68f3f192e0b2a0d0c22703923d84124826504c608d438a8f5703410d761ae81e11a2b000c38bc2271bc202d473c435d8e2e000c45981e106ba022c3a58d3301623a223a5c1c9067e08e438a8f571a2a3ba417d874a86bb03840b1835c8e2f22cc00181e101161c5c0028d928407399c0e482028e2f089c7a0822702921c5c6958ec706de34d41348d329a5707246978f61049208d438a8e671a56367a6ebc5ed0d0535860618d609b9b0b5c1784dc5881e01720f0c1e10006370e1138e3e9b77111c3d04d9b832a02a26c7c6591b171a443434203840634ba6b0c18d070e06da3a7c6230d6a0c12305c29305961734305867c8d43171c2df437b8e720dca134c1c90e9a0bec697874b0407080c6bb41e19166000c0f086f1018209a41bd8281044e1d3c3504d418a8615823a7c14d1bc10dee140837f044e0dec76381490d431a9c1118e0286f7063c1bf82811f661a9c6b5874e84d309a4350826906f6366a692c5c3195717942de437b86f605dc0c18dec86f7065414880690152110414081c900ca01543e486c91b4a3d5c1bd8ee905f63c8c0b646a19b36089c655828100ca015469286a11b16369c6a086cb0df6068c2918e789a8335846d346a1844e0a040328de11cfa35843504d25844e0a040e48d25049208d43df87150dba052401f8cab00ba363c6c5814b0fc235026c7c0cb021639f46a98491081e39ea655c17702fe362a134ccab1b36063c1bf81bf0a3a0a44140803f04d201741fa8f270ef6363a6d7c18f06d9369614081c900ca01543648f571bd5363e14880690152110422f8e789aff060c73e4cab995635ae0c7837f05220db417d8e42992f092411a47c980ca01a47b080a9049211047ac41e18006030400181e10de3089c6e441e19166000c64b86f103c20a043538223044e380a3a7c2231b1d07860388281039205240a68f791bca010419f82390e2a1b743818f811b163df411180f71bae0b8401a824f03c11bc638b82810d4e38cc14081c9067e1f2411c80c50e2a3d5c68a86f10d8d1c5e0a4815106bb35fc14081c9067e08e438a87171eae1d3c68a8ec7070e0d746bb4d15844e340e7e68ee8992f325c45980031ab635fc14081c900ca015419f8d6b047132ae1138d9e992f325c4598281039232ac699833f0f923e5411c80c51a061c543638f570de132ae64b88b30006089c6558da51a2932ae0018227192e22cc6558da582c6364e73381c90f9203246bb4c97800622cc64b8d931b37089c6974d939ab6052414081c900ca01547b08249046a) (ReplayFast.packedGroup 6 0x355c17e82171ab91f966848d871b7a370417e82511b6e085c6d8422180d201b403587ff0ffa0b4c11087e5069234246de874504a21fc67768f628fcb0924037801b00da00941178d0b101e36cc03c81fc84431f9404e8095037201bc0368d8f100a041c3f8822f067e203c03c82208fe301bc036806b1b2e13f46cc84f7100d08863fe824900d2006c036802503fa202c0ef8d131bf1000e011801b066a03dc19d8e3b1e7201bc036806b04421ffc3fe87e50c8e0b4c3f887f5045e0cfc40780791016077c7b1872d0e620c14181810703fe2014001816909e6201a3fac7e50ffa008c00d80f7012a01b43f78d4f1a7a3b7409281070e6e35b440287db1f763abc40447f180de01b403587f100f2203c1178d871a8e04846d547f18ffa092400d802500d607f440581df1a8a36a40908d848443008c00d833501ee092479c806f00d201b4012806b1a1e08bc3f88d49044233f468281210fee1fa403c81fd0fea077c68347f1866a04bc6c68825025e008c00d80f71a1e08bc124806f00d201b401288830fe201e407281fd10fe077c6a6814d19c50886126824f02ae36b41108da89a9301a40358cdf049a093c6a482211a893476034806d1a3a05446b24d29849e092c6944d0b80d201ac127824b1a15344e689824d1bf937c61178d0e9b1b01bc03584fc9a1f01b47938d0f029a05446a74d0f9e4e01a40368ce70296343a441c883101d34fe0d9816e9a7737e46c682fd1be134e6070817090473d0469c837d1a7d1fbe69d88230fd203b43f7482381ce03944114d3b8fca1ff407588029a7334e466e814d1a753d0669e833f1a713be63268ef89c7738ec408850d10e538ee1a780690046006c03583351c7536ce034806d00d6341c6d8824d1b653ce604e8023022d3cde15c826a9e6b1a4c3434f1986a23c62799c5d51e3b0d34034806d1e393cc62e782709e5f08bc1a485ad1e571edc3a34f2780d201b40358d091b56055c6a34883825e220a655c06f00da32aa78ec2b904e13c660f782728d6b191c35a4f138e861cea35ac3050cca1ad43ed4d718c7e35c2782c06f00d63a8276fc63f1e093b2e034806b02dd3afe329866a9d7717943094ea188ea1402749c1d503ae18e2747c10108593a36033844d0f413a2e28f85189d13030c743c18f01513a1622c83f09cff0a3412c8e7d839a08fa707c18f1c1d39e60c7829106fe0db2737c04300b9397672e8c08979b16742cc8bcc9cd7164c2cb858f178d399e61e85051809398e2828c409cc3141461c4baf8a0a2eba3e6c18f0f9a06fa72fc5390ab539762828c3e9caf225474c4e038ca6380a725c4590d050c2605d8cf486030c0430d830887530ea4341857707d9391e27b84169c8b0e7421c4e439e5a38fe35f8074826305fc06581309c7703f40b84e0389c2380a719c5d10ac109be01d826e9c6301b414b80a89c37171c2dd4e15818e032c66f4e0f85220db2706c75706e9382e04c836c9c13014c7974e0780a200ba702c6910d05380e34b8ef08ec7152c32f8638854f09e415387631efd37fe228856f07a9047e0c880d5023d374e22a8dd29bf70b5c1a982f29bdb064c14b836c9bd73bb43ac4de5810e05ca6f0c1ef05e1377e34c867c820311d427d40fb8202007407d4ddd8c761a543f1425d853209726edc5c30cf9374e1d283ec9ba31a5433e4dcf85ce187c2ad4dc98b96185a6e1cef10c5a158a6dac73705c536be1d88ee09b4f19842584da58cc20c826cfc69d058a183a6c9c34b03ee0be26bfc69f0a5535de34d867c9ae30d2c33e4d6b85ae0bd26adc7b10e39354e21484fe9a57150c2dc4889885213e2435c547005d21261e2843e90831f4c332480d8c7a22c21a3c34705c916c62a38545005d0d1e30d866480bf017c3488d2b1111017e2d88d2b1112017c435880d068e34dc344434786b221ac40685b11a56222402f806300ca210469b86830c4a21241a34d378bde340e2f6890d912214c2435c50d10d5225e2f780a8912b24341ba4891836206ac0544881833214c2424c5b10e8e1edc44887430eae0d64340867d0c1e0d3c1508373109116c6695888900be16c444b8881085213f468184f88b6316c444a862f09f2220444bc50510d5225644a806300ce0194343868306b2175c2d787b90e9234da2d8c8950b621a1c341845710eb0a7c2ff45b18c8219643278875112e21ac25c86650fa61d0c3d985b09a0718bc34381930d060a7c2fb80a9000a06c429845b180ce01942d8861f1a06210269bc347108134ce16883489a5f07341204d2b8a1221aa68ac7d50f69343615c838c9a07018c03283489123019c03285cb0b86224444a8c978a7216c2459c4570bfd1f7e32c868a8f9301543b8876d1e421b240078f6e8e9b01a405d80a88e9719ec21b4719873a102c1f54361867e0d8238acf4d08591bc635d876a8d4f15242dc466f81aa1b1a2b6c19101aa05021aec5d5087909a6301856f0bb5080e06d8140837b3a8c33781bc82d311d427c40dd819e062c0ad814080f3171403c40058282051406e84f88007000c0028dc2811b030c1018f34811706341bf81be800b001468a8168800b05a4001800501160d7468680b11ba5022e0b480ab000622cc0028269031e0dfc0df86910116033408c852b09be3d1a002c0051b9200140b488b30006022c2b680ab011a06341bf81bf0522)) (q (ReplayFast.packedGroup 6 0xac1e64e4f8176393a68acd150cc93d3631a85869e93150c2e285629e8b18dc19147cd86fa1f327a1c457053216dc2ff4615839218527a0c65908ea129a79ec5990b262cd224dc4b908d6126a735c9050a0e22825e7c59b0b2a167c62d48fd9202164c47e4bc98b1a166c2cc8bce97872f247358bc29e7307141438200838301040e04f378a9a00ba799c399082d3cc62db8e8e9d8b074c7624f27807a10142ac83b68fc31f841b64f0381aa3d7a75fc5c70a9e109c2dc4ebd84fa02dc3048f869d6f012c04444bf897612fc2628bf68c3b06e430e81b69d5f00841f54d078aea341a721c6290c4a12c271dc4fb08591b0601986c09c631c1c7b74e118d2214ca6fec187092a042a6f2c2a306f11ade0b3867c892f191435b84969b9f055c6e74dd780ca07243514dcf815a01d26e0c5cd0ac51b060ab86c09b7b14543cf86e29b6f1e1424546af8d5e118a6dac1c5040136ce1178e969b631e2c39b82e89b5b19143324dab83921f2a6d4c2811e791c9638087249b331f4c3978efa9b2f1dbc3b68ecd0d9200340854d958a82158a256c6330c5a12b22c4c72f05d116162c4862d0b09361e21485b89b0b1754043843e9adf071468e4d6d9f5a105a6b4c39b082d35763588edc9a9f0ccc68f4d4d8b961582378c6f100e9205634c833b1029200e32a8331100535262e9867c88bb0b3c22e4d478c9e1a3477846df84121b7c0864d459c8604ca69fc33901f934f61aa8de49a771cbc1724d398a82161a68fc64f1d6d347613d87ca8e731ce41ba4d178c6618dc0ec4d0f8322342e25081189a130714683c2891edd341601f80b900b907460e883ec99ff11641f64cfd8a921702655c68f1bad31f62f985490b012e2632d8684960313dc09b4ab582fe032c08648d980a6061c7b64877817605740444845875a18e230ac2810411184630886730c2920d621081688c33190c34888771b1e1c1414f86191676211458e85fb0a62224428689768c37137c295461990ee1c146c783590d22190c32286470c36186446c8101025a0d143a387430f6e1d5c41a888191020dd246cc29f0d222364282850710e2300c4d385fb1219236614f869118762fac44285fb0a1a24344dc48778d22190c32286470c822b6443b8c230d0e1a0c1b485fb17be143446c49f5825a105427e48d9921a26ba458c7150875212e3d8872c906b20d456c886316d120d66c78705053e212c431836715ea20d42fd80a9114f06d4298484b9b1e1c1414f85d7170a212c55a85fb0be20dac0548b89160216ac2d68415045e27d404085d50875223e44788b1114e03ac4d048b181ca03b4484488f919225540738a709117236c2c788d8910717ac43ec6570d051e1e33086388c3b1a7c76c455b87661e1c245861d0c42156c3fb82e48f0f1e1c3c587a70e6e373a431c65b06c63cd242fc47509f2374c25848438cf619cc7b2483f831e38c241ec33b100509762a1807904ba16e241dc429087920ce2a0856090631984253482f8bb214f42d5482d86aa1754043827087930f041e4802e8faf01bc03687d6904b194440148238442208c3f68845069a000c034806d057207cc138883f0ce616642c688471026210a3d4cdb50f51208e110806900da3cda405ceed05c51fae110806900da0ae40f7826a8fcf07bc17c42218fce202c41e87eb0441202e284883a8fcf202c3f380030d3e3af4272806f00d2009c00d871108711f9e40587e71046363444348238fd6141c408480b8fce202c410c88f0a1221ca40fc3590e7f195c39f481b86b21a1240cc34b05e1205e1288d1e902b193c33448138ca219a2405c0030c9e200e34c86689003138475f47e78fce2004001880b100614342838d8d10bd201e03780691025200e40388029027171c21d48078a0a3634403480f8b8632aa405c7eb10c61fcc268834f0cc601a4011801b00d605c407e863f1016222c2e387e49017218c036822f1c8213ac782850510f920262e5867c900b1a4c458480180de01ac284850309fa217a3fdc2c50c2d1fd60fb85628fcf20643f3850d0ff51f9e3f585091035000e19d8e3b00061fd47998815066a204c3f382d30c8e20643ffc4d101d63c1a3fec5cd1f611fde3d387328feb000c19d8e3b00d201b440b87ed108a166415c883f0fdf07cc13547ed869a01a403682c11e6103de034806b02e1000e19d8e3b000603dc41647eb869e01a40358d3e8fcb1a4c33e40f7866a03dc110c8010a1a20ea07bc821059e1fb4034806b069e3b2c0d9883d1d5e1f4c3978d3905c9000e19d8e3b1e72000c1a78ecb036603dc4188509105d03de19a834f1d960e1c1be81b301ee01a403682210fca087c3f5825119fe0bf468b47eb9b2a0bf470847e580d201b471c82511a410e262ef879d1ed9088619a834f1d960e1c1be81b301ee01b4110821f1a750886124801b004a07f431e834f07123b2a07bc24900de01a400d806d004a08bc110833f1a5203dc6894221845e0924037801b00da00946858db301ef07f403c8833104e1fdc4458f631e063aba001c3351e72008c00d80f700060e1c1be82210fca1fac3f78d488fd7008c00d80f700d20cfc3f78ced049a35ba3f2c38306fa0e1c011801b01ee0924034806d004a1f9440f87eb01ca31f46738d6504a20e246ab47e58046006c07b806900da01ac3f28d1d0fde339c12888231ad2) (ReplayFast.packedGroup 6 0x200429781b10f99435e32890d58d2e139477850d389ca351a868c6911a6e1a0a867c46d08de2f827c6c4d712113cde0648f8c8a9b197431c854b1e6d08362a6820c85d3077c17450cd8a122f9a3fdc5cd0ff51fde34e87f68f531ea472f42a583be0b3c15250cb83d207d401750c98cbe083c2a583df0b0d431e2e6843e8ec711dc3b150c5989214245ff50c39eee117a860c68f0bd6183281ac75d0d711e8e0b084388907191c81a42e98f46120c24282e8a17f134425c8912872317bc15b8391015142f6167853908d60a92625c825189542ee365879b0a2942e6618850517e9286650c850514150a9632682a5108942de0418172a16b01bc05450b38a122fea172c2cf01d60b92412c33b104942c620a84388cdb138c33650838546420a504c5030a122822857c5390b5941e62849078a15b37a421c50a78a12429a82fc50920bd42ae2848a74a153108427e50a78a062f921d5c457075610b2852c0eb03be156a851c3391a3d42860b6816f008e03f25f4cbe917e5135626a8b9ca13f036408d509d8cae1a1284dc1f70ac9426623b863883f703d40fd82f6a12f0d647f3509587921582849c3330cd942462f6860ca10b1974842420d841a161a847c1cd20b942361f28ff8a117197c84250898b963652843c5cb0ad142161f28586a107067c1bc40199e5a0062840c1f90ad141de83b9030a0ff132426684d111f141f62698bf0a08314142848adaa06740cc820507b878a158283cc503172141de26584cf178141d657684c7158d41ce1678647060541c65ac84d3168541be56584cd157941b6284850516d540c64968901098e2442537ca6f2062140c536505f8a062faa7bed06d1efa417c48884bf17c141b6838906f20d941c65ec8bf709822e4a837c4b9099a2e82537d03114dd41b65e084b7183541ae4918505122141a622b8c5ca0cf14f42ec85aca0cb167c53350639542167c534506194c6167c547505f89ae12f426988f49d97025404e81bf1d9502ee0b68171017606fa82ec28d0481416e339868493af18f42e589d6872306bc1c850598cbe083c2a08582a0af161c2c18fcd88b20faa4e0c5d11f9926964e085090a1626924e0cbf30a1a27026eacdd517d314242818be89bab30bc5f94c5d8d1a37525e2cc5d0b32167c5e24c5d98ba16745e850558546077c22e5053822e12c2828c5d70c1d413632f854d0c7129fe319862f2099254e82889530a0e29fa828c5030a162542827c2cf1e0d4136108858aa097151c0f5856285d30ba472f5049841a15340ec50478a0e29b2822c5cb20111fee34e87faa0872b242818aca97c72f8c2818507133d2f8e5f1850b1339404e15090129fc33f845ab504197da140c5fb503f97ca140c5f7503d8a0a2dca81dc50d130140e6236903788d630524d9c50d136530be2828509185d26ce2828509136540d616787c7108140ce2848505186540c6282850914fd40be24a8cf88f5b1eb43b849598a1a25624b2c50912c940b6167864b0d5540ae1638616a053142c5fb486b8ad2158c1e5886a8fef0b141c642e98fee0ba2813c50b14dd3e167c28616a04b197c19150238a82197c80050218a122df280fc50918a54076075889ea03714244e2501983be3d9e7b38e9892ff14244bf47a38cca1f4c3d1872f1cbe122417450178a12254a80ac695201d404e0cc8378856b0b1c15a50118cba0f94253500f8caa0ccc334500d942a402e0ef8845859e0b8a1d5c3ab1089402634a860c842b36542c282150c21401e2eb8d9ea00b115c05450038c5e13ea160c2c10c2d400610785869feb0af47fa4fff875a154a7fec4570c253fee15e86169ff319742c04ff7808a104a7fac1f304d93fce25c89ac9ecf0b3c7b34ff18cb218e27d9c34d1f6516262c486649fdf16642ce89969fdb16642cd8bd29fd70d346ef4fe986b6395a7f3c68d1f013f963a18d33825a34ca7f1c02b004203f27f0c50316b13f7e31d86970cf93f7623b802e9f073e0c3324fdb8d3614aa7ecc3ad08593f5e348887c9fab1a4c3414f5d8bae3d7268ac6431a2a20ba7e9c4c9099a2ef27e7c6330c5a129a7e6c3c510653e2615c8f888b1316243e94fcb88f218e27e4c4790226369a6f5cdeb06f13e7605b8f9c9f8714146154dd18c7637427dfc69b0a613ef6312867c9bbf18ec6ef4fb9814606fa7dacd331dfa3d8a38dc53d0e353ece15c82749f5f0f142b34fad878e10fa6cccd991d313e6e3dd87b49f33062c0544f978b2e310a7cac1f30ad13e4e0f985629f1307cc13a41d383a60a541234f878132025c123802902813e0632786869eff033c07f4f7d898e132425a8baa9e6312f44814e8b857609d224fc7b7105d0ea624f83a888b707d422d438182fa0e02354c1810d511a960c086a49a53115c79846c1815a1b02689cd291a2511462238e8a86c30a0c1b0426988a209a21a0c4590681126e322849a8117030c0454f4b806a3d2a6ebc0551bad097633d825c9603060c58045dd830e17725e6c58f17993dee05880749d130a447444f798b9a185a119c28304651ca605a87288f8702cc3e14f3388863cca6e7c0331b9d3dd60c681189a1f03546874d93866a364a3dec6970f793d963498f649a57171469548018d2e2002441c68f11053b262da8ec89deb1a3477a4e4d852a3932421c35910853d961b18b889ebb0d645c44f59803a)))) (q (q (q (ReplayFast.packedGroup 6 0x14aa48ac4d11229244e075893e87f300ec1fc48f98cbe0c9a46bc2d1045e0d22452c5c30bca40223f9c5490be216ea333c7f3124a220c495891d11f23fe4441892b0fe6249431d868d201e0ce446b88c70cce244c483846b0cfa472c4948539054a143445d835511494756068802ea3a7083c898c5f10a92195c2c150bd8d260d341b18d0c9ff33fe447cc8f91a3e24b27fcc88312561fcc492891d0fe62494441892b0ce6175445d85c712523fe446386671226077c80788d7217a241a7fcc8f9067224b248ec5991259206e2eb881a91f31fcc49288830b3224aa476c54911c70f942f88ff88ccf16642cd892d0cce23e22c0c5f10b011fce2a085d10ac2241c6ca81db07960f0c4e0915b125618f48e781f71176231c3f9892d0d1a209480788ed11ae0a8c471845c8fe71fcc83f8f670a0a235c48e9131226d47462f88f6491c70d6c47151cf83e6174c2b151cd817e06e2886d10d005d472e2f88c5ca39319643434e1d8b961832142c285050209e470e51c78b32271a8e2c3c5044615a28e1c5d10ad1470606780d309f546fe1958dcca37b178c35351bb9cca15cc70f51b9884a0eba8ccc573233146de14c8246a36b3a5c1ad8754a3671a4c7e98686a363032c08551af869e05ba8d6ce93047d46ae0c98004868b0b4c1a242a7838e092c15351a9824233aa8d3c279055546963b386c2a127195484951a3937e22a40cf8982a34302fc0c681be817702ec0c6816ca24f0354893519f808203f28cec0bf037d466e08e811b012e007402e4d0988aa0e941f947af8ae2342438787af0b4146663e483d5232f004400b87ca9b3f172c6cf516f8b8a45ba718c4530bc1375e6eb8e30a32b19ec30b5193819a046a8c8c195023934ee0758d3a8aaf11ac24185571ecd463e22184608cdb194c336518d8a960f9c2c34a17942e22ec26488b6944f285451384cb1181285e26b84d1141522e645c8a168f33145409986eb0f31462e2e38ddea31315242c1518786960ca46e64f17816e111c78b518580a244828c1cb75230314245ad517f834206da8bec18b02813e8605b8fa0a2f702dc154846122f31e0c3955177830e124488e517588960e6c1e95173819205dc09941d7848608fc0eb85b888e7061c23943f9872e0fe48b8c487076945be2a185baa2d345a43ab516d8bca16ea8b5c3590d0d45a63a1916785a20d1283dc5430b8a41ea5c4c68f17110c0e169835b0605459614c8f899d26091a78fc34d1f110d76043835c83f70d4c0fd4be38d3e3c7a4d9c9b317c5458e34a8f789e9702bc7a5483b8b8e20ea7c0c68d1f0107b62e981ec9bd703347ba4d378d1e34da6cbc0531b2d073e02181ce857f37ac76e42b1857e0ac405451618d2214c27c0c64f0d060a7c7c0515f808201726f0c3511bc1457632b85fd0d09456e2e590c0a2b3158482583c8a2af0d4433e48418c8a21028aacd8b22a7063c3905151836a3f4a8a7c2d1229b039478348978bda225a8a5c42109f13f4e1b3836501511fd62a087f497e73f4c5cc84d317e54526025804f02d5451e034806f08794516035806f09fd12b608984aca287044c255514182260c8a89fc321042e0c9a89ec44d09ee35a2886d077221944ee1ad8372a273172c1e59080a26f197c10790568a8f18d4316832083b3151c0f5820b03b141c632f8586a0df41bc83841ed8a8e07b42b14fb981323ee289ac17302de033c3e750f3809e03f284cc6612131094e11782529097212c2d64fcb84960dca71bc65d1f9537e672690f29bef142451348179c6e205c6fb4d219a2638e469082511bf144860379120a26719d43075131a0ee1e1a897ca510a0a294a4f9c9f10a1227ca879c58521e638d287dc13d21f51e1e23a8786906313bc418512d851a0a4c2dd512b851a08fa894c22f0685449e0c881189ef700dc7bd5125839a0912891c19101aa045a786c1931e1944861cf802ea227444c58484cd1629444e2649112a23f042c00687a0a23b031c085511b86460c7c88ac195023141be83784d322291ac635882e28ea30a0c3a84f37822a0c8a3a8c33f1e6d0d8606489310ea20d8209cc13902da063406f47dd8fba0c7288cccff0c2140de867903717d9445e09d84faa22b2adc55e84c9158d40868108b628f631ec42d6511389a62c0a888c323221f036431c510d8cc23f2a885c5630c6a15142a382f701e703cc017510993fa13244fb510785b20b6c017507785ba0b7c0175031a06223cc26b8b92a063134426488f889ab41dc81884d517ed441609e84fea207198423c82df0c7141d6043843aa0e341d456a44c7a0e22d4c5b184c716f941c683884cd09922d22880c1151b4d43fe2828b2881a303440698638a1fb026c05281be9f27150c2e48f928d4b072435250fb88fa13ea548ca790a122a4287cc1f304e543c6262890e920343c448084cf09762eaa87bcc0b127e12ec61450f58a0a2ed286dc4cd09b2240a503c02321b522e650384b909a222e2503ca07098a22da879c65d0b0543c65f0891109862e72480c901096e246a877c3c70871285e50a8a1709762302876c58f0b322a72875ca3303be2a7a874c39d07dd439e29c85aaa16b115c85a50e59cde08a2871c59118cd43860838da2a1bf141454242f1a1960bc286ec505150d436e00d80fd01ed14be34b852f1b1d4366348852a8ab703ac2ad452f89c2) (ReplayFast.packedGroup 6 0x111467a435f8c0a15c413d87cd00ca003c673835f1ede0a5c124870f04861d4c2d385da8f9b09ec02a87cb1e2a070c0e482491d82339a3bac22519d51b1e206805c84d315bc1ff844504d20f543b686c684d30ffc22282690d8f1dfc7d04269802e181c13f80b70d8e0aa4124856f07fe11147ab8f6f19ca0864671824b19ce3b142d382690eea1dec7d046c787fe111439587831f410df60ba8d2d19c21b1c06a811d19be0604676837d1c161f32696c17702f6337c7818cec9a43341c67844d589aa40c483f84d909a6241a689c4d109ae2fba686c5cf057a09b2513c5051145285e50b8a2699fb129431c4cd9a0ee3692657c475111132a634791c891570e5c6ff40ff809e03fa44ec89d0ae215cc66c489d995e15bc65448939eee1182442c04b23c121fe2f1918890f738246cb8871802a0f4a434c8a9134603ac4ab485585a234ea426d079172520de5cb8505176120ae2828821a0f22eb240bc04f11551fd611787ef854646d20e8c5d10fe9028674c8ef31d2d009e034806d1e31000e6c687fd03a21ff46c680030b32167c01380a10fdd009e013920f10a91fbe00188850b3221fa271c5d1190d0746442850510e102862828868813b1a3c00d402780de01a41e284388037173430640038fde2084001801b004e0094011809d03a202841f984e31a8d02763f78651104a205c41586690fde025440b801b013a20940df806900d605ac0118d3e905719d47654817902e0284013800307d61fbc037806b1d4226ca40bc00307ca02840378069102e351a411c24f049a356240bc71908711fbe00180a1004e1fbc70183eb21ae0fca3fcc5d51d551fbe6c692108f630cac68f473f80de01b467e471d84a608bc3d8871c84d708bc8da422188de40b2082c5d11f61000e0018105201e19cc7d84105820a1cfc13591fd113620743f78847045e08842e5868f0c2d1fbe082873f04d620748fe889b108e08bc034806d043e205a110c221113204148fe889b0142027c03685ff113a17643f78e488e7f0884001810523fa028404f806d0e7e200c16282b91136226442385ff113a207411785d91c9208743f7c5731c2d1cfe111810500061cfc11087ef0b96158c319914524211fbe39f8899013e0254165889d0ba607cc2ca8569078a217239fc09f012a01a4036900f202a19cc33a90f90595088600190230209000e08280030fde150439f91cf04411cfe2a0809f013a0db48e7809f012a1cfc16547ef80060414034806d0ff2174c78f91cf03e6089c31682730cea19a43f747f98446089c04f809504420b2c2e585630c5a3c043f7c09f013a0db40128213106e2134423889906b646ea3f6c6350ac9000e001810504d6486a3a7c5d10ac5000e001810483c317446ca400383c2000a280c2250ac507862e881e089e7087c2c341e18d1a025400d8d1f044a01746e184110ad1000e8fe889b106e027c036802500062134135881d03c2084c10c9089113a0a8c423835b045e38e20f0c003106e078444c85410cae161a135c06900da1fba001c0031a19041604f8025241a48644498837020a2264109858d113a09ac27991f703c321340f0806900da46ec1128d2089e7227404f809d06da1fb490d426ba432224c08288990b1a227404f80250426027441b82c5044e21340f0836d237507861ad8846820b0274011811724321fe441b806f00d215ac280826b0542088c10e822703c23434426884706b646d47328d9d1a5a387c700839b020a375a135d2191126140439f889d0ad602740118117106e01bc034806d00d61d3c124826b108e076c112821903de0b4c0f08d0d10562134171835b0e6639946e38e3d1c3e1e9c2798d6d1cbe1efa3a7c83700d201b440e8847044221341ad82a31c72394c1128d128a03027404f850106da0ae41104501813a008c08b88930b02226c29c865706b21fe441b806f00d648742c386330a0212c4443887b08de1934083921f10460b4c3a7521f813e02741b6521d80d201b410c826b2437027c04e822106d934861358d2110393d363188f4ca433025403780690036351c02e84110871485e1258ce8a42b338c2ac8ceea4271a746b848178432205a906cd4f00de01ac9068899041e41c431985012423221c2828872a41f14144274d6d8736112c1fd8d6d07a934363498221069a3432001c32f0005375e14081c9006a375a2c0c6570a921602906c8930b1a1ff444e486b8ba221aa7fdc6750cf63fea7b8c6750cf60f1421f85691ee23de28e2c5d1238a3de2905cdd3087548262e78dd092eb48244ba850912e14826285850d1629481e23d84f8a40b2d64285897aa037406c4d452038a1614244d05201a402141c2828970a40325cc8ffc50d162547f6036806f00f109b61a881ef04d947ee20a90e6922718ec31f8aa51226302a8fcc4df21b147de3f68220a003189c31283e5200147d633886770c2d47ce2c78936952743b45498593152d47c6063818702153e8e7d18582a3df0af47bc51ed888a117a8f5c7690ebd47a622291e79d7245d2378c0b10de245d2242c48509b5129e33886770c1a3e1431286290152116425351e58a1a264a8f1c0451f89478631e8fc4a3bf164c49951dd97e2135c48551db8992134449351d9935203ac4ae51d789921344495500997fe302c2c68c049ff32ff42c78c029253143453c491d8ce2)) (q (ReplayFast.packedGroup 6 0xc6e13f840685070a2413b80c50052149c22c845719ea33c467c8cf30afa084c17d83ff0506337424a84731d9e45d2141c029051209dc2be821318d6036418d831719da4594141457d8bf6149e1448277004600a404780a9048e339c13c8ce90a4e15f46eb4527858e17fa144cce504f633a4047802304ee3474672828919f60a046738277005217dc123451588ae16cc747445182fa381a1ebc18719f10e0616e8a7f20990a0e1418ce6861b0fd429385dd0619081e22c808f0526000c68e40b384f6004c67080b308b205e402a840f034e15ac1f68dd3072a0e746798cf919de3a343af8f26834f09ec0598179038a3dbc3858f210f3633e422388d90a461d4c0338ce719e616dc71a8de9091a13c428a417b9b2e0f4a047c08f07ea33d404b805d008a1014677408f99ea292c67a85dd02ea11440098ce102f633b40ca819319ba385467c8523034e023c67b84910702042c37187970a1a136a047c3d719e2103c67a801319c233e429185dd08a2023c0188ce502ea029404b8e6f00ba338c0108045038a0fac67787cb051233ec3d687a0834f023c67a85dd07ae33c40188ce502ea025c09291a919ee103c737822719c635bc674417b99ea1774228808f002633841eb8cf10062339402a8175014a025c14386cb0df6081c66e8cf90a461f140d3817b081e12841f58ab5804201723e2c3711ad905ee0bd8cf8840f00c46728cf50bba023c0ba8287040d1ebe0928cf6811f33d42ee83d719e200c467280a500ce018c0478cf319be0e940c8819319ba33b467c8209091a12441f58771881e33da2eec0b50bb911462b583d719e233d40188ce5002633843b8840d081e33bc67b85710a4e33ec22883d719e233d40188ce500aa05d43d08d091d6a1eb61eb8cf1074a00c46728287050233b467381931a511e8667a803119ca01540ba80a319e60e6422f877f0efa1dec7c887770f423c9c20c828104f6338c2d38ce719d2073412c82408ee30f5c67880a507da374c722445180ca019c0318ce719e6337c6848f43032632a21ebc03119ca015467a83d719ba063467080b5088a064466f806302ea065467682870d923d5c3b6809708a21dc402e82fb008a466c677848d0eeb0fdc37b445199ea11141eb8cdd0322337c03181750062339402a818d19c202d40ca8ced050e1b2c3cd86c90eda33e43ba8cf7091e11421ebd02f07ad1dd61fa84111dca33ba3b8c03119ca025c737877087af33d40098ce1016a11140188ce500aa05d43ba8ced0326337c03187ad0f5e1b243b683ff07ad1ebe0188ce504f635b23d6c0310ae633923baccf50026338422280b500623394143857304111dc679c8ce28e4b111c75e4701816617760098ce0861f0c3c67641a58dc61dcc1eb417b99ee05d40098ce1024a148466e8ceb0322087c1138cdf19ca33a4031805506e202cc0bd86f5029e0692203cce90553086c675426988b20fca102c0c31f8d08062218399083100f622c85fe8027004c018c21f19d5004e05f8ce504d200f467b8cb7002633c420785dd1da639bc67380210062338c90a81c90e01004e01e8cf719f232dc677826919ca000c05f857307f60e5c22783d50ee21db4790877f1b52339c14c801319ba3f1c22b8cf519e6356467480b70c12463a009cce50ae600f467b8cb719de0fec1cb8cf9089e0f543b88f211b52339c3b78ecd04d2004c17e8ceb19da0894113818f19c608046744013840a004c239403d99ea101c1348ce5000602fc6d28cf108b21774673803d01523f1c0c7818b19ba33b466f82fd0f8900f61348ce5052633a405b86090eea07241408cef19c6485401e824b05521c940f1470199fe15ac6d487070e0233ac0f18227242d09a61348407996e33dc02280bf00ba103467a8da519e109a66728cfb19de1ebc1348cf7080e1dd43d6426999f61ebc6778ce504d21eb42028cf4907f198c2774269817e39bc2078cf504d233c23d7c6051ad91eb667192150f5d168e3d685a28dc30e6479345dd88b202fc036883f053233b40548fc7050e062c66e8cf919be0bf470a85dd0dc23c846da8daa8bbb2ad42ee848d19ee103c76980211f99080614c806d017e33d410080a88413061402982fd0dbe1b247aa8f570026082236fc00d001e1b7a2bec0650afa33c402b80ab0136025c04c8095017e347467a8ce119d2111430482790496382c78a4e1781ae443a705c17d19f1381e2238f9e9c03112467a4dd799d6085c6714dc78b4e091a6d5c77519c534b63bf877b0dba447a68ec0c1015105ee0bd827d0f41292e2238cf88cdf292c7034201838a09ec22280b708ae33e46798067040233840be85731a390806033844500ae34b46d587710eda3c843648201030e060c17d8cdd0cde337a6d5c39b0ae60f522d0c44919f509a66d28cf7196e33bc1cb8cfb04d2180c67482230b41369600180bf1a5a111402b8dc700220e6c6798dd71b4a115c6d5857319ca0a740548175031e33e4676851f1d7a35b26d5cd2d088a36ac1eb4dd799f609a46b64dc79a5a11146d283d31b57123c67c4da58eda1dfc696844519f2147c2328d6d99d235661138cea88cb02dc30484649a7f15cc7b74d2d87fa0fdc67b8cb719dd0aa612582a88b4315bc677921507f637fc3d685a0861f0c3c6754d0780aa1b3c3e58779002e10723a9c0651b551c3e00b8d068bb7) (ReplayFast.packedGroup 6 0x1ab43e18ced19d60d7c1128cfb0166338a048c00f002633840bc827b00aa182438084091c0e33e2007c01319c205e413d80550e02019c048800f19e60e9422a818519ee102409284650efe34b47ab848d1a963dba0c2c06719e611541d2806319be01946738091002633840bc827b0e02000c02f8c6b081e38d46e98ed5091a12742b581cf0dbe082467182fb19da069c0c2421388ae0a4c68e4207802633842918cf8840b11141fb8df48393150c2b3410d82fa3a3202fc05f19e2176c0868cf8830b37b4349887c821b00c4154810c826f16dc8db410d826e33740c3805f19e2125410985730f92465c1ec41098b6e10b202fc109026e3374086803100be149c09b8cdd002633840bc8cf50bba15ac6358ceb044e08946748ce31ade0d7c0318cfb19be15ec2bb86e6821b33b417e80318062339202fccf519f21774015810d07da0fd41f98479091a04dc66e8053042603140c384470026103c0c28ce119ee12ac2968e091a5a1ca4290865300be164c446410d826e337410980c5003a026c220845519f233cc67a818700ce17740868e0900ba061466e410d826e337467c802b091a12443b883ee821304dc66e80530426031401581090882115422c8cf919e633d467d818700ce17743678f550f06123408683ef07ea180c8c7410d821233e409b8cdd0882061c67a85dd04261154679806700a63db43ce845919f615ac30185de821333d467c85dd005604241f6856b07d611e4246813719ba084c0628c6b030e111c7aa80630dbe337c67280db061d042608486e30f06004c2078ce119ea33dc1868ce9021a081c2d04109826e33741eb813719ba031408481858026103c3d78ce0821b04dc66e80530426031401581c9051e0a441468ce519da339c0c28065021a0aa436441c98046023c68e410d8dba3d5c0868d810c2904de10980c5005631ac06a80d701b2337c031820505060a2467d8293053e0a6414e8ce919da339c6728701067e0154153813719e233e428a8cf3160211347924137840a0a2467d829d19ca0a6467381c9042634fc102828919f60a74672805501aa337c14f8ced0532339c19f81c9052633a43808283014e018c10980c500561c1c7ab8f3f0dd61b2411c81370896169c14a42a7840a0a2467d829d19ca0a6467381c9052633a4380829f19da029c06a8cdf01b2035c1098c6b0ad60984678857d1f163dba144c205051233a4146828f19ce33941538707055615ac6d442ab854e1c1c102828919d20a3c672828d19ce07246908205051233a414885d7014e00ac3ef83f2854f035466f8205051233a41488ced051a339c19f828f19ca072414180a7042603140158f3f0dd608e409b85a70b520a56278842d19e50a2606a8cdf040a0a24672829b19da0a54673833f19da004c67083710e020a9c6eb42898506035466f806319f2114c2b887011ade36aa141c0d50506337a102c0d519be0a0c011808f051202a415b8ce106120aac67d820519d2181c22480ab063633b40188ce501aa337c031837d0f990ade1558cfb1c02035466f817706fa0aac67d8023011e0a2405480ab0062339402a8063042600a415b437d855633ec018857119c90ade7b687530f3a339c6e385e08557008c0478289015202ac18d8ced0062339402a80d519be018c06c80d7042600ac0148c6b0d0218e467c818306fa33cc2268e8d09ee1b2c7b686cf0e461e6c79087790a361234203824719ce1d4c774856b05f617fc1b6860106de0adc1558ce8880f169c2a4841d04d20e6c678437d8b6638ea144c03119ca0aa41448ce70882015406a8cdf00c6084c1be8cf108aa116467c8cf319f6060c27b85a90d9e1de4203437d80623394154828919ce110402a80d519be018c109837d19f6115c67c8cf3030613dc7d4437d8882035466f82130aea0a0c3a94289863633b41448ceb06220df2144c4410062339402a80d519be018c109801d1eda1b243678f210eda1de41448cfb0836115467885750e1e110404d83d5094b0fd402e441b81aa337c0188ce50052091c679844100c6084c02a86cf0ef2169c20384f719f1101e220841a85131104014845908ae33c467c8cf309ee0e6c144431b8062339402a80d519be018c10980c50052060418d82a90af23cb4252844108b2115c3678cf119f233cc3bc84f716020e6c19f8407083912962bc8f2d06360aa406a8cdf030200c4672806301b2035c109802918d612942b5826119e215f467382470b4e16dc67c8cf3089e13dc683457d8302084c062802b03920cfc3a98da9026e112c38384f119e63cfc21685a70471129618d82a901aa337c0318213030200c467280550056035c06c857d0d9e1de42bc8f2d018a00a46358cf90afe33cc27b8b01067e339c12385b50b4e18e420e839b19e21294134457f99be38ec02a85a70b6e1a94673457d98d633e4227844d19e233cc28ac2690a2a33f22bcc2a901aa337c0c0803119ca015403182130d96149e67c844719e90c6e154831a880f169c1238ce6863733ec06a8cdf00c6084c0c0803119ca01547008f6d0f3a33e42b882131c62169c06a8cdf030200c467282130052091c6738e010ea50c3e2bc857f0c710aa62ee8cf48513371c20e4283830633e2109c27705060c6c67d802905120aa42f8821285530a241548ce904fa0c3a18dc31b05110a0e144828319f6))) (q (q (ReplayFast.packedGroup 6 0x19643438359114625cc340866492e72284321861b1106167c19f48a39e12190c4d188830b3e186218dc51d0a0a26ec451897306be0c6c784497d84060d541a8834d12fa19d4897850d16ae23a457e80e50cb21a1c168812f1dba0d647a8497d92fa14144bd420386aa0d341014ce999d2476407380e514f133a648888af01da2342670cb1d0b262c621a2c35b0689080e33a81010cb21a1c1018ce099cf143480b4ce5a04e253a66fc47519bd25fe545850b12ad1b36902850d12fd0eb631a82df21290ea662a84cb1815080e33084750cf219d436681010d0e080c1b4836b19c613e422b856d075a16cc0a08da700520ea42bb85531ee217fa66fccdf09f1338e23a81010cb215b42554ce18326179a66fc475020215b4254420388ea040432c86871fe2064c1014cdd90be31ae2b68100981b3fbc4e441d38c6a18c431b8e9303a646dc2c1451b83ee146a5f3c425240d21262e88848979f112c6b445a98c4e16a2413c5d5104d1dd622287748a33147428c457b8d1e15ea109c06f04252f3619790bc979319748c64bc3824645da580c14b22e52b6e2e1916c8dcf1a443734aa38b8a3502550c65919552a6e2e191bc828f06440a343918d3a0e4254ac3532215240616f911086c306041b047ad8f5a2402546c68f212129fe2e98ff494f70b7482642158b960852453c69f114d01f603e8fac94eb36f488e4a699c6a10ea52cc17f2361292e1aa912a947f073476048ab87f622aa4acc62f1e890e260c483888b5318b431a85a892370d6c41d46538ca604047f38f0310bd23661ac8ef8919b0b0c0d78392901318f4404488d839a46da440c35524110aae15590ab151920ee1698ef885571a441554827878a3e523f6c6511de1126e31e8d48855714ac1558aa309ca29a424d82ab154629d47c088270fd9126e41d8aa10dce165454d42ab8a560aac51f88630cb629643438359093629ec4668e9d0d031f6c3ad8880893720ec24d42ab907614ac1558a7b0937137c83142ab8a5612cc4668e990fa23bbc08382ab093629d2155c52b11b22334083883b154212cc74c87d10e620f3c44683590d0216641558301152a07fc69c490786b60d140a58e5691b321f441d82aa91631314870488d9fce18541558aa290d3363c0c287049077173453a869b104e3e1484887ed921a25623dfc3030f7e3a5a3eec7dd022d1f7e21486730b7e18cc27c47cd800a13f23e5d1b30bee3f523e4c65b22351f161e28d4c8f8710a427c847d01f2013c023883a8f5f1a7c6b847ad8f5a130486d47ad8f5a13142688b8e8f5b23cc25c88f48f43013c1e64363818606fa173c2d105cd0ca61b183288f3b142c4a041c98b8a07223cdc2d30f8d1de622284608ee300dc1da91a500e91d4e13d86331aa51cae85787f10f691ca625e8dac8e470b0c1c94721963e1424599471d98161c4e2848c548e1f05e40d1470b824e09ba380c5370c92188a11cc0c322fd01262a1827b0ba2072441d81cd0092097c11c46f39fa632a2373c6570dbf17ec34146cf878a470a365c3531fbd0e9e1d383ea8d93026468d46a5805200b443583cc8c3721a430d80e701da232a30dc90b01ca29ca30ac6570d0d179e39086868033018c0e38019126117862268e468bbf08bc83345dd81a63f722edc5ad1e560d0a2d4c3a707dd0dde1ad8e970e820dda02fc05f179e16a42ce859718b116a65e785a918c116d62e38d868b5315545e790e28b4300b411f824505323afa2c2c4291a4915fe01b80ad029a35122bec5cd1aed15ee2f286848af31a3c7c24575a2b2412c2d883c921010b0634e85cf0581149e2f485e68a430d4488382f68a371fb4787435f8a32190c616835f0c8e2b6c82c8c2b0c8a303425f859d1759054e6df81531acd14661af86411c0914561aa816c897f0f9420ec20f0b09106e2b1867b1b99101e2ea829487e70d440f791be86530d2c16b918706523da41c6437d8a1a25f21b8c67b11610d7e32286430c8e000c1be835f0bd617bc34785ed15be30b46088d8f17ce0dac1b880a886fb191432186470c8216642cf837d07e62eb46068adb18560f941078d3887e717ec2fe859f0b32000c3228691121a0fcc60789c1173d0fce348861b07b32e441ebc50d13190df66168c1123f22ec21b8c50d0a6206c44db435f8c3230c219fc33f01ce03ac4ad433f934e039453b431b81ce03ac4a84309897e0c2426884d717b10a76037829d20090c3e8ed91dc861b19cc33d838c861312fc60d84bf09962f8217ec18b23990ade15b892d122212d448d42b7856e42fc48342b789923cc2155ca9b0b262a82154c2cf22990a9e38982e2852b18fc8ab428f8ba6159a144c6d501e10a0e1678d3b0fa63a7213dc4290d4108e604480991dc20902104d01b0a1a40a2103c5d520e9073e2ec853d0e39069e2e981f31b29061614f8e8682ab01046e24007888e02c427b81330de63cb43bc86bf082e001c03a40b3816a36ea047c5d5087d017e5e18bcd17922f52018c5230a31004e1ce83ea801f35b467a80310c12004c670805f011e003c66e8207012233c4059872b0f06342c67b84090e5233e2059c01319c2017c3e18ced1ebe33aa048c27b088a0ffc2b984650efe1db47ab8154801f09ec380801319c205e40078cf1088a0ffc8cc400f840e004c670817904f601543048701001e024467b8a4b1eda) (ReplayFast.packedGroup 6 0x14344b7890d0dce1634586481f8bce029448646499616207c324482b9106218c415481f903e2c42415c85f1fb5207e441858f161919266a08b108a5f14344b742e98a122c22131c2e90c9e20f413142a5869e3772131c2e904c60a945c88b03172a2d0c236898921462974297812f19d60394479446d8b9a18ec3478edf0ff229744fb846d0a5f405455b446da0161cb47a78e97045e22945cc42a5854a26cc174864f0c76098c2e68c87195631747c08fe71f7e0f442f2836b0e9a0dc21e8c64f0d1e3f9c8a98fbe854b0ba4131882b0d1e18ec3fc85cd1dbe43041528baf1a8e138428289fb173e29845d881df08d6192416885371a210a965858b0713d2290c586846d0a6e4054553852f054a2c12174c26305d20f447078b9116062e545ce89f7109a17343478be31ae2262452e812f03be163c7a9881f172d38f68898b109c1f0f5c1748be310550f46131851907a22eca174c2630b9a0ba45ca8b9d1c1b163c8608b96976726242838b9085d30ba441545198d1e1fe431282bd1ab220b40e685191087091c8db82970d09146634782bd0b9a3aea14ac68f05290ba613183d1108638345d78505176e29844fd851905d22eca706c5cd0d1e3b7c1eb48438b9a1a3c2f286130bca1a3c2988fd10d06196c70743d184c60f5c2e6868f010e081c15e8ffd1d761c52131ce0d07a238f45818b9504c629745c886cb13ee213442185071311210e0ef82d1069e3f7c7238b99045e202c38f874504a61b14150884284c72e4432783370696218c79a8ab706b21b2c4fb884d05a620048c58b8f173211bc1314e3d9c7a43d2723c34f2315391628689969c7b38341e88baf0a0a16344128bb084c7193429c822f04c51b2e2ea8fea87a33834346863b07a22e445818b9b172a2d0c3658a5d0a0e26243fc89f7054638e60ef8e311c17403c55b46cb96861a345818b91080e27dc15189f70a06141c5c989890d96171c5cc822f0f6346d43d88ab687a3383470590f5214618ec3468d1f0a0a2d1c530850d0666263455d88f70ff20d6c17289fb0e5e0a8c1e84e3186b6117270bc5c712f90f5e28283d69c030cd41a582b91c0135065858599161d1eee16983430bb61d142eb87bb0e0a3502025c04b1c9d0ca632d83289c1b38345cd8b950b322e7270ac5d5010e09ca706cbaf0a0a2ed42cc8bb69c1714145834e07904a2e5a700c7e71e8e0e4a6fac6570be2416c4be4dd789d2351a6e6c429235613f22d9c6330c5a13e42d98e049b8f230c0ef88fa9b8b170c25d485f89da1964080912310bd21f62f8887c828310a42e3888909fa3aa423e81409b7f172433e4dbd8c9e1a346ddd1170bcd187e32b86150d060d642eb83430c3e16b26dac5490be216ec339887c9b5f174421f423382c603ea0e3c035049e071c0398f73046503ce07a80f29b571a6c3064da99c2e04623d7c5c70f5d369634e8dc89b2f171c6b84d8781d63c226c0c1db1e9135de22283d29adf06648b04d6d8cb213b26b4c1f71e91359e1ad8fcb1d2d35661aa80870baa09d26a5c69121390a562e782949a9314f42ed4d45825a13ea6a0c64d175534fe2dc85bf053246b2698c2d305a228ea696c73d0605349e1e28e329a4b076c3674d2386d632a2690c2d10e5e3d8c3e381db0a6a370268dc02b093e116c8df4d0b988a08bc5954c698cee19c43064bc5978a317c7f68c689a0f01ac7cc4c2d985a34c405b8d26985b02bc0588e5890f73f541b6450f985a14145f8417b96e22dec2878b68802321ec008817a834b0694085410d8a46043267ec44308be3ddc03b4309a132443215bc309056d0ee63b58761077133ee348915c8c7318e467cc47d08f600ba67bc0c306fe0b2a07fcee301fe159a67ace9b18aa30a425a8c0a99e7143460545518b92154411e85ba8fcf0d443f34cef897243c206fc47d01bd043622180b5021a3e924b6c04123a922be19f88ad01da233a411c823001d1e265198a350b1a28ba032c06500c2348a39ac69b0dff185c21d80bd04cd12ee3478eba893f0cac6fd426788763adc21b40499ff60d544ea80491332099c2cd89ca84cf0d544ea8049133227542ca8cee80930d341aa8203136226a4235835112ba25e416882090a0a26ec4b684bb13960f144e082670a2601244e786ff082a127c4e944bb869a0d441aa8203136225e44d4896d135211ac4ae82d119d222bc25d8edd0e5a1cd435587890a72122c6d789d292db257416889870c9a25b48b08cf3033222bc147cd3b1c19099e1e286790cea19ec29a828f04ce10fa679c35919e3196c6c54cef834e273a1d3c3a70b150c6e096831a99db0af433a8dc899d73bec77e834499b319641ce8e4b07d925f62f886a6863745a41ba42038636080c1aa89b292e70af46e449718cb21a1c8a98e10929f19d48ca431b863612cc33a852a920b14144dd48e186aa19e433d80bf0c390df6282837c9147141c5ab4347813e41dc1a34019872e00621a3c6611e52336218dc6750a5625f426f84e104060d541a8831b114614341a383591b1d0d1e1a3890512222384479812f22ce1d147768edd0b2e186c2cf8883121d0d1e0cd80e5068e1f562838bec868f0dd43ab87590e5e1f541a348a38a1a297453c859f0b2e29dc4418a728637080c1aa835106361a064a88505129d0c6e1a884e106aa137c4be82030cea0c6c4b889a91312)) (q (ReplayFast.packedGroup 6 0x107455f4abd8e522fbc39489bd188e164c621845b1512305c3228925116a2caa06fc13d01bd116e32f835305ae000c24f8d1b065646fc107845b063e0c8c5e491148e531ca42848bfc8e53218c394859314cf14245fc4729a302167c002841d00061ca41b5836915791ca65338728958f142453847298b3e001420e80030e5229941f284bf0c662afe2fe9101157b016c0544729957a2afc081c7290fb21acc864820f0006067c02c812b20ee040c47c4abf8a12242255ec50917b5299e2648f8c8bf71074864820f0cbe016402d9077063e0c8c1b48d9a883b0f8c2fd841c9203240488d4a65841e422a502cbb90b3e311a4fec9fd17f126f690189bd0a1a2fba4ffd2030a1a26f2258cc6b096127f628689c693df2efc4f4c5091735266623b854c932b29742828a60931f06d439147b18e761ec24c4c2c51ef123ee4af850d156d12a655b850915790f9e080847507ce05a2215c42b0b710f9e2779123095e12a41f38dd291a70d5428848b589a2361a452c5cd1dbd0f5e1eb8bb2913f2adc2828aba8beb14345ce42e985d226222f9c5f30bea02a2353c5f318fa115435348819d26091240fc35b103d217e2f2860c90b708bc85748598d2638023ddc35b0f75215615782bb0151213e04c805c8fc31a240c787e09077063408e4839813602940db48318d260dfc343482b9e1a362a36fc6590dbd1bce3798bbe8f43076c070875b0d151d661b48cfa8e730d6c0cf873910751bce2818bb48d9710a470b468b9a7a404c6ac464986aa38522d9c4e7045116162ff868a8af708a402284e781820172236d12301750e9e3198637074d0f46131901c866f0b0c7db42e9933212e44c542978b9e4302131c0ed01ce230a002c2970c9e20f4174800504c61d6400282971bae40541e842e9800a0a5c32782e9066e2e5441e846d16850cde14b8815000a0a5c13182e9066e20e419b850911022d244fe88a5177a08bc80a90a3157a298c74b8efd20150cde6c6837707a10a5e14b8b95000a2e742e68e0c852f098c0028337052e20ac39d4337852e00142e682630d1e0d3c754867d228a1894655833702d21bcc21281af00fe3c2c3d08172866f098c002868f052e17341a7867d05921464909882b05d23df427388390a122ef44fe8a63045e077c65c912519490a5e1318005052e1cec4418fdb0d9613b214bc26305d2001434785cd0a323b7c19b81d7107215ec14b86488af71a3c23a865902d2445c4418dd30b650a5e7be850917422ef4531829708d6191474f42979b5a2e820ebc5cd0bca10a42c285b503ae18b414b857a866f0cdc2768fda8eb3220c36542c9869e1a3c2f285c3101e376c3128cab0af63f4c16486128d97196466e45b39062179a1bbc65b21a10cde6c6865921a10a3e23a8d8f222e3a42002c2e904c616cc1478b9506ee00145c989e90d9627dc5cd8e47173208bc19b8a5d05a2077c40587b520ce381a19bc3371a3d0dde1478b950b660ba4131837717261d644f447b193d22e4a3accb9b16861a3431d87f913ee0a8c3ac8b990f6238e452e47b18d1a18ec3fc89f7045e2d0c5cd82a30f611d6621485c712fa16345cb4377851e2e6c5a185b30d1a0ba4131864f1b160d6447987591312066c6e68b990f76297420389f7054608bc1bb8e0a8f77066c0728d5c8eb316cc62e8f81051e2e6c5a1868d05d2213c31d87f913ee0a8c3ac8b99045e46d470547598bee2432196c12d02010a3e2d98815051d00166c68004851f0a3c196873b8a1a14244c7432d84c616cc147832d1a3e14245d08475066636f2196c5b3051e12346eb428f8b66347c2d9864f04c6362c1ac90d909c21a34174828f11fe2ea42868997065a29ac1688d3b0e76403c41d8ac4851f16cc131864f21b20ba43ac8d8b06b21384346850d0b1a0a3c4c5889f132611ac8e5900f132a257c29c82d3107619346c4428f8c9e362c1ac8c5d0bae1a3431d87f9065a21543dd828f116a403c1518dc71c62234a42ac9ef149e2d3416891cb169e14e440fc22f0bb50a3e3278d8b06b21eec6b7828e8f771a344ec8a670546472c80782ab04d628da196cf810c9e3634346832d103d1d663278d8b06b24364270868d0c762f1c5a58ba311f614344c887f913fe0a8c68f83730eae1d6439e883b157e0cb442a8a64851f0b4414745b385d2098c42c885b0b662e743dd864890bb175476d47bb90ba217a2d9cb9d0b6619262848bc08b672e742d9850d133116ce3488b9d10ba19245a98ac705a60d6c5848a050b662f4c29c822f0f76176c23585d70e0a2eaa2d9c4290b66222427e827b0c5e37b46c547bb8a7208bc3dd4b098d221fe475686251b75216e5858b091736098c5cf885b10bf229c4b7885e96170ba45848b9b04c621645858b9f8a122efa5a8c37304560a844164b0b96162c4625990d896171a445a8885b16162b1432d8e051b160a7c02f86e7121a3912585c6191d321f4c3a183451d2e04b411584fb0ea611a45e885390f352c262cc885893d3142c4c4485f90c61a4442f852a92df195c37391b290b32e5441c8b950a1a2644348885900be1b9c426cfd70bfa243241cc5091771192632d8e0521b2362c276829f106a2432174c84d0c922c0c174864f19561a3441c8f81121a14ba002c64f1fce229c1b391b320d213f45f18004909b2c2c587864916060ba434688391f02) (ReplayFast.packedGroup 6 0x20fe1e18e32868f040c32d820f007a0d1c4e08314868f040c2a08e32862b150469c839d20ad0c26347860c807b0c24081863d00062f24563803d03ee07ac54e83150aba440c1e4431580062b1c5e481031a220c2401e81f7153a47e40f581f9107e0c542e88e330aea18cc21b8da719ea0c966738ce4862b18f40898315005e16c484c403d82061b3c5638bc9020634441848a9d065635c420d867b0cea31f48e183cb078618cc1a3803c86130c2408191f9078a0c2408180030ba20c94089857493eb0c3c2c984d6864b040c18491c303b620fc1b5836906b2344400185d11c6618cc2a28da707c202a41928f0b1c7604b47a98974807b196c341803d1b4d20fe001883f022627d241fc65b107e44fc31a8e32907f15a4339866f8cb61a1a184c1031792196c31e8003107e0c243488d8f19b23f246de81eb1ade19bc23b83151b4d36f67e48c1099bb0c4418b857a88f30ad46e44309907e040c5e4863d0cc6000c56384ef08f207e40f5855d061241dc1ce8cdc88f3198c2778479020533767a086f288f3304423c8cdc98231744608483f907e36ee2e8810285c30b8430d85970b260f445cd483f9792040c00185610ad215146b7883f0e0a33fc7e4483f820615a42b086330a8a000c6b7883f19b935762c9859f16992f26081863d0a82440c1078bc90ba2357254eca9d0b26419254eca6b0b2e2a726dbc12d11ad27d62e885748b5f08bc46b89f50b5d366e26885889b0f1a7c7534d7183ee46fa493c90b0a12249a495c92b0a12243a69fcb1d0a0a2c9a26bd1d717ea135c4874d118cc218f400185430b8a3d245518d11239e412c1d0cd6f230a0e8469f46f38de6164c2cf88368de71bcc2cb8bbc9adf07e40f5802e9abb000c6a6cd95209607e40174d4181a643ca69dc6350c5a16c406683269a4703cc24f4d118c7a150c8814cfb80060f242d88560933f3fcc4cf4cf5a1f637a266ec661228506768d1819b033a249a65cc4cd20f931ae0018c6a98fb30440668d6a98d700bc2d883c31a9930460018569078621aa607cdd322320b1c15e8266981b2f6c2828c0e92ab25545384bdd97ba14146084bd39dd60342591c65b1645260e2c7898296a71a6c8f7491596a624545ed4bc78a0a2db248bd03b16b5131648b8bdd098a242a48bc4d10972245a5e0c4b31fb52d2e5bf859716952e262ce8f968207040c32d868f000602747bc85ed056a2c8e1b586869643140c8664b0b8bae2e22584c68f0b86217a563c5cd0d1e000c6918aa1056a185a4c1cb5d0a1a260a55fc925099224224d1c50b134529f6545850914e5299e5bb850916b929965f28507134127a65338c42938711d488b49af800602a40da8fbe906b19ec89947a380fe02a22fdc5050a122c8a00dc69b0035107634d8f7882a72b1c54441038cc6040c0a9805f23f210740a984af8b1e16645e04153820610742ce8153095e00120a9c153083a12b62cc84ad0a9b2fd428589a6897f14344ad44ad8b32116e284850d1385054e20e85990b3a054c5df89e90839054e081845b083a166425684b302a62eca256ca650c66083c1f28f4d2002000c2568ff70a99054e20e859902060f9425f85d714ca1524319800302a62fd482f8835157d054e20e8599020617ec0a980eb0f46142459847a39dba1414399850906be1edc62891fb02d1054e2cc81528bf7166458481538a1224aa081c41d0b1e16640818153139a0bc62868c0282a7040c20e815321da0cac16b85990b1e308c49b8e9d0fa61e14262800306a6127c38b8d1b05e2038407a8c0303d214142358c3b091633e43d14153883a1664081858f184624dc2628b0b1805040e08185fb041e197c20e8599176a18fc16b832b07e60c7c1919127032a04646d48029019a152476081530a1a2c720a9c1530a1a284c1178c06820710742cc81030c320b8459085fb083a16640818619135e0394262859916163c2458e49af883a16642fd850d121d17ee081841d0b3217ec4d7891914fa13445ef4a7d8b32246422d8a7d0c322f7c584c0eb0cca162478387d30ab218846db45fb883a16640018b09181a2f1c4ad832b0bf52f1e2cc88ad098a2c2c4d34b099612040a585c46b01d619146d687d30f0a2c2c2c44bbd977a3132081c41d0b1e16640818bc1989a16642c78bbd8a12300a5dcc5031875040e20e85990b3a040c5df89e98b3216744f44bb58a1a29da081c103083a1664285850d17e92c865ef8a7d123222d45904bb3972a29da585c5590915040e20e81030b32270c28489a68207218c331841d0b3233d422d8b0b121e2fd45ef8b611d3a1f6c3ad8eff06b2040a585cb0b172b14245474b0b8a123064598892b0c8a22d244acb610a122dea20ec895083a198c5d78b9516162ec25cacb95083a22543318bafa3f2017a257c3e509be363c7e784af062e41c244acbaf112a2ec64e4850d17f92ebe2c98b95112a271c2c9850d17f12e5620e859f000a1b9c32f80031c0a45846c5805b03092d4e26284b912112d3e2868505136925562868954912b10744318b4f183e2e0432d8d8b06b222544994b4f9616164c60e841d0b262dfc32d8d8b06b224bc44ad1611d3a066444a47a3876210943d184fe969322d459b4b0b883a2c2600186910dce1d644864abd8a0a2a02394c505164910760018729188e28142c98c43157a29941f284bf0c66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131c53e85970b3e09a45de803d04d21a3c2cb84e31b323d9c0ed8dc10a6a151c18884be8a8f37042e58ee689c72b3c2848ae6898f165c2ce8bf9098314245c444798b2e09a44bf842d84d2165c01e8479085912fe1348c0116ba286414b8b1888f3186c6cc442d959e14344b443618b2e16744fe432d8d221852141cf090cca03843e9816d0e8636da134c283034e0a0c0e8836104d210b45cd89f7173200f455b8a5d08f2076c42287330e120cb45a182a304a62c0a196c42d04d2297401e8ab708f2076c422872d1e9e3d9c14184bf0aba27dc3318b931efa151c1969078897f2c443d8442d8506074413483610b3e00f4569828314ee10b423c81db16223d9a216cbf509a612fa1ebc63d09c50ba6415813b0bcd09a6134828303ee11e2134c26906c21304216803d05d22c44331906f17e6131c88482a304d638f2174c4d111fd09a6141842d04d2150400182e90ad22652174c283085a09a425f8541007a000c2b4889e84d3198c01e82690966150428683d705d220fc66f426984d2143425f895e885b0d84141803d0b3e10b42d4803d05060d842cf842d0a82000c2828569150916a6266859f06c20a0c01e8505097e15040018ae10ad3174441f8d9521f635ba2a2cc5116f62bac5128297166112fe2b48f66885b12fc266842c89830a0c34984c10a8a0d3c4064545899a19ba260c6f306c20a0c31e85a9098215122d4c6f30b520a0c31e803d098207840ed8f6709511bce2d4866f80061cec453896e8b5316a41a78693101a0a0a30fc50915d516a62cf8361050600f42d445c581f6003a2d4c4bf085b10b42b4c1db03c1157631e84c08a8f198c5f988d71c7915162849060898317446c3447983c20a0a216cf670a1a25aa1d6cacb0a1625821d0c2a10bae20d21b0d15b05050d1e2868964851f172c1e1842d0e690a0e01e8663051e00142ce859f06c2220c5e28bfd15e20a0c5c083ad068e175454b863f06a2321c1d043ad945a0a5c59b4283800a167c2ce803d11062bc45fe828f183e198c5e28361075a216414143ad8b3e167459b83ad14590a0e4998283152d0eb6349859f0b3a00f4578864d045e0eb220dcf352366454439143ad8cca1f4c3a187b30c3d0d862ce84c1099a2f6a14bc22f01410a3e002859d0b3e0a3c266888317f90a3e002859f0b3a00f4147829717fa0d841d683bb8d22101a1d6c59f0b3a2ff41d0c50914090d865788647152e2d244994347859e191c74c850d1ece3c1c3ed87a113910a3e002859f0b3a00f43318003068e220c5e28bfd06c2143428485051392311c61b8691051d0d86516865d0d260d2c19a86df1e6a2cdc8d98f1b045e0b0c720839322a213ba1a3c0050b3e167401e888312662ff454b8af101d6366218bc64706270b3c3ff43118902120a170cbfd0a12311a142c59d000909a6286894c83f3141456e41039676165c58740bb8a8a20fa01ec03d0cb6040c31e80030176150c2e291d316123d2455191cf2096076c0fb81f904d20b7c31c83c506260a12134c5c50a8618f41d040bb8176040c0fb86cf020602ec0fb832b05ae1c5c6b8867b05ea3acc02780f9019e106c31984fb1a0a017404d837081bf165c2c98a0281770d1c32d8103000602ec563826903f207ac06f831106d20c5c348865b0c7a0b8428983ab0d050c5e7028cf9116613e2188c65b1b1602ea142ca9d0cc61eb42c486650fa61cbc7b18ce11a7e03ac2cf88fc84d3040c36780de821f0d5424d410d86aa321a06fc0bb007a198c27690d8817702ec112810f020602ec0f98f1b06d60d1c4318663007a0adc2758e4101be0fd400185d1078a15d474084130056088c10c919d04d234247148de3050a39ec74180550219037e0878103017607cc78d834701be00f433182b709d639041b581f90cb618f42aa82fb153a0b841888361062e04646d48e29019a15742d48ee91af639b4739870701d603a41cb876107750d8610c83228623198c49385970615043e05d8225021d0c2e47e88fe85c3000c31a82e0821f040c05d81eb03f200f432d80030ba20c2c893810f075a086418f410f820618f432d80bb021e037c1a381f3007a198c15b84eb05f6339c0a48e691af6372c89283611c810c2e00183210a8e0b8641f907681bf040c06f80ba821f1f3c06880cd0a8d037e2e583090bda1a3c0f581f90cb62f24635836b05be043c89f40bb868e040c367803d238643a423c8a9d182202ec2b483110616198c15b84eb0de619bc06f82e11afa360c1ff87b08cdf0d1c23c81030d9e1bcc8e08c108ad336ec08185690ac618d405d866308f200f415b84eb068e1b3c6088cdd0cde3444673466f82060d1c23c86cf182203ec87d86f28177040c2e880ba862719143218bdc817719bc33a8cf5065e040c2b48ce508f200f433182b709d60d1c3678a9d21d234e41899127017606ec1708d7d1aaa358c2b9819d1aba2e1269cc10319ea158c31a865b043e0c9a688c0df0de533d6081856319ca11e401e8663056e13ac1a3865b0a8e449c34386750d2602ec3678ce7953a0b846bd4ce5820617440818ce50006158c2b4804f043e34ea672c65b19ca19cc3434ce58ac615a440b854688f3040c00185cb0d1e0c242f68c7d06d611e266ccced14fd31f6347866e9793000c23c4a1993ee165c5074a0994122862563c6911646196c0018cab08f1) (ReplayFast.packedGroup 6 0x307c2c78c228b5f47cc499441b8cae1b9c20d43bb87760eb422d869f0b5e116c259852a8b5f0eb422d861907761a7c15485cf097e301c4d38bfd0a0e3a6429c8beb0fa6101c3a18a130b5e2c722e7c03d075a116c30c83bb0d3e0aa4286850512d627444e489b91d3214e420387d312921d0c4bb85af85a608bc3cd834908d235121ddc3ad09be186406f85cf0cca1f4c3a185af07760aa22e7d1f90ad116be1d6803d0b5e143425f8c0716c2284c6d98b1c8b5f25ac4e88949130a36cc4bb43c18782441a154c2a90b9e16bc2c989570a1a29ca2e7c0df13820aa42d7859912a916be15483ad176a256a29ac5350b26471a154c0df007a0aa42d785930b3217bc2e78bf88bdf14344b489c70c8e1b3c0ed861b1b3622a22d7c3ad01be16bc601858f1762173e1e288271ec236ba2d7c3ad09be186406f850d0a6a1b3c0ed88af1b3622b2154c2a90b53270406f42a9875a00f41548599111e16a46cc89670a1a12fa2d4c2a90b32137c189c0df23f22452154c4df075a037c01e86190626143428382a917d612cc2b4847520210aa62868ad30552243a2b4ccef17be134448c455d988e163c6264535939a163c4e444df875a037c29a845b1382137a2a6c03d15e2163c57a453588b614be2c982838506142428689be862700f44d3896b062622b226fc5991379116e22d854c89a7363c43a8704898f19143238ad8897f00f4569859915990eb61d6868f23dd12a62f68610890314f479743ad875a037c34791c4875b120425483ac83f307e456644a98d1e17347c284a8875b220c3fd830f098e220c55084810d1e000c2e6809d1ef23b7c2eb83ad056a32a44e18359214e12fa1d6c4810d1e173476f8f7911062a8418780030b1e0ad44e18b2114120eb480c8a8a897f00f425f8c45143e310c6858d311a91131e01e888308f2120434785cd013a3de476f85d7054219943e987db0e861d6c26f918306e6134c28484c689bf00f423c86650fb61d6c3e987b30e86163c533837309a614245908a73163230042d78a0e89a70eb41ad84be8983270c2f3448181be13042698883090224542c784c4898f131c58b44d389be3f6a240c88301be1304240803d0d1e3de48fc82a108f23efc0cc8f831306245a240c2c50c2217bc2f684808983220c18787fb0d1e00f41348f791d320a8426044c7959a2fec5068db316b513063ed875b04d21b3489d8974897f2cac2c78b2c890326bc0d68fbe88f3190c0864453800607dc54a43ad807a0eb2187c30f0b1e0d821d6cae70b1e2b921c4cf61087d0d866898abe85e30bc40fa81e9052d0d1e574850915a10c460418fac8617270c23a90fb20a50bc61a9871705f203d4883429786a603cc88382f284d30d1c1d6419d88a60e22081c04d005d037e134810301be198c02f81f7051e040c0ce8269052d0676134810301be198c02f81f7033a0a3e00185d123860f2c54a419d8b3e040c2cb8269139a167c2cb82f08207037c081819d06a60d820cec30b0b96037c0ce83110d36006c2f681f71d662f246e08c11051e04fc200c63309f50c4608187b086170014081c0df04d2067408183530b2e167401e85cd13ae2bbc90984c70966134c7ed8b88833b0d442e781ef057a341413a410d8c8a191c56b41038b2e167406f82690cc6173408192130d9a043475983c3181e13bc0dd819d080104364ff8bf88207198c001869b1fb6006c7bc85ed058e3efc43484ec81bf09a406f810d061600142a3863d0ba6143408183550622164c6438b9e862309a400285d30a1a040c1aa863d190e0c42185c10d01be0c2c1aa836193ae0012188c50917750c2e06f8b530f62043606f82690b3a167c2cb830b18b2300c31e85d3177a143408689cc8617037c5a980df04d20c2c18885970b3a0d845fc442d83e63562188c31106c318f434787f8862309a4260430b81be09a401e866306c233b415e81f314fe3a541148da506790a5e29785468507268c5f840df862210b406f82690cc62f042a384d10615040e4c98593132d037e216803d062209a406f82ab153a276451b8a43052e1a6c4c48a4e81bf10b4188826908f214d42a3826909aa191c08180df097e413c2408593090614f45e840df84d2135432381b3069e15742c980df05062f422aecbcb0506280229ac31108f210b400285cb0af212a223cc42d04d211e42a382690a5f47942c98e448207040c2c98b0c89ab00f45608593158911e621683110d3611e426a89f716062e6414b89891685135621684790c8e0014297904f0cca1f4c2408d20897f2f2c5008b0d052e2d32216c31104d2167c2cb842d096613347ed8c02885b10b42cb831104d200f41558a9d13be292451e869b052e262452b442d8b2e167c1888269085a12fc32384d5020628c46318297170a06cc1a7828289ab12fc3fd84d5098d12a634d8003095113562e585790d36000c7b381db1b8218b4655890c898f165c2ce82691452315c59a8297169512fe2cb859f0b3a09a401e800315de2bd42e5869b0af212a6681801a8623198c26a8311095229742848a6289530c4425f84a9000a09a46cc8f6703b6131c2e885630a6a120c2408547972e164c5cd44c79ece076c0028dc10d1e14d42418547098e27dc5818b99052e2d0a263c4811b3112a601e84a8897f0c443d84479807a23ea188c2690b2e32e42cb826908f2)) (q (ReplayFast.packedGroup 6 0xe4c02d863723660f6c1df841f075d23761df83ae8f87037c10444e78f8626ca1c9c33509ce088c021834b1da60e4a273c34b05f23d1c1c9834b05f2010427348d5945e166c51a47d78fae235246dced70725235e4e58507187123562a48e37133200ba1c9c693072522ce56a850915d922c649f859b126922be71a84388adf15bc2b885731ced15be711856f1c5916f614c823e8b7716ec2de806f070922b66f98d19049e384a12cc259211d22a648885091259229610b905691471a7c4c7461d8baa187244fc22f14291f563ea850d12091f563ea89a8911731442848c0690eb143460443398ca20ce4334486f97d6141c4d346818d021434823486d8cb63812435c8a312f5219e5a78a6490cb3564324828d1f1121660b48101084a04f4017484d93ca14244f3483f9ec62aaa41aca230a122842415c4750cb212aa3ffc50d12891f668368fe08983196426043bb8a820eea2b3c63505b60b642b383c3079600ba3e7d03f214e3f0a3d9c4690f351e862858bd88f33276c28489dc8e9b29142848a468e77025404f82ca8e6b142452847239a4a2112383c62f1b151bce6c29121040d0aa61548ad28d6709f478b46ab9566142455746a596361424597466f97a603e219fc8af067e243a269c68f11490f466c7869109a60294748426384c60f444a641398d921d3206bc11b023a035c09c464583160ad230dc6952389186601e888a878336341e0453f86a6346a0e9c62b03a50096012853e8063111c0184611817621aa0a2c193028916a61488cf68aeb1a4459145578972155a1c8c34f0721152e0c187988a7f007c35240b382fa02ca018c17d0061001e0c180068a37464c23644c9933e132425e899a89bf2de42848b5e88e317540408e8a84e709d42388272890719246ac8471855e091a229c89102d9106e570850315d5044e16b865f0656083c191863f02261d8c86543df9336141c5eb43ad875a14342828962875b2b242838960862712cc183c533056d0aa656588d5155e420c4f2428794120a1c617822f0bf50a1e5f4822f038b2c4c2818b14821b410482140e98d2245548b040e39676163c59b40df81be03a42c981c501c600f4001830705520a1c5678a3d11b603ac268850515be1b3c2e881db0aea1624337810c860f037c30881c4850f16a40e241fb95ca142456641c5807a03a42cc80e30b262bbc1d68003038a12fc28683c112cd071601e80e90b32038c1d68ae50a1212fa071c1fb01d21664071828706c1038e1438313055207ec32380e90b2616641d680df007a0f7c33287d1060e219c5388bef121221945fd82cf1ece3664853803901c607142418bda860f1424544831712490a1e189841a838b1cc40838ef9060e07141438f6f0e0e1a8c29f84710d55106e1d680e90b32164c0fd83df0a360aa21efca9317f20c5c497431383f603a42cc831306c20c4c20d81fb01d2166406f800309be0f7c5f78909214e0cb4178833516b6067c7f48b1687bf166406f803d000614142848c2b124a195c74c87d10e620cb4178833516ea0f7c2298c1687bf246c595432d8a960f7c1df847b23710c4e19681fb01d21664189432d88360cb428dc00307810cb60fd80e90c8e166400186650fb61d6c28d861916b62684196819b12110cb672b8359065918662cc850d13021a448b08407033237944a3451b86960f2220dc1fb01d2164c2cc8bf908361424621441b81d207ec2c9859908361344497441b81d207ec1d685930b32143429a851b183a106c497451ba3f2037a20dc6470cca1f4439885930b322f8c5bf891b1e790eee32b863883f7037c4e0861b01be0eb4074859303f627d436781db1ece29f20fdc61b0a360aa2095caeb0a122b4a074c3bb075a037c0fd80e909ae04ac25f8bfd17ea163c601905f083629dc6cc8f67203203840ed8a131ab20d5404386491a7a0ae414682bb0a8b05c487e8d06883700f420d84838cba114a20dc4d70cc6243c74c87d10e6213ac5ef8483066a106a241c03d00060bc4458802b023504ae1dd81fb01d204ac1d680df007a196428485050aba30c4229c3e5061504ae07483ad007a04ac30f892b062e2e52095c0e9007a0eb4495861f075a03a433184eb0776135c01e800302563a643e88731075a142460c8b7b12362cc2095c33505e200ac08d850911623062074c0df23f204ac1d681fb17fa163c6038539121e12fc436886f0c3215a45ef810708a629dc1678e9d1b32120c7b386b50fa203a4071847103ba1cc435183070e0e0a1c7b74453875a04ac5ef81fb17fa163c601890f097e0eec0018e9d0fa21cc41a983c908372d8448d8b1c8257037c8fc83ad0ad200f430c81fb0256237449d8933123214e42358e990fa61e6c472412b80060eb41dd81fb02560f042a643c9866a1a7c20d412b875a0eec0fd856900061a4409583c18dce1a44426412b9d321f6435985cf020e14c40cc812a83f70f041d6864509ae0eec06f803d03f61b3c0ed83c911ba3d9c46743c9875a00f42848aeb062e2a3a1e0c3ad0c8a135c06f803d15a6186c53b8d251ecd07ee1d680df007a000c1e083c903f6114c2e985090a8919be09e81008c8b0eec28dc0df0d220f5c42481670a610f2631a82d905b60f2484d43c19b263c3c28d80f50781190e06780fc87770eec154861b81be18460fb86ce8bdf2e042c78b848b9f) (ReplayFast.packedGroup 6 0xeac21547eb8d1e217a322c0d30c8916162c28b628e372e0c59c8c5b17fe2bcc2df8c5f2072192c169871a8fcf143458f47c9829e1f52364c14f0412053c06986c886a318fc3e483510baa321c3f0c14f04111f26069832b0c8b053c31f82090d221b2400d87fd0afa17942f687c901d245843178f790c8a13ea3e4cf6106e11b2634887d506c2458441c86c90bfe1f823e3cf810bfd17762ee91608f5f1a3c2f286828907317c6308c5b20ce120c62f45bf8b7e2bca3c3c4570d0516fe62f8b391b6628ba2dcc5bf0b7217e473e473f95aa2f8458f873917ed1776348815b2006109a2c2cad517da2f846028bff163e161486782d30e921c022c2cad5181228546d98b1e852b43ec31b86310529154611e858d167a2e1c6278c2515ee1ce449c44cb97fe132c62445459e463e3c05180a50b0914867528f1b0d09139e1b68686884f179c1d1c18f0d0d0abe473893f1182237c47887f5127908f611e8b82852b1a4417484fa84db2d0449f8b8d15f630a439c8c54847b1fdc624414f8c7e053c06f85c9004e08f42f886570a92154413687e71d7e25b2136c14f01be08f42f885510a92195c2e4802706a207bc31f8ebf2262086c13a808523aa148211ec14f047a0d4413687e70c7e037c2e48c8709cd09b614a823d04d90a5614a814e847b18fc0a780d301be17241a88c8703de11c401380f3810e356432482af047a151407a80f3084e0e8c1ae45458a8a05ca136c63f029e037c2e48351190e1f1c1364479805e177406684aa84db089c31f814f01a60fcc06f85c906a2321c23c87af0fa61d0c0f7873f004e09b4115878706a2037c2e48275010a0bdc29082cd17ce14d407185ef069204bc74b8fc08f0f139c06f414f829e1cfe0fb86ff9e92037a350c8231aad170606f85c3218116ee32f820f10fd10ae2e686fe870b196c3e48eeb1201099e037809504cd01b62dd806d070a10ac017414f829e0c8e58480de83830704191441386a618fc43d841287b71e1c7ff816885db3c1442c414f807a053a0cfc86f0a1a14144dc414f833e037c31f814f06a621ea0a7c19f0d42034c06f819f0d6a0bb4069819f01be0d844339201075a0df41ad8e991fd21f4c3ed87430eb60d141b9814f07b60a8c2c789cc833f067c06f8413113d162e32b85f10a921cfc3f582f10b1600b41d285c11d8237d2209c35301a63b2c20947eb9c9a36d23efcaf10b262bba3e3ccaf13651bce1a287eb1d2d17be2f785990b262dfa071cf3d01c51ad632b85f10de5067e35a80df033e134c0eb89b28d6b037c0cf82eb8bca006a0cfc32b01a60bac0cf46a18d22037c2e38edf06c2219a176c4b30d22198c4b885990d410bae31f869101be171c76f887b05d60bb435a84b312e215a235ac0df06c248041d6837d122e02847f4835b1d320b4c0cd86b50fb604843ad837305420f6c7b0882287b72504282894286c322246e68706833f034c19580df0b8e227c76f819f06c21f3c8c181fb0fbe08ac1ed80a105531424595419f833e166426b419f81a60cac06f85c7113e3b7c2cc812b1256191c74c87d30fb61d6c3cd82a901423fa4115819f0fbe42e23cdcb310a122c72154c7430b8e1e6c5ac82a90a060b4c5ab84290fbe25f41158b5d069214dc09688190f8d1e6e2e385090a0a2acc5b58caf08522d9c4be846b16ee14dc3cd48a395fe142457e489f895a26f243dc5c7190d143e590850e90d7417c85c481988d2354a3fbc93515e62ce439c8c208fd708ac09687528f5f27d433247a3944a142450946f38a92386c72685828ad324542cc85688d4315a487b426d8b9209b2335c94b0c6b143450a45af9d0a183217ac1f71b8218d417a45a1808a40ac02e413f827e13ea2a7d121087512a6282850d1355120e59c822f145d11de604889f163d0ebe0f78482874700b401583a30de60eba209c2f10a9e168448743dd85260b2a1edcb1716b6028456643c98bc636aa1bec37d10d50efe7fc8c0a875f171c35085bd0b710e4e2e3843e86cf22dc28488ba8697163449f43358b3216ba17cc2f911610ca634b866a85f3167c2ce8932852f028c04b82ca81a71a4c194829717c60a5c19a834b0fd60f24451841305f207dc0fa83672196441c17980d3019e13ec851839311ae20642c688e48727037c3d7829685f30d9c19a834b0fd618fc17c8de70c6218d416c896c86cf0cd41c9834b0fd60a5c451802b004203e417986370c6218d479a91b306ca0d9c1ed887b216a237214bc7eb07260d2c19a83af03d207d414b834b066a0efc32c86570d260ebc3f5839321460f74275892706ca0d9c3d14413858a1fdc2548fd287bb00ac19a83bf069618c417983af03ea03e21dfc335075e07a40fa87eb07260d2c1df8297852e236a1dfc3dd066a0d2c3f586930726428c23b88cd09d646cc1ed83bf082511de19a834b0fd60ebc46d839287bb0cd43f583af125a07a40fa90a307ba0a5c3e143dd9e6a0d9c1c9802b07ba11dc829492d8d26365a46dc69300b6088c46d8fd30719249e111838c923319642fb8682922f39ac2868a268f470efc2098d0907b61e8c21c490f884e1a822e0c54f0b81242661c850517fd24162828ae287530ea449f48fd939e143460248fb882210fa472c9cf0a0e30f240cc9d50a0e310220fce6318150ebe31f833506960be440c86310c6a0b648c387eb12da))) (q (q (ReplayFast.packedGroup 6 0x155435a828e85b3009c0a742c18d3e101a0a7c14f01be000c04e82d9010e171c7d9834f058244d216cc7fb0b32135c2cc8bb30b32155416c861f097d0b662cc90191b32284c07588be85af17541a786931d5a021c69e91af019e0b5c4448f0c822720b40898d5885af3ef434342c1835e06a415c882d047602a4211820683d310a42e3807f087504ee214813b09f905ee4f6850913d5053e5f1809c825f021c2ea81b3069e44d47d94113839a210a04ec0270226053c323859d0aaa00142cc82c101be171c191812f0fe625f42a491310b02238c1158429013a07fc1e7817b03d23a5c789830282f72da45b8817b16f611bc25e8496825f163c2cc86630aaa17bc29a8b3b05ae30ec0978ceb01da0efa16bc361095d053e2aa859901be2c242a685f10a9216d404e841a8227163c2cc82c101be0b5c0898647161243b452d8a4d029e44c43a281ff1a59044e06f8a41147a178c2a481130b6a254a16bc0df1612256a0a7ca5b149a1bcc0a783448583009c2cc859d01be0b5c16084ad069a09242e3836f0a3a1a7c33e80fb067e322415c8c7f016e0ab48bc846685af0b5c2cc80df1612116a16bc0df0b1e16641b082eb0d6a30ec28389cc859b229c8d942958d220a52157c20306ad0a562ba865b01ea1a0a147c58f0b322a4c2a6901914610a0601e87de833b0a2c0ce4267816a114212ec1770afd08f62f88d4a83ef363486841f5816233f20eac65f1e363b1412282431d4a22040ea80a7070223e425183a683df18f433e41e9964e140c59841d18dbe46ca0e0c5e522dd065e1ac86c4829f04bc5424135850204d208acefb0759044e2e183c881f3061c53a40f58bf217dc05440f397be041c56940d38d260d948ae409d81ee037a036c9c5135212d44d8402d88520972015caa301bd009e013802d004e00ac31f806d013a03cc23a8a7b1e0a009c16b863f0ec6348c06940f3804e01b416b863f00560cac3b1814f0f92484417840d3804e0b5c195865d041e070204ec0d3004e00ac03682d70656083c812811507e6053c31f8dfb0f1a35ac33d81e903ea044c3eb809510222074423889b036e37c2036c0d3005601b404e802701e6197418583e507cd03ce036802b004e034c04e84750cba338c27783e5096102766c786910202064c748406d832e053c819402b804e00ac016c68d067100ae079802b05ae009c10790250cae0c7c0ca814f01ea0464011853f041100ae013865703a203d407980d30c7e07dc1a98ecb05e200b4015802108f602740f7806d10c902760a780d3004e03cc0fb80f50b16099c07c809d047a14e4284828f0ccd07de07a87e080db17c42e4806c83a3053c81980f583a2009c07a865f05ae03cc10790250c7e2404893840083a3009c07a865f05ae03cc107814f2236008c29f87d4832f009c34884070d6a034c441814f052903de348887c81e7009c0a780d30c7e0cac32b81f706a6074407b823d0a363b2c13382af03de17540438d590c921fe4079886504e60a8410d822b01f218cc014802d041a160c29c905708fe0f8c2eb867f10aa16b409d81970f7206643ad850906f22df2157c0d3029e03dc19581f704ce134c01381d1047a1ad407c82af0a721424147caed18362ccc5be864d059903d607a802684db195c07441f7829e03dc10440f9967e24f45c58c2715f21ce462940f7804e0cac07ac65701a603a204ec1d1004d01f614185d91349009e851814f01ee009c04e83530c7e01f416b849f1ae246fc0f483db206647e47a3916080fb034c04e84d3004e03dc1e8814f04da01f407a80f90e2e0b640fb40f987a219642a2903309820404415867302c20f9c07c830a84db034c04e84d3004e03dc1e8814f03d207d40fbc2ed206501f6069802701ee027426983d106a6053c17b82d920660bb426089c3216e19cc1f3807d037d03de04e802706a6053c31f887b195e40ca013c09d06a6053c069863f09a60bd407b83f303de0ebc2ea8027003e321c1368a950aa103de31f809d01ee0b5c1a991bf05ea35c41958219070903de0a782f5013a134c06980f703ee0ba4157828f052a17742848c4f18362ccc5be8aed0a6e192c166c91b08d60b4c6c44295851e40f4147841f21fe14145718a1d0fea30fa147cb1f15aa2d8c50a8c0b08ee1fba0fbc09d03ee0a3a07bc14f013a134c17a80d306a603dc19082cd05e60b6c14a900905d21c4c284858d189d0ba65c185bf1e56120a14ac6310d220a5417485850e3605b40cc8308859b02741a980f70642134c0a780d3059a1544136432183ee17442b382f6859b02741a982cd044a0bda184c3090a0a2b8c1698b28859b02741a983d70d22053c17a80d3059a18c416d829505d2161438d816d03320c2681e83090a0a2b8c1ad8b28861340e41ba85050eb630f43808c1485eb02741a9863f10f603cc209832b05e903ce06983531d9607bc23880f285eb034c04e83530c7e21ec269814f04da35a42a8426796c61cfc48840f9881610fa04ec3510d921a3c2e6809d1bc2343415e863105b212ec421409d813a1914364863f161203e432d85cd0cde013c023843e81f30d443648645013a1a3c2e6902b2272196c16b80f900460334184832106d6225a04ec3510c8a0b5c32d86c90c7e35ac17a81e903ea02742e681d717ce154c1338638813b1914364865b05ae1a3c31f8b09013a) (ReplayFast.packedGroup 6 0xcac2f8852e80fb00b42358269004e0c94167813f08b60274104863b0d1a37bc33e89a50baa023c0ef807d0d9a209440582830f6a177c4ba407d804e0c94235809d041218ec016868d0cfa175404781df04d204fc22d82a31c6225d2016c46b04d2009c192802d137a0274104864f107a0abc1c0864d08d60274104864f0cea09a416789b30d0e31742eb85e7032613f427d8415085211a44d285391f36439a016c10513660ce423e846b04d2009c19282cf0cea080c047867b2096041419c8471003a04fc082867908b626cc09680db12ea0eec03e802d1e9101f614189a500fa1202238c9b3027e19ec05d8027064a116c0808d5309fe269420a847103b611fc39987b7105e0a0c32b85411382086482b447f88d62114134447188b61b3c6ca87b10b2a0a0a19cc0bb1ade184209fc9b30ffa1a3c23889bd10120ce423e914b027e11de15a894e88e311ac04e820908df193c3478669044e3de2235cd4f007a08221c0c3810a1214344d643818f42266a139c02706ad07ce2e9863d034e25cc0f988271e92470c1e58ed9093609cc807884f070109ce7a4827288a312e4266821484e7037c179804904e61654679420383e6209c24d8203239e18b40f68f4909d23bc43e1442d8c7a2172215c46909fe40da139c5f5009108de83b823683db3e4c04383550ba607cc0f6827285e72cf417988fd085a2e1c2158af706b6009c18d8a9e885723f4228835905e6009c54f842d170e0c6e18d80e11dba1cb43978f4f0eae2d44362431b810e0d5469e817103320c6a179c027153e10b45c38a3305e6316c8758f630e5e1d5c2158c67054638c41b98af706b21142215c027153e0bcc62d90eb1ec61cb47a78a330d1e11ac2378c65045e10ac7ae86c488df11ac32d87ae88d7009c54f82f318b643ac7b1872d1e9e28cc2168b8715ee3a5c6d9822b18ca2b6c31687ae85e7009c21682f318ce275c1ab8e67113243ec19c42f3885a2e1c1798a3288cf10b45c382f385460bcc1ac835b08a22bda179c027153e10b45c383730eae1d0c362822b045e3194602854304f60bca216c8fd17c610b46274451885a33c4627442d8a123012215ca33045e2a7c875872a84e3223c0798ce881030d842ea86910c5219e431284fb1c0a1a1c0c9829f036202047c39161018609c2210c0270555106e1cc85e1206a01d2142c2851531104e39a8a5485eb0bd435044078c0611821f9c34f0c7a20121bbc9ef16220fcc5ea803d000a037c7a481db158a191c33287d30e5e21141bb44018a82194445243f386ee2e6c6a78ac5059e193c34688ff0a120b945df872d1c061cc410a916b1df10dde0138a6a842b101c1bb8b4507e62e8c10a8ba908022eac6cf85e501bd10061bb8815168908561bb8b45042a20545d54215842a164c5d2437786ee10044fc43af845e212c76e4377875e104c5c788530a1a262c28483771741104e2098ba707e62e8c1d78215174a14f455c80df059e2eac82285d7103e2c121d7c40113f2104c5d38b05045e0eba200c413160a10041f98ba30d1a403c0878ab913161eec47a441388262ea410a8ba50836164c5d544138bca104a20dc3f317461a343278f49044a19a21d7cba905462c141d791b50836353c5d5441b842a1352209c3f3174645bc2a1868f239e0fcc5d183d187a23d22203c02714bd08560028215175615043a782251a3d085610a85f101bd0856203841317522a6c71a821518ba2eac5d180f308262ea42dd8406882731745d584130b322e8a209c40722de15242098df91a55104e0d38004880f3174200c0df17550fce2aa800487e31b9c2ba8759015101b6264806c87df28ec2848a3882e705cc0b780cf233d0f9e01e80f287b733fc30643d1839a08fc73f91250bd2170c307436d839a009c0fe42c1845e094c6ad90ae825f0b04097435d86da2f8c576435188520d741a8436d8a122b520a0c5d11f5d04ee09d8140812f026404b836c879f0fdc3bc43c98db21da424a844f10e237f21e1c18f1fcd0ebe55c91b516090e06346864f09ce02941c043ab87e20fbc04d8ab48653195419443a7857210b2174c62f05d10e26711844f1c550e166bc8d7307ee35d21c0c7c718b90b7e33082de86cb18ec34687f886231a442e8836507ae21241888e4f0a610de634b900e86d714345ff43658ba20f141c443518ba2150c0e484290b710d362d6835916150ce62e5904b227202ec0174211842233e219ac541017644da195c5430b690c863ec82a314110c7e0ed81ce86170f0c1e590768613170c293860c85ef407c604408f811e1ffc50542f5801e208c1288d6485bf0b7c8a042f38a0a30f2178c4210f990ba6319863712010a3e214843a850b2a942c68a9e84771424463408f8a121e72042c085078e023a0d8d145229602a2079c0df161203cc2aa828481e703cc06f8807047602742aa828f035606c42b482e90a9217cc84642e98b32198c2aa833509a20efa147c0f3047612cc708423b813a037c079828f100e08ec01382e8847706ac10384231122215411d882c85d3021c1aa8d3d02de033c8798d8485b718bc2f340f38b32135c04e82db01be03cc214820681e7037c17485490aaa167400288e30cc6027416c80270b320b6c19e835509d6131c28d8da317661e6c49588b501e50ba62c785990aaa2ee42ae42db8b32135c147c0df004e)) (q (ReplayFast.packedGroup 6 0x412c00e8325027a091417682f7215208bc0e785d909d60adc0ed8e510d9e213c2ff41a9807a06a20cbc03d032e06a66a79032832f000c02682490d96065c31e85d1138215040ea856107960c2c0ec83ba832f00f40f381a9032d079e6a7871c835306a402681df007a020c6a790210e420bdc15181ae835300f40d4413b8e5a3d3c39987b720661c84026824903ae0bdc29e822f027506a66a78208832f353c862413b869a1b12080c413010700b4041813b01be040209dc6930275044e01383ee82030404104833b1006044c01682a51c8e040401382ab17660fbc16981970226013411783430e8e1edc0809067104a29f20cbc699005a0d3c1ac838f071a193c418411382f6040601683f302024314016804d03e2391c0a7822f0c9e044c0cb8f34829f42cc6224113805a01340f882a505c2218c0fd8e470e8a1d1c77687b7022614245fd822f20ce20945fc411397de0b944924101805a0d3c08086930cfa00b41a781011bbe0134390814f05ee044c0d483590c4a19c4343414f805a020c08081e90006053c31287ca829f00b41a787e4822700b41a781011bbe1c84168802d069e377c026872102260d6416482f70a7208bc80385da8227020c016834f0d3a3aa48a28fbd0d3a32ac342911707210406080804d03be171c2e6825505a2053c117811306b21c9a089c04d045e079c150830d02261ccc3db90af0bae3bd20a7c88b0b1a053a12ac79b0b1a2094118cb190a122cb20f3c2d1009a077c1538252820301340ef85c70e420bdc08081af84a61fc438f4101809a173401680830e42171c17b81a906b208bc16881df02920a84186832f11523d8c3d48fb506ba1ccc396812d0e121edc7778255192e42bc08080af006e10543028c29083610ac24c8c54835314e411782d103be1b142ed87450e8e3bb43d2870905ce397c12984890c0a302a0a7c14f0a12312a0a7c8251801044e02681df06623d8c805808f9552142455640838106171c2e685d110d61f3c06f9033104a16342874083805a0d3c0418ddf2065020e01380830f9e00f40a7408387e600b2026c1e7010600b4026808f0226175416b885d1e3a06bc0d4862701ea16d2047c04d005a020c1d3808f20660b643e7411381061754026802d10ba1a4c78e86290c4a452c88b82b1022507c61548b168107023c04141e790c60132047c815009901660b8822b1a65013602c804d011d05ee013874c809b05ec8108231004e00b4043903300060d545488721009a1924134822b01c21a2c0b88fe50ead0136168808706aa076c0f381f11ec633e4396911722963d3c42a882d04560d240968171009a038432d831b06b20d542888101033237ac15f82a1105a073467c913f09fe109483b42699dba1cb47a782d106aa19246ac822b05420d2415f812d03321442118c17b116600b48108721040608260138a9084070d6c18d41dd99f24414017417b805a037c2e4817b0fb2021c147417b807a00b40bd81ed01e61f3a0bdc0df005a07b401e8519004e1b2c0718a9301e60c6c1ad81fa811f0164041ca090106023c77b85d10dfe037c21485430b7105b632d89d7195637043199145027f445c23b408f87ce020e6fb8a1480b309a415789f300b208246a7884d0106192c013879902f60d6c16886f30e8a1d0c776873d0eae3bec182837502420d9a041c2af004e1e64047826900b2353c42682090f4600b441a80831dee041419c813d08fa13fc20a882f0f6a03f4776872281070abc02c8209011e16343d140599a9e15ac157802d04d205ec013879905a2023c3d189f309e221341ad83811dee116c10181dd00b2020c20a8429106a14e462e85d721ce176c3da87b904623bb439e875b0e923bec1ba8345160205dc37686dd1eae3dbc18183010c9a3dac88e40fd8202375a02cc13f00b203f209fc02d04d21a3409f40fd80d600b4134813d0ca20cb4017820d081e351a041c269055e27cc04787a3005a0e0422d86511d4213fc31b847b08fa020c34686b51a8e148427482832092025403f90ef005d020e27f847d08f600b40138381010645241e680fd229219440b5816d00d219d40178ef108160832041c7a3005a009c3cc838108b6020c3968efb01c21d2c0b6408389fe11f431b802d02f6009c7a78e9704564124850867b087a451c0418cf88407009c3cc802d02f60d6c168884508ba1ac47a987330e5a066409687a70f6e3d3c3798e97106a08ac72f85390762000c30285ab0406105431b847d2092428467c867b010610f222dcef7004e1e64016817b06b60b440ed884508ba1ac47a987330e5a066409687a70f6e3d3c3798835224a397c29c83b10c0a16ac101841508fa1d2c8504381820a43ec19c4325827a11f46a942af86ca00b2141c3c3037d09a60168365141107166ac888d1059023e31d8695011e1f8a06dc5fb0389023e62e808f005a0d5450489f30cf61a5406d8ef7202a21341ad864f03ae32ac2bc85eb106a082429c8f790c960a841638fb106e602a43ab87b3222d08265108509141d080e504875309fe47ec41a40db811e00b41aa83530f3227cc33d8695202a21341ad80db05423de209fcd47098213a206dd015109a282434a845d03b642243678dc11b8618b4780865309d1023e016835502f501f60ed86fe805b04fc22d89b3005a01f44de863d0ba219f4346820901be) (ReplayFast.packedGroup 6 0x2b600080cd1c4236e46af80c9029605dc0318e2b015a0fd42078e271c460e2405a852300ae020c68c803f01a2046408d8863032a387c75e86a91c32384c12d8c7d052d03467dd802c815b38ac6af8001019a388401d8db9029606647378d0500ba009c68c816b004202b420d8e251be63884653855901a2046408d8e35014a0ba47118e3b07f607244c840d1807612342508e2307120e5c1fd86f704c60ee2066c411008a16cc11190e481730334055c027233d025601380fa811f018411f8137049238b4039828b1e75020e8618f7a80a315b46c8404d891a1dd2017c50b08bd002e22484068003389c71580010a46002a000ce2b0002388c05c8d190016018402b8e27088e020c0558051005e389c22380830182386413c8e13011e1dfc3be876d0eee1aec0268e25073645d42f08417092a36e427881471b2101367a58df3039a04da017ce2d005e0132028c0b31f4900be03080571c4e020c13f860704ce002a000c0db1c56389c22380010d861e0c04740019c5600040178e25074a025406080bf1c32376413f82791c5a384c2db8de91e96373c6f98d5f23820734081402f9c4e111c047877d0eee1aec017804d81823862017ce27194e09f413f82791c3e38b470980b91a323d2c6f981cd01a2388402880bf005e01346ec40d19e663dec27884f7029205146dc402f813602541ce840d005e0fb476a857701a1040612f8a3e8003000406dc0b91a31023e0418e270156117a000ce271c56111c04180ab00c200046c88053030e3ad2000c001001702fc6ec400180c2389c715844701060264047848d01b61d7405980010016030470c81011c4a07d420c824904a209342d38df31a5e384a080c05b1c69036e0418e2701563e92047ce2b02fa01847138447010602ac75a81990106016c4288857094214b2041ce2701061024714408387ea389c04d8ca700f2101471080c1017202fc1ce87191c3234646ec83ed0942127471586090a4605f46c88053011e09fc716808304c1023e713844700c202ac357408384f2384c2f881d280f3389c1ff8e22809b373c6af402d81fa020c089808f01b604040268105010608bc8da8079021a174415082d3005a1a5430785d7103e14f476f85eb14f904060418100821b020c07e8079021a044e0138bb280f301e406f8208821b009c34a85cd01b6023c0268105045e46d41508db30e8e1edc041815320a242ba082c08301fa01e406f802d11160aac17b85cd0d2a3b7a041c0db01fa023c03c80df009a0434041810511160bdc0a781df1c620a848b141058106043406d80fd009a01e404780df1b661d14776900b05c243144418ddd020a27a2041c10d011e036c07e808300f2037c026889502da40848c1822f1bba077c80587330e121edc12983a1215d043606d80fd011e0bec041807901be0134016810d10d6225438e888b0d1a351c6d984c10e8a3bb47b18d2509d10436041807901be044c3ec810d2041044e4eb85d101b6013403c808f2182044c0868dd5020a143a086c68f011e0bec041810d0059044e06d808f00f2037c02682f705e60416169822f0a7a46d41d0881e81b703f40168079011e0bec04180df01b61e6c3908695020a07c4086c4c11a8e186c274410581fa1e6c001802d009a01e406d85cd011e037c3908dd106a61d34805872d0d4a14e432790c1195608c48168469027d03f6086817b005a01e4086808f01be1c8406d82cf0226041409582e303b61b3c308813d01f904ae026808300f2043445182a301be1c843978757212e0dca089c08f059e01340418079021a228c15180df0e421a940f890552016077c1ac87330f521c243db83b11dea095c2eb80712162439a086c083011e01e406f811320420b4c026816d045e043484b8342821b013403c811302da08bc041808f021a1d143a38eed0f6e402c7b190672306076c0f0819682270434026824900f2023c06f82a306b638c48da837320aa076c11782870eae053c36782f70e860d1409680fc821b0434080c027020104360478079009a0a8c8da822f084101e602682490b8e00b40898429021a150c2dc8351078a01e419580250b79043608986cb011e020c026812b027604340cb858d230504ee09581130d9608c42c681f082570134124802d0226075c2e3808f05f6020c3cd889505c21bcc07987450e3a3bb4346900b1dbe2eca089c5c7011e0bec041804d005a1f6406d835b02261f3c07990330d1a3b7c53781df20aa38c443582a11b89044e04780830fb2036c1ad804d0492044c0e0886b06420dcc3ab80270e5e29bc6c08f628227036c04187d9011e0134124822b236a0a8c435868f07a10436151835b0eaa1bca047c13b022604ec086802d011e22cc06f80f3064a07ec0828338811f01340e7813b03aa04ac151802d021a023c041868d098207640d486cb1a8e0d1c27489c103f6077c0d741d9810604ec016810d0d1a1304026808f039e075409582a30b1a07ec0828d47067213a419286cf063e0d1a0eac13b009a092408681d701be11bc45941cf8276020c35541a98276138a0cbc08314cd05b604184de827700f40cb868f0276403c819413b832e1734860868f007a403c01684d3009a2a4439082f302763d8c0ed81df02da43120cbc03d0006020c0268249005a065c0d48d4f20421c7439082f30546163486285d10672)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0558dd902c6357c0ae8db90192059c0a480171c4611146538019004636440918e29006a14742948e2b0cfa12542a584f70866389201ac0171c46015c000800b015637640b18d5f0032008c6c881231c520334710839702ba36e40bf80631a0a0fd4064803b029206fc0c78e2b1c3e12543ba876b0ede1bac3b086a31d9a04c409989311e4e0edc29d82d508e613d40e582ff0c4500660058d0507ea02ac6ec81631abe05746dc80c902ce052400b8e2300ae329c01a81a106fe0e2c11182b90566387c6f984351bde00e41218e210032384a01acdd91c46111402b815d1b7238ac0c180ac804702ac6ec818d001634141fa803f02ba36e40b380171c46111402b8001194e468401180cd1f7614a4710811d1c5619f41cb803d0306036405682650c15008e05580231bb1005e00580ab1bb2341420780271c5208cc6af81231b22005c011d0d92341005e00580ab1bb20004682840f004e08cc6af8e290246364400b815d1b72018c206818d1c42121c1fa806903663a8c15b83e11f8e0cdc71582771c32111c0c1851f0c1221847ce4017831a009c01f8d0501123b1c0de882710c609c2005c0ab1bb2022c0c78e1f1c56062c6dc80231b22014c00b800b1c4234640588061000232dc022822300ba38a40138df307ea103409184911c46023c6af8d4101f600d405280b10292445c37881c71c4a384c1cf81088117008c6c880170016388468c80ab1bb2022c71481231abe3d1c1fa840d01b6387c1bf90d906c5036e71184930202014c7158e230162018428f808f0426479c712408f9c5a15bc301819c8117002c710804380020332011c00b1c42005c01180ab1bb2063408c8029023a449c6f58001196e088c714909310c606dc0b888e1149622b445c4023815637640c6800b1c4200040218117003a1b1c68c80ab1bb206340218f231abe00cc8918db902a2005c08b8101003a123405880011c46015c0118e25094a1bc2011c0ab1bb206347918d5f0066448c6dc8151022e031401480231c3e06043548e13051a023a011c18d022e008c744808b0cb21a443c34043891a005c0058e211a3202ac6ec866105be010c6af803301b60524001803d020a3a240458801021a388c08183ff041a1bc41798e2508ae15ba086c801094211641f08e291c5a3f6c204860317a904160018d190016388400b804301b605246af803305be12340558dd9031a1f7416e8103073a011411b41039c460ffc3788e25008a4482073c29308ae3f1a06dcd5f05be0bec0558dd9031a000465381b706de0dfc70f87dd22fa0b746dc81510ea2384c14682472256172411c4043801638840138816802f38640058e21015637640008027002e32dc71490e5008636440918d5f01f602ac6ec800b1c4232dc714840d1c46124c22286091a3205243e0802e8087002c710800121ca103471184451c3218241148045002e009c68c88171abe00cc021855f03d633ec06a8db902a200ba03bc4d70751010e0558dd9031a002c710800121ca103471184451c3218241148045002e34640588043037206dc28e836f08ca1e0435691a7055a384c124836c808734640058e21004e000487288171abe00cc2068e23088a38643048017029200be058889300e9005e00083f521c9002e2028d190016010c0208df31abe156401b8101002e1c0c7c88f2701ce0ef200bc0b10156376435e877f1ef6117c0a481510a3a0bf46dc400b8002017468c8037016201dc1118df30ab2005c716860300161dfc3b68f910f5622ac1de85a51c4613442078e28802f01dc0808d19044637cc06d8559004e00dc653802f0e063e4479386e1077a0e5400b83971c4a078c0f28e23115a03ac6948d5f0682467a017c0b10d7a1dfc0178f7a81b7000c0558dd90002062c06d84410892215415a833707ba38b206dc0ab1bb2062c2ac80370162036c0418f7b0a3a1af47d587031f22056c79383bd1abe039e00b80eb03c9036e0558dd90316009c00081490372147422f8f7f0efe357c7c880e7077901de0138d19006e02c40558dd900023864114860901b636e40c5810108c21df435d8f7b00ee0524124824d037206dc709869f06da3dfc6e4833f1abd036e30480b101b61184080c4471c55036e3be86bb1ef605240a880d181f6357a055c0010156364409281211c52357c0aa80cd0082388c7108e27072e0fdc01380b50c8636e406580d11a3205343b8850504b903460558d910242357c0208001024a38a40668e211c4e055471183f7004e190c6dc844502f2014c05680ab1b2204846af8001024a38a40668e211c4e0554711839707ee02d422282231be63c9c7c8877f0a4a117a056c0631c3208a43048f9d04fa09e470f81011c2502ae05680ab01a2389a055c0ad01aa38a409380ab1abd034605a9127091a000468780cd1c463884715838907f61dd42918eb8815b000405c8d5f024e38a4056801d01a2024a06cce231c5a15bc6ff86030b45024e00080ad003a01742078e2300ae389c22280b507ea036401480cd1c4236e46af80c9029605dc0318199194e38ac29180831a32036c70f819523220c6404988630206386411486091f3a09e413f8e131c5a097c76441038002007402e8027004603347108d5f04460a4468e8df30ab2040c367888e8207145465588ee81b7018c75e86a91c32384c146825b047d) (ReplayFast.packedGroup 6 0x8c71080111abe0034246802f1c46389c00a80b10eea11141fb814902a21db46dc877f1f4e0bf2017c083001200342508d911c56115424680111abe00bc0a88db91c4e111c045402f801a00446af80231c4200ec06c8008801b00446af8073001200346c88e2b0022357c06380231c42002c713802f008f388c021c40f1c6900be1fb84451bfa125437187730ded008e00480111abe10c468c801502ae32dc6ec400d81aa3dd2004c0511a3200340118149005e00246dc8e2b030600446af80c91c52002c01d848704de1b4436b86e90ece1e5c09984f11bd2389c201851f09b60ef426e848d01e6474c6844023805e014468c8e2b001236e471480111abe002c2188e271c42100c28f84870086136c26e848d0922198c0118d9100da3b0c0a58dd88087147c22384030022357c064800b0f221e3c3c986d30db21dfc1378bc308be052c6c880b71bb208d470c402f80a234647158e290022357c711848f0862389c710877523d60fe2004ce2b1c4e014468c8e290022357c005851f005e011c0ae8dd902fa02d40d186f90dba2f0c6c88191001200362188e20801302d428f800b02fa068c37c87930daa1bd403784150022357c00084030e160024006804300d602ca023c02f00a2346471480111abe002c2188e21090e2282017c0511a32389c714851f088e00446af814908623884201804708be1dfc36e802e808f389c71481490022357c28f8447001602d46ec80471b22124428380f8818b055c00a40739b72054400a40518022357c0ac8014808f3b1c6bf8ec28087147c71280111abe002c22a8e23091e1212017cbc300a1005600a80111abe010c0638d91019236e4062802f1c4e002c00082231c3218247378191224e045c336803d127d00560088d5f0086031c6c880c91b720644062802f00e200046f98015049222b41288e19051a0b2c4318116802b00446af8043019236e40638d91002a033471380b1006601cc35e876d0af60fd42068e23224e12346bb40439c4e03340688047005e0114021840d1ba60ddc2178fc51b2a088c3048e188087389c7118445019a010c7148047016200446af803300ea1b0c3c1805308bd03460218e291c4e02c40088d5f0066002c03a86bd0daa03c420480cd0022357c0198e271c52389402280b100ea1b0c3c1844300e2117c25a86f11c460e7420687108087010c066ce270022357c019800b1c423dec35e876d0daa03342018e29009a122407840cd9c4e388400580111abe00cc03880cd1c520344711840f01b622ba068cf7b0d7a3e443b680d1072e08142c683b6809b00446af80c7019236446dc8d0f224e013471140cd9ef61af436a80b1090e09bc00a8770805f389c05880111abe00cc00580cd1c5200bc7108403090e3dec3b886bd002a0a22017c6011c4e00446af8033008e38ac223802e819f011436340cd8c02389c0088d5f0066000406780db1c4603440668e2081a3111406840db816200446af803301b338ac055870d0db5033e3008e27016200446af803300e2033c711840f1c6a389422180750d861e0c23180d9196e37642918e2a81b3103c45740d187ee00ba067ce27088a18040088d5f00660ffc01740ab8022357c005848d094247c46c840959d9a023e6fe8e2a808f0fd4023408b80c200446af800b0002031c0c38e09223a09dc36d8d070d76373c6ec40638d2a204a027c48d092a449c6c84047808a000402e402380460e7420690e90dce0faa011c023008e14a420784ed10260eaa023cdd9004600446af851d001638ac0be840f0d8200de6828d188047008c6c88e211c5200446af84870016240c2488e2a80473884708818d1c5200446af848700160474194803d1221005e2e88004802302540088d1902c600b4708800b0046388471380111a32058c6ec81611b7205dc016851d029202d40d186fd0f0600040aa801723da388a011ce270046388c22280111a32058c6ec802d0a3a002c0a480b50002033471483fd00c5008e0088d19008e00043634011806e38840a4802d001600040668e290106389c0278dd902b63d1c6dc83f5081a388c001844501723644249817f0196004476881a504ee1bc42b780231121013e713802d006e38840418001019a38a403881490a3a002c0cc85330cea05bc0278e2307fa1114031c08b02f21c3c24980630de9013e206804e806f00dc041c0b11c4d00de0a4802d0a3a000401b8e2902aa457c7138e2307ea11140414037806e022e05c8d90806f00dc0a4802d0a3a002c04784931c4602ac0ad808a815700dc1d88071029200b428e800b194e36e40bf80cb00ea1ae435f86e90df604cc38784f11bb2059443d90ac811f00dc0a48e3f029200b428e800b1d9a1bec52c870f1b72056c6ec408b9bb20bbc387406b84ee02a2031c7690db20f4c00a810a809f013c7e2806b019e16c41ce85d100c605846a6920a80c7013c7e285d1004e03fa029c51f1c5500e61cb876b0eda1d843bf8f271be6088c70c80b70c120f3a00cc01923be24d200cc58f0695005e00083f702aa388a005ce270032002c0558dd90002329c00b80350032002c0558dd9031e063418e8d051ec21ef4413802704e2034201ac61d1ec1005e00c80171c46015c00580ab1bb200040dc81bb02ea062c0c7836f1b7238ac70f80631ec234d412486b31c31008e22b8e248033)) (q (ReplayFast.packedGroup 6 0x21f406f80110d22002c7eb85fd1b1a185427d81930dce458405f80a88023004486c847500b60154276847d08ea002c32b801d1b1a02148b080e91eea00ea02ac0550022009c00e8691001618541ac8fd70bae21f44418357101a019467489290c6a1f9c03981df06d501ce16882e70e5a3d3c894887480cb25e44c389d512ba274c4e5894b0546077c160405b801643646c68011004e007419e847509da016c1f840558782002a01dc21112b100466a7800b003a09b2005d1610076002c678886d0d22196c6c68055002207dc22b85f709fa13e40af815d0c5201943fc85a880cb1a44406806480df23044f080eb14290196032843880d700f4804406589fa04b486c816909da13e432d81f7004e33c41ac84b310da363403281c51d4901961d8847b08d20f1c0ee820b1a2e076c03280151ea6037c58f4065802a3d4c03080eb01be239a030cdb1091501560058575003a3d6a01dc37900170074005803b031e0154702862f0c4a13ec04b81b702be15f202ac03b031e002c6c680bf112d00ee005806b0839002e005806f017e00ea029c027067900ee7f386910d12362c31784fb0316363407a80df05e613e46c78f431a1201cc02f86910d12362c31784f908ae00ec13b801d09f6062c6c680f501be0a746c7811f1fce009c27883f500a60cf400080550ae639d202ac00100aa30b428e80651b4234046ce844700c2062428b4065800201546168d8f0a3a061c03a80651ce239943928e5480eb061c227849510f242ea037c01d012e063c00e8e2f031e0d64005807300de0a6c62e8027003a0cf43828e050c5e13ec09684f91a1208a42b781db05e600547a980e280e739e4035406f9c0a18bc0d8406b81861a446c586890c5e0a4c27c84570075002e00e8691001613f427c818b05b5002e005801d0d221a24702862f09f6063c05f81b702be2032029c15d0271002e0218d8d08ae002c44883610bfd00ee6c68d07030a1c1c27d400b8d2207cc005862f09f6009c00e83d702be0d5a00ecd8d0d22218c029806b22c206cc0d69151007606d443487cd01523f9c6c58689082a17e41498299004e18bc27d80dd22fa00a400e80890a5613b442484b303fa01bc18688fa80df0e0c1388fbd05ea19ac16c8a2b1d623454514406d8b26165c1bb406ba2c202940d982f080a72f8c040885c80a3216c61f401b8036014402980679a8e139401640539186019c464801b0b2a014c46540678b36006a029c05300b3380c016405180a2234202bc0430059014e462823b017617446ca86970802204a028c59f0b26166446188cb13822322027c64f1ad901362868bec808f248c5f684cf176d010e7df87fd0d36172c30b8047008609643068027058a33644048d3706ad012e10b8314808f1a6c70e804d008e030c02185cb0d36158c84381ef0c66013c0c782bd036e012c0af84fb0bda0dc2027c5cb0ac618b434d8686809b0b14023c69b1b91010e2e587ea807706d40d680d30dce02a201cd1910d0d00de8c9909f01ad00d667485c4806734140b9403194ee437c016803101be0cac2a1827b053220a41b091610bee2242018c3e7152d006e00d88ce805f1734309401b8646234401685cd003618ec3f48c870bda11dc1e1916080470d5404380590c91005654982848023002c448400d8bce0da4343400b9c0a0a7c6c5400981320a4c7d1400180020054067800d1c52389c0048e250022357c0058e2100760e642018487076a1d7c3b2875d0f2a08042d380df00a61372006c015001a3764004840f196e341421c401580f200346ec80091c4a00bc71191750046052400a8d190ed61ddc0ae8db9227a38aa011c023001a37647618e27005e00346ec8023031a388c0048e250002329c28e80351a3202c41ff91e8805f12340068dd9004606340048001194e0474893811905d236e400e805d10c646843de84ff001238940058e2b09ee00f449140239c46364401180111abe364406380091c4a388c1cd844b00ae00346ec8067005e45d401886db0eee1aec5e7841909e2169c71584f71b7200dc0a4815d1a3200cc03a80af00f61a8c70c8249038608b482e8e12806f00346ec818b07ea050c00e8ed28063388c6c880111abe031c005808e805f00446af80c7001602543b74023892a38aa006c023001a00da011ce2b1c4e148c05a80091c4a11340088d5f07ea008c711802f1c4200ec1cc845f0efe103c7c891711c5100be011840d1c45008e1fa80091c4a0e6c7158e270a4602d4226845f0efe008c3b68d76804712347158011091e013c24a804d1c51003600880c51abd0026713800d1bb238ac0118e23001200bc24680ab0dc61e7c018402f8046388c02180088047389c0118e2107ee11140068dd9016a00446af800b1c5600bc0be85230346117c0a5877f1b721db40278774805f002437a802f008e1bd401780390016008c71086f90eda38ac0068dd9001200443ba804f079201360498d908073008c71083f507ee38d4711400d9c4e003468c80231c4200240378001007e01741fa840f1c46015c1cb8445007201341ea856f08ae06140288e1f0db201ac70c860904fa45ec12488771b720604056406b80de002c00080e7011e3642028c3970022357c01d875f0ef63c9c1db8df30b1a088c1e780b71c3100be24680231c4200243b486d90eea388c0558e2a801b) (ReplayFast.packedGroup 6 0x141400e85430d6a033200ec03d01be00bc0278027003a0f9c5668a0d17fa29c41518663005e01ac898823d03fe0d640624051a3fa0a5404c807f00a2436442484ec80c3243429884570d6e10ea028c69123fa2464486402f806232ac06f880f005d012601e809d00160124433402f8b8e1a442f2802f01060b1c04040498d2220340278273007a0274005804910cd00c602880c7005a00c400580270c9e4372018c02d00a2031c005865b004e00c40798abc8063009c3278657005a031c02880430062002c28285931505014606480c7005a1a44005865b0cae1964316862500c221ec0508043016602b403e806d00c62104397850500a102ce25984510a660f140a08e5b0725028601680610016196c32c80f3181a018432d802d001603cc0fc8061018e12e432d802d0192190400580f301a236b43ed875b0fa21cc43e987430b4e3d9c05987290142359c09a830281a3013c0058bc680c303443168d27005a0344064864f0cb2002c81b80c70cb602ac3d680eb00c207241d8848b0f161cdc172890480c3076c03083b1154503460648b090c9e195c068805e8193193c32b802d018e002c06f80c905e6034400285911cc10346016800b018e0fd4067c5050045032601680430016193c20f864f0cae0bcc016800b0192165401140c98a0a031e016864f0cae031c02180c9019e0bcc605859506222e72067c02d018e010c32b862d019b349c2a3806d0b3e300a064c02d0092031e01686910016193c31280c701921fe43ea40c98c9e195c06382f3005a002c5f6865b15aa19645f0802714f22ffc29b82210e5a4032063c65b0cb203cc48a865b009e03cc0138a71159a007432086651ece36643e987db0e861d6c58b890706b6359c4d0831b1419013e063869303e6037c0638f49018e17442a185b9084647f402782cd0059013e063802d0c5a38cc1e2804f1afd031e0168be310c601d416c8866816703bc6cc4067a1fa3f1a031c02d00162f7202cc01d005600f45b1402b9a9e0076031802b16862d8400e859516b9007600e8b6300c62d84015859f1685007600e806301662d8200ec1a71a8e01640158aaf00c62d8400e84e8805700ac5b18067005a4354056c62d1a4d00ae015806780ce2d8c0798b5a80c700b45a9804316b627c40138a51015a2d8c0318b5d0a6e40545578e0320162d54396822100162d5a056cb5b00c6163c5ae406380c617045b14063805a018c113841c803b0bec00e87bd09ca02b200ec8e916aa009c52882cf13e202ec396900b108a2d6c0ed8d1f168616545ae821f003902ee39890971df102d61678efb0e5a1cc446c8d8a81672d6c01690d30b362d0a057ca8d0d1e0202026c64f009a00b465587fd083a020c15a4087833626aa026c023004e01345428beb033e00b470183651826286c25b81df0ab62482026c59b0047008c026808718820ddc8698c310a122faa043c5cd0046013402b800500ce221c546868f005a3e1448687d4809b021c191804c810f021c0158376810f174404387c50a262a345848fd8810f010c410404d87ce30da011c04d0046209c0f68049175a142c4c64051908a20fa024c69103e5008e0268023009202d42cc8b2516da2f9428689b5040600f456e4049816a10b45e682d90175008e0268023016600b409787d4804702cc5db804d016a01445b980c903b62ca401182690fa9008e0248b730192076c59480e1015e08ac01185c904ea021c06389ba8047221c15082bb236a2b8c14a8c330a1626ec01187410d1501260638048815f3e4c61c85c90fe602ba064c0c91f2630e42d38b7304921cb43988f4f0b1a0bcc8e988ed15c63054594864d0f7d0146028804c81933d8c594405181661f542ea8355010e00b4348843b1f7a1e1c38a404d809a0142062c37b20e5014605980b500a203240628a1d18722ca45b981df054638c40d7858d15c630fc8e982f2819302cc05a8051018a166406f85930d6a30d2062c6cf03b600ac50e8b2916e60a8c0d7907b187d014605980b5176e27ec5a38b07054601440ed8e31007a2aea028c0b3176e1bfc002404d816a02cc02683d907e60012026c05107e6031402689ba818f03b45f640c5805601460288c3910c602ee48f8add062e2f92028c05105b22b8c1678a1d0d26402c2c687330e5a0bcc3db8f4f0cae1ad461f8011165101467b285d70b32287459481df1ec6163439982f30f6e474402840b792a2143453640b5804e02cc5438a61004e16642c98a8113822a0a059c0670d1a009c5308b910166403c55d88f705ca14243968bad0e62380c10a891b160d02ce327883d168d00ae1e2802a816302c41278251196102c664c824d193501de00c8077061e00ec057c58d05e502b66a38052815701d4835409781f60256138808e81270be4039408f990219f2045ce890d0d022625483de810b02242cc80850a9902260448281020e3072044c58f0b260a04042c1070b9d005600c8027002a03ac035c06b077e4024079859317f1006600c8937125e166417940838d220e8c8b04081912e02a434282910c2501ee1aa8dbe80eb002c016407380ea23cc07e850500e500762a0801c80f31a340f9800480eb0ddc02b800480e7002c47b4065820e350a02dc9c1066900c60188aa480ab14a4213403b9a26132a00ec651062a1592008c85b103644a2005c6910016))) (q (q (ReplayFast.packedGroup 6 0x1b9409481070759005e004872f022900561fa8d51107232dc7698eaf0709004e01380b6801f1bfc7a48c3e80130394075899c800f013c40a87d48007006417940018026000411280170012000c33886770c2e103c00080070c7a189c312863b001d002600380090002000c31e86270c4a19c431d86770c2e003e10f858700290026003801700321034004801b000619c433b86170c76121c0078c0b19361824651401b800619c433b8617003232f466886091225003e31e863b090e15645ff4009800619c433b86170c7a18ec65f801b1949001e00b80190002000c31e86710c7619dc007821f000e32fc6528009081a185c00dccdb19a618242ac8c60801332b431386250c76335c2c38008800f00b40078017082219dc003863f01f600bc0b1843e800f000410f80170032189c312863b1916103c279800705e5003e259863b001e006c48e82b6803719e431f919f005203ec5038fe3008212cc3128478801f19dc0018679003609d400b8019000218f4313863b001e285c45c821f0dde42143c4401b8c76006405584b30c7a006c00e801f18f2156486c803a803f00fc03484b30c4a19c431d863f1fc608cc8cf802908f20c1a00ec63f190608cc05c8c95024a323a00dc001043e12cc00b8019000618f431386250ce218ec33b863f081a185c2c3807705e614cc1198006801f000c63c8c7f04a2003a00bc017000a006400080030c7a19e4338863b0cee18fc1128d05006609d4674801b006a31e463f8251003a168446a40178032000400186790c7619dc31f80bf044a3d1c02e8d05003e011413a801d00de005c14c82410b6e10f200ec677000619e413a863d0c7631e463f8c83001e15641288a2e800300b431e8cc70002001420283ff1982478c6614001800632ec663801d0a3a18f431d8609123a103c2088cc3198202440008219193a156400c8c60803b000c8fa401b8c7e03ea00bc003016231c4636824b18dd004e31286710d0500262b982f2800f32142b98c7a8007089c66380030012001c00b822708b2004c0248004802f000c00d8cd50446007400b401b800600141ff801a800f08740108003001218f4338863b0cee001c2d7805e800f00840038003000a18f431d805f113a0af4179859d145100863138625043a160a003c223000e006e1138cc6800f001c00d801d8006002433b801d1c6a221421b401d844e330c00183ff0009006e001863d0cee31dc00d8c7508760e7c02283cc8037000c2028004800f001c03882490035005e002863d0cee33542028017199d006e001863d0c4e189431d801d003608742c390c700bd007600180090cee29a200dc003004a44aa003c071000618f433b8007002f3d6401280450a9d001e0388003000a002433b800714d20fec650824f1969001e64f824f1965000e0018227000e18ec31f80090c7a189c312821d0446000464e8017198615cc2c382f300c6007430c801b125e155c485401d8c7a19e431d82f300c6131401e8cc9007200dc2088c8d1982041c2ac8aee802f19c431d840f06263322003c6270c4a030c00b8021000e0f8c10e8586800f030c00e863b002e001c06f802105e6012c10e8000809715cc2b88cc308b23332010c0210151005e3128671014a022a003c6270cee44b431d863f003a030c004863d0c4a19e433880a9002e1a9c00a8ccb198e023c04680dd1bd603ec6398c91191a052406580070846331200ec63b04360e1c029801d0186189431583631f72019c0c78326803b086c00e81ab070e030c31286710cee02bc045868711de1e1c103401d8c760e1c02980c30c4a18ac6b088bd064d005e052809b0611002600480170586000c00e4049880a330201cc63d0cf219c431d86770c7e025a00ec6250ce20742004c017001219dc8604009803a0a5c39d80170012030416540098c4e1894004401d8072005c31e86790ce218ec33b863f0092487c025818f0326065472183e500a6324c64680930242234c00e404b8dbe2152024c0170ce2185201cc0390ce22c8a01cc0170c4e189401c809f0013029c0044039802e189c31286790c7e00e4061820f036e281c05483e90b0d00e6016802f8ce214c2010c6250ce20a441498684803b03ec0474017802e18f431d8baf0059005e0018017003a0ad40178e42803b005c060821d0ce218ec113801d198600042b982f30612037a00bc0a30182087431e86790ce218ec33b863f058a089c01c80210172044400b8094804300b431286710cee18a472184ab1f76103c01083da807318943158f36805f1164634401d8942129a00bc679022e448c23680a508a500160178005003a194401686970cd2380c00b8d95009620ca017c02d005e002c41b402f803a20540178079003900be00e8d4f005e00b40058f11004500be0138039003a001403680171a3e015c1bb8049149e0a8c135802f0555012600e806d009200b4035802a80db00b4581806b8016033a024c01d000a015c1bb82a3002e347c039835b04d600bc1b987570e5e0b945cc4039802e00744f18a37000a015c03983771a3e2a9c0178ac30a7a17641d780eb156d00be2a18500803b00640168b9d0a0a002c5db4019805a00f4024801d005e00c434880df00f6013c07b810f0cc62ebc029801900720214646401d805e0074005802307ea037c2cf806d0d6a30ea00ec0df005e) (ReplayFast.packedGroup 4 0x1d4484400f8c9e20f46a7800e800b002c002400180020182004c0010af9001e00087f8800b00b400d8005003a004c00b805716e2001c2ca8b6e800f001c009801d11d600245588651004e380c529802b002a2d9200bc01d0026005c5b6401d902a001a00dc3f50045005e0268006802b03ac05a4013801200b4003836f001f1a5c3278d4700aa14c2004cd4f000f00640008027150e008c1fa800717da02ac023802d0d221fe450e80091882010c8528c3880130004003802d0d221fe450e8027150e02ac5f680eb16523b7439787570e661edc011859b18720fcc5b9800905462b8c1b9805106b230fc6c785df00b6119a004c2a306b609ac718905503b6003c61c4007922e008c0138681000e1f54004802d0a3a0d7c26c914f23fd00260038027005a14744a889bb06be136433287d30f0a004c004899d0b123c1c0ed862109160ecc0f089b4802726dc00385971375001e0038013136e00544da80570b2a26e200ac007002616444db4013802a00b434b87ec800f143401380fb0026039400a802d000e01640cd8e0317ae130c6bd8d55066620ec0328ac8802b00b42708015002e004c004801b0336353c4b182cf1df602ec396401b800e0df200bc007010e2d9200ac02d09c202240038027005a138407d8013001200542598333002e)) (q (ReplayFast.packedGroup 2 0x2a006c0a30019002e016800b004500460ef8f630e661cb43db8f4f05a20042004c00900590066282801e801300243fe85cd05d6002c34780311956020c1b88081017a1072009c0190025008e00c87d480430064439401f803229e200ec0191429006e00c8b1e802f00646054015805a00640058e5c8027) (q (ReplayFast.packedGroup 1 0x1428286910016001c00d801d0012005c01880010026163400880030d6a0052000c691004200c42e88683001a000200cc02d0032001200fc00f17c6) (ReplayFast.packedGroup 0 0x2d001e009c00c802d003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29006 : (runProg 6 (evenMask 217) (s29006,get4 s29006 0) p29006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h68 h76 h84 h93 h102 h104 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4068 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z938 u20 20),Z5253,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 Z1826 52),(R Z5779 u106 106),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2878,(R Z7522 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u102 Z289 102),Z4631,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1141 7),Z5391,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2143 46),(R Z6130 u28 28),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u127 Z3255 127),(R (R Z7759 u28 28) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4847 u76 76),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R Z1362 u28 28),(R Z5518 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6907 u28 28),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3489⟩,⟨⟨(R u7 Z719 7),Z4985,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1642,Z5640,Z1642,Z1642⟩,⟨(R Z2660 u116 116),(R Z7160 u111 111),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4260 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),Z5293,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1899 102),Z5805,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2947 57),(R Z7589 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4741 u76 76) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z5412,Z1182,Z1182⟩,⟨Z2224,Z6374,Z2224,Z2224⟩,Z3318⟩,⟨⟨Z547,(R Z4880 u76 76),Z547,Z547⟩,⟨Z1390,(R Z5556 u93 93),Z1390,Z1390⟩,⟨Z2461,Z6973,Z2461,Z2461⟩,Z3531⟩,⟨⟨Z779,(R Z5015 u106 106),Z779,Z779⟩,⟨(R u65 Z1694 65),Z5673,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R (R Z7252 u28 28) u104 104),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4403 u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1072,Z5324,Z1072,Z1072⟩,⟨Z1977,Z5835,Z1977,Z1977⟩,⟨Z3018,(R Z7648 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4782 u76 76),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1223,Z5449,Z1223,Z1223⟩,⟨Z2250,(R Z6538 u28 28),Z2250,Z2250⟩,Z3378⟩,⟨⟨(R Z646 u93 93),(R Z4927 u106 106),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1464,(R Z5584 u93 93),Z1464,Z1464⟩,⟨(R u121 Z2535 121),Z7047,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3589⟩,⟨⟨(R Z810 u76 76),Z5038,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1741,Z5691,Z1741,Z1741⟩,⟨(R Z2771 u125 125),Z7334,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4561 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z5355,Z1114,Z1114⟩,⟨(R Z2053 u38 38),Z5860,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3060 121),(R Z7720 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z440,(R (R (R Z4816 u76 76) u93 93) u106 106),Z440,Z440⟩,⟨Z1288,Z5485,Z1288,Z1288⟩,⟨Z2274,Z6886,Z2274,Z2274⟩,Z3428⟩,⟨⟨Z683,(R Z4956 u106 106),Z683,Z683⟩,⟨(R Z1579 u63 63),(R Z5614 u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2607 u116 116),Z7101,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3633⟩,⟨⟨(R Z885 u20 20),Z5206,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1796,(R Z5759 u106 106),Z1796,Z1796⟩,⟨(R Z2851 u63 63),(R Z7447 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4096,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z943,(R Z5269 u106 106),Z943,Z943⟩,⟨(R u52 Z1835 52),(R Z5784 u106 106),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2897 52),(R Z7552 u104 104),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z294,Z4655,Z294,Z294⟩,⟨(R u7 Z1148 7),Z5397,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2154 46),(R Z6150 u104 104),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7782 u104 104),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z514,(R (R Z4862 u76 76) u106 106),Z514,Z514⟩,⟨(R Z1366 u28 28),(R Z5525 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6920,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3501⟩,⟨⟨(R u7 Z725 7),(R Z4992 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1651,Z5647,Z1651,Z1651⟩,⟨(R Z2664 u116 116),Z7182,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4304,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5298,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1905 102),Z5814,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2952 121),(R Z7593 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4746 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1205 u20 20),(R (R Z5421 u93 93) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2237 u111 111),Z6422,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3322⟩,⟨⟨(R Z569 u28 28),(R Z4885 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1421,(R Z5564 u93 93),Z1421,Z1421⟩,⟨Z2499,Z6983,Z2499,Z2499⟩,Z3550⟩,⟨⟨Z787,(R Z5019 u106 106),Z787,Z787⟩,⟨(R u65 Z1701 65),Z5677,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z7293,Z2735,Z2735⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4451,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5335 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5841,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),Z7672,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4793 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1228,(R Z5465 u106 106),Z1228,Z1228⟩,⟨Z2254,(R Z6554 u28 28),Z2254,Z2254⟩,Z3385⟩,⟨⟨Z652,Z4934,Z652,Z652⟩,⟨(R (R Z1472 u30 30) u61 61),Z5591,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),Z7057,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3596⟩,⟨⟨(R u1 Z823 1),Z5044,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,Z5696,Z1754,Z1754⟩,⟨(R u126 Z2807 126),(R Z7356 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4568 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,Z5359,Z1121,Z1121⟩,⟨Z2083,Z5869,Z2083,Z2083⟩,⟨(R Z3119 u116 116),(R Z7737 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z454,(R (R Z4828 u76 76) u106 106),Z454,Z454⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5490,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6890,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3441⟩,⟨⟨Z695,Z4961,Z695,Z695⟩,⟨(R u127 Z1597 127),Z5622,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2612 u116 116),Z7109,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3642⟩,⟨⟨(R u84 Z892 84),(R Z5223 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1808,(R Z5764 u106 106),Z1808,Z1808⟩,⟨Z2855,Z7470,Z2855,Z2855⟩,(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4116,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R Z5273 u106 106),Z958,Z958⟩,⟨(R u68 Z1859 68),Z5791,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2927 u104 104) u116 116),Z7567,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4675,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),Z5401,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,(R Z6254 u28 28),Z2196,Z2196⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7836 u104 104),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z532,(R (R Z4866 u76 76) u106 106),Z532,Z532⟩,⟨Z1373,(R Z5530 u93 93),Z1373,Z1373⟩,⟨Z2403,Z6940,Z2403,Z2403⟩,Z3517⟩,⟨⟨(R u71 Z742 71),Z4996,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1656,(R Z5664 u106 106),Z1656,Z1656⟩,⟨(R u52 Z2669 52),(R Z7217 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3726⟩⟩,⟨⟨⟨Z35,Z4344,Z35,Z35⟩,⟨Z1038,Z5304,Z1038,Z1038⟩,⟨(R u102 Z1957 102),Z5820,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2957 121),Z7606,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4770 u76 76) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,Z5435,Z1210,Z1210⟩,⟨(R Z2241 u111 111),Z6450,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3333⟩,⟨⟨Z620,(R Z4890 u76 76),Z620,Z620⟩,⟨Z1427,(R Z5569 u93 93),Z1427,Z1427⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R Z6996 u28 28) u104 104),(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,Z3566⟩,⟨⟨Z799,Z5027,Z799,Z799⟩,⟨Z1712,Z5682,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),Z7308,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4477,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z5342 u106 106),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5847,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z7684,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4797 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5469 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,(R Z6610 u104 104),Z2258,Z2258⟩,Z3412⟩,⟨⟨Z657,Z4944,Z657,Z657⟩,⟨(R u126 Z1544 126),Z5595,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2551 121),(R Z7072 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3611⟩,⟨⟨(R u65 Z847 65),Z5051,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1777,Z5702,Z1777,Z1777⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7377,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3858⟩⟩,⟨⟨⟨Z247,(R Z4580 u106 106),Z247,Z247⟩,⟨Z1126,(R Z5376 u106 106),Z1126,Z1126⟩,⟨(R u57 Z2097 57),Z6058,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3200 126),(R (R Z7749 u28 28) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z462,(R Z4836 u76 76),Z462,Z462⟩,⟨Z1336,Z5496,Z1336,Z1336⟩,⟨Z2295,Z6894,Z2295,Z2295⟩,Z3447⟩,⟨⟨(R Z703 u110 110),(R (R Z4969 u93 93) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1614,Z5629,Z1614,Z1614⟩,⟨(R u52 Z2620 52),Z7122,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3649⟩,⟨⟨(R u84 Z902 84),(R Z5237 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1816 u67 67),(R Z5769 u106 106),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u127 Z2862 127),Z7489,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4216 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R u68 Z999 68) 84),Z5285,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R Z1894 u38 38),Z5799,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2939 57),(R Z7578 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4704,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5406,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,Z6354,Z2212,Z2212⟩,(R u126 Z3303 126)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4873 u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1386,(R (R Z5546 u93 93) u106 106),Z1386,Z1386⟩,⟨(R Z2426 u63 63),(R Z6961 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3524⟩,⟨⟨Z758,Z5000,Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z5668 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2677 52),(R Z7235 u111 111),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4376 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1049,(R Z5317 u106 106),Z1049,Z1049⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5826,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7634,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4775 u76 76),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u84 Z1219 84),Z5445,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2245,Z6478,Z2245,Z2245⟩,Z3372⟩,⟨⟨Z626,(R Z4896 u76 76),Z626,Z626⟩,⟨(R u84 Z1435 84),(R Z5575 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2512 57),Z7037,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3572⟩,⟨⟨(R Z806 u76 76),Z5033,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1736,Z5687,Z1736,Z1736⟩,⟨(R Z2766 u125 125),(R Z7322 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3809⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4492,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1103,Z5348,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z5854,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7692 u28 28) u104 104),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4807 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5478,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2262,Z6650,Z2262,Z2262⟩,Z3422⟩,⟨⟨(R u46 Z670 46),Z4948,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1553,(R Z5610 u106 106),Z1553,Z1553⟩,⟨(R u52 Z2576 52),Z7084,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3616⟩,⟨⟨Z859,Z5196,Z859,Z859⟩,⟨Z1791,(R Z5754 u106 106),Z1791,Z1791⟩,⟨Z2826,(R Z7413 u28 28),Z2826,Z2826⟩,Z3863⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4615,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1132 7),(R Z5380 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z6114,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),(R (R Z7754 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4842 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1340,Z5504,Z1340,Z1340⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z6898 u111 111),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3471⟩,⟨⟨(R u7 Z710 7),(R Z4977 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5634,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2655,(R (R Z7132 u28 28) u104 104),Z2655,Z2655⟩,Z3670⟩,⟨⟨(R u84 Z906 84),Z5249,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1820,(R Z5774 u106 106),Z1820,Z1820⟩,⟨(R u127 Z2866 127),Z7503,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4084 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),Z5255,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1829,(R Z5780 u106 106),Z1829,Z1829⟩,⟨(R u52 Z2884 52),(R Z7525 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u102 Z291 102),Z4636,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1143 7),Z5392,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2147 46),Z6138,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7763 u28 28) u111 111),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z493,(R (R Z4859 u76 76) u106 106),Z493,Z493⟩,⟨(R Z1363 u28 28),(R (R Z5522 u93 93) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6911,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3491⟩,⟨⟨(R u7 Z720 7),Z4986,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1644,Z5641,Z1644,Z1644⟩,⟨(R Z2661 u116 116),(R Z7163 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4276 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R u68 Z1008 68) 84),Z5294,(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨(R u102 Z1900 102),Z5808,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7590 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4743 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,Z5413,Z1197,Z1197⟩,⟨Z2230,(R Z6382 u104 104),Z2230,Z2230⟩,Z3319⟩,⟨⟨Z550,(R Z4881 u76 76),Z550,Z550⟩,⟨Z1391,(R Z5559 u93 93),Z1391,Z1391⟩,⟨Z2463,Z6975,Z2463,Z2463⟩,Z3545⟩,⟨⟨Z780,(R Z5016 u106 106),Z780,Z780⟩,⟨(R u65 Z1695 65),Z5674,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z7253 u28 28),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4404 u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1073 u93 93),(R Z5328 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1981 7),Z5838,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z7654,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4787 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1225 84),Z5450,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2251,(R Z6542 u28 28),Z2251,Z2251⟩,Z3380⟩,⟨⟨Z647,Z4929,Z647,Z647⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5588 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z7049,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3591⟩,⟨⟨Z811,Z5039,Z811,Z811⟩,⟨(R u102 Z1744 102),Z5693,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 Z2800 126),Z7337,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4564 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z5356,Z1116,Z1116⟩,⟨(R Z2054 u38 38),Z5863,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3071,Z7722,Z3071,Z3071⟩⟩,⟨⟨Z443,(R (R Z4819 u76 76) u93 93),Z443,Z443⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5486,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2276,Z6887,Z2276,Z2276⟩,Z3430⟩,⟨⟨Z689,Z4958,Z689,Z689⟩,⟨(R u127 Z1586 127),(R Z5615 u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2608 u116 116),Z7103,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3635⟩,⟨⟨(R Z887 u20 20),Z5210,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1797,(R Z5761 u106 106),Z1797,Z1797⟩,⟨Z2852,(R Z7449 u28 28),Z2852,Z2852⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4100,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z945 84),(R Z5270 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1846,(R Z5786 u106 106),Z1846,Z1846⟩,⟨Z2913,Z7553,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z305 7),Z4660,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z5398,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2160 u58 58),Z6154,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7818 u104 104),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z515,(R (R Z4863 u76 76) u106 106),Z515,Z515⟩,⟨Z1368,(R Z5526 u93 93),Z1368,Z1368⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6921,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3503⟩,⟨⟨(R u71 Z733 71),Z4993,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,Z5648,Z1652,Z1652⟩,⟨Z2665,Z7196,Z2665,Z2665⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4308,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5299,Z1023,Z1023⟩,⟨Z1914,Z5817,Z1914,Z1914⟩,⟨(R u121 Z2953 121),(R (R Z7594 u28 28) u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,(R Z4747 u76 76),Z334,Z334⟩,⟨(R Z1207 u20 20),(R Z5423 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2238 u111 111),Z6426,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3323⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4886 u76 76),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R u84 Z1422 84),(R Z5566 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),Z6986,(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,Z3551⟩,⟨⟨Z788,Z5021,Z788,Z788⟩,⟨(R u65 Z1703 65),Z5678,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7295,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4460,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5336 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5843,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),(R Z7673 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4794 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,(R Z5466 u106 106),Z1232,Z1232⟩,⟨Z2255,(R (R Z6558 u28 28) u111 111),Z2255,Z2255⟩,Z3386⟩,⟨⟨Z653,Z4935,Z653,Z653⟩,⟨(R u126 Z1539 126),Z5592,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2547 121),Z7062,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3608⟩,⟨⟨Z833,Z5045,Z833,Z833⟩,⟨(R u102 Z1757 102),Z5698,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 Z2809 126),(R Z7358 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4571 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,Z5360,Z1123,Z1123⟩,⟨(R u57 Z2086 57),Z6030,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3120,(R Z7742 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z456,(R Z4830 u76 76),Z456,Z456⟩,⟨Z1325,Z5491,Z1325,Z1325⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6891 u28 28),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3443⟩,⟨⟨(R Z700 u110 110),Z4963,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1598 127),Z5625,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2613,Z7112,Z2613,Z2613⟩,Z3644⟩,⟨⟨(R u84 Z894 84),(R (R Z5225 u93 93) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1813 u67 67),(R Z5765 u106 106),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u127 Z2856 127),(R Z7474 u104 104),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4192,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u67 67),(R Z5274 u106 106),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5793,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2928 u104 104),(R Z7568 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z317 7),Z4688,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5403,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,(R Z6310 u28 28),Z2198,Z2198⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7837 u111 111),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z535,(R Z4869 u76 76),Z535,Z535⟩,⟨Z1375,(R (R Z5543 u93 93) u106 106),Z1375,Z1375⟩,⟨Z2412,Z6950,Z2412,Z2412⟩,Z3519⟩,⟨⟨(R u71 Z745 71),Z4997,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1658,(R Z5665 u106 106),Z1658,Z1658⟩,⟨(R u52 Z2671 52),Z7221,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4356,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5305,Z1044,Z1044⟩,⟨(R u102 Z1960 102),Z5821,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2961 121),(R Z7618 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4771 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),Z5436,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2242,Z6462,Z2242,Z2242⟩,Z3337⟩,⟨⟨Z621,(R Z4891 u76 76),Z621,Z621⟩,⟨(R u84 Z1429 84),(R Z5570 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2506 u104 104) u110 110),Z7003,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3568⟩,⟨⟨Z800,Z5029,Z800,Z800⟩,⟨Z1726,Z5683,Z1726,Z1726⟩,⟨Z2757,Z7309,Z2757,Z2757⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4480,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5344,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z5848,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),(R Z7688 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4801 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5470 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,Z6614,Z2259,Z2259⟩,Z3413⟩,⟨⟨(R u46 Z659 46),Z4945,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u126 Z1545 126),Z5596,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2556,Z7076,Z2556,Z2556⟩,Z3613⟩,⟨⟨(R u65 Z849 65),Z5052,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5703,Z1787,Z1787⟩,⟨(R u126 Z2816 126),(R Z7383 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3859⟩⟩,⟨⟨⟨Z268,(R Z4584 u106 106),Z268,Z268⟩,⟨Z1127,(R Z5377 u106 106),Z1127,Z1127⟩,⟨(R u57 Z2100 57),(R Z6062 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3201 126),(R Z7750 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z472,(R (R Z4839 u76 76) u106 106),Z472,Z472⟩,⟨Z1337,Z5497,Z1337,Z1337⟩,⟨(R u46 Z2304 46),Z6895,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3449⟩,⟨⟨(R Z704 u110 110),(R Z4971 u93 93),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5630,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2623 52),(R Z7129 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3651⟩,⟨⟨(R u84 Z903 84),Z5240,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1817 u67 67),(R Z5770 u106 106),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2863,(R Z7491 u28 28),Z2863,Z2863⟩,(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4228,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1001 84),Z5289,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1895 u38 38),Z5800,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2941 57),Z7582,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4716,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5408,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2213,Z6358,Z2213,Z2213⟩,(R u126 Z3304 126)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4874 u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1387,(R (R Z5547 u93 93) u106 106),Z1387,Z1387⟩,⟨(R Z2427 u63 63),Z6965,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3525⟩,⟨⟨Z770,(R Z5012 u106 106),Z770,Z770⟩,⟨(R u1 Z1672 1),(R Z5669 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2678 52),Z7242,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4384 u93 93) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,Z5320,Z1053,Z1053⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5829,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7637,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4777 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1220 84),Z5446,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2246,(R Z6494 u28 28),Z2246,Z2246⟩,Z3373⟩,⟨⟨Z629,(R Z4898 u76 76),Z629,Z629⟩,⟨(R u84 Z1438 84),(R Z5578 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2516 57),Z7038,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3574⟩,⟨⟨(R Z807 u76 76),Z5034,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1737 u38 38),Z5688,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2767 u125 125),Z7326,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3818⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4504,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1105,Z5349,Z1105,Z1105⟩,⟨Z2038,Z5855,Z2038,Z2038⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7699,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4808 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5481,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2264,(R Z6674 u104 104),Z2264,Z2264⟩,Z3424⟩,⟨⟨Z679,Z4949,Z679,Z679⟩,⟨Z1554,(R Z5611 u106 106),Z1554,Z1554⟩,⟨(R (R Z2585 u54 54) u58 58),Z7089,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3619⟩,⟨⟨Z864,(R Z5198 u106 106),Z864,Z864⟩,⟨Z1792,(R Z5755 u106 106),Z1792,Z1792⟩,⟨Z2848,Z7417,Z2848,Z2848⟩,Z3864⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4616,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u7 Z1135 7),Z5386,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z6118,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),(R Z7755 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4843 u76 76),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1341,Z5506,Z1341,Z1341⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6900,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3472⟩,⟨⟨(R u7 Z713 7),(R Z4981 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1634,Z5635,Z1634,Z1634⟩,⟨Z2656,(R Z7133 u28 28),Z2656,Z2656⟩,Z3689⟩,⟨⟨Z910,Z5250,Z910,Z910⟩,⟨(R u52 Z1821 52),(R Z5775 u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u127 Z2868 127),Z7506,(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4088,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z941 u20 20),Z5256,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u52 Z1830 52),(R Z5781 u106 106),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2885 52),Z7533,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u102 Z292 102),Z4640,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1145 7),Z5394,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2149 46),Z6142,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7770,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z496,(R (R Z4860 u76 76) u106 106),Z496,Z496⟩,⟨(R Z1364 u28 28),(R Z5523 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6917,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3498⟩,⟨⟨(R u7 Z722 7),Z4988,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1646,Z5644,Z1646,Z1646⟩,⟨(R Z2662 u116 116),Z7174,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4284,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R u68 Z1010 68) 84),Z5295,(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨(R u102 Z1902 102),Z5809,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2949 121),(R Z7591 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4744 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1202,Z5415,Z1202,Z1202⟩,⟨Z2235,Z6386,Z2235,Z2235⟩,Z3320⟩,⟨⟨Z553,(R Z4883 u76 76),Z553,Z553⟩,⟨Z1392,(R Z5560 u93 93),Z1392,Z1392⟩,⟨(R u46 Z2469 46),Z6976,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3546⟩,⟨⟨Z782,(R Z5017 u106 106),Z782,Z782⟩,⟨(R u65 Z1698 65),Z5675,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z7278 u104 104),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4412 u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1074 u93 93),(R (R Z5330 u93 93) u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1984 7),Z5839,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z7661,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R (R Z4789 u76 76) u106 106),Z387,Z387⟩,⟨(R u84 Z1226 84),Z5451,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2252,(R Z6546 u28 28),Z2252,Z2252⟩,Z3382⟩,⟨⟨(R Z649 u93 93),Z4930,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5589,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z7054,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3593⟩,⟨⟨(R u1 Z814 1),Z5040,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1750 102),Z5694,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 Z2803 126),Z7347,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4565 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,Z5357,Z1118,Z1118⟩,⟨Z2055,Z5864,Z2055,Z2055⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7734 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4823 u76 76) u93 93),Z452,Z452⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5488,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2285,Z6888,Z2285,Z2285⟩,Z3433⟩,⟨⟨Z690,Z4959,Z690,Z690⟩,⟨(R u127 Z1588 127),Z5617,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2610 u116 116),Z7107,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3637⟩,⟨⟨(R Z888 u20 20),(R Z5212 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1799,(R Z5762 u106 106),Z1799,Z1799⟩,⟨(R u127 Z2853 127),Z7455,(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4103,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z947 84),(R Z5271 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u68 Z1848 68),Z5789,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7554 u111 111),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4667,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z5399,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R Z6194 u28 28),Z2189,Z2189⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7833 u104 104),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z519,(R (R Z4864 u76 76) u106 106),Z519,Z519⟩,⟨Z1370,(R Z5527 u93 93),Z1370,Z1370⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6926,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3505⟩,⟨⟨(R u71 Z736 71),Z4994,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1654,Z5650,Z1654,Z1654⟩,⟨(R u52 Z2667 52),Z7203,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4316 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1030,Z5300,Z1030,Z1030⟩,⟨Z1923,Z5818,Z1923,Z1923⟩,⟨(R u121 Z2955 121),(R Z7596 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4748 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1208 u20 20),(R Z5424 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2239,Z6434,Z2239,Z2239⟩,Z3326⟩,⟨⟨Z599,(R Z4887 u76 76),Z599,Z599⟩,⟨Z1424,(R Z5567 u93 93),Z1424,Z1424⟩,⟨(R (R (R Z2502 u104 104) u110 110) u111 111),(R Z6992 u28 28),(R (R (R Z2502 u104 104) u110 110) u111 111),(R (R (R Z2502 u104 104) u110 110) u111 111)⟩,Z3563⟩,⟨⟨Z794,Z5022,Z794,Z794⟩,⟨(R u65 Z1704 65),Z5680,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7296,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4464,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z5337 u93 93),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5844,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z7674,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4795 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5467 u106 106),Z1235,Z1235⟩,⟨Z2256,(R Z6566 u28 28),Z2256,Z2256⟩,Z3388⟩,⟨⟨Z654,Z4940,Z654,Z654⟩,⟨(R u126 Z1541 126),Z5593,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),Z7068,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3609⟩,⟨⟨(R u65 Z843 65),Z5048,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u106 106),Z5699,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7364,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4577 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R Z5374 u106 106),Z1124,Z1124⟩,⟨(R u57 Z2089 57),Z6046,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3121 u116 116),(R Z7744 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z459,(R Z4831 u76 76),Z459,Z459⟩,⟨Z1326,Z5492,Z1326,Z1326⟩,⟨(R (R Z2292 u76 76) u106 106),Z6892,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3445⟩,⟨⟨(R Z701 u110 110),Z4964,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1600 u93 93),Z5626,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u52 Z2617 52),Z7114,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3645⟩,⟨⟨Z897,(R Z5228 u93 93),Z897,Z897⟩,⟨(R Z1814 u67 67),(R Z5766 u106 106),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u127 Z2859 127),(R Z7476 u111 111),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4196,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z997 84),(R Z5275 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,Z5794,Z1871,Z1871⟩,⟨(R (R Z2929 u104 104) u116 116),Z7572,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4695,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5404,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,Z6318,Z2207,Z2207⟩,(R u126 Z3301 126)⟩,⟨⟨Z538,(R Z4870 u76 76),Z538,Z538⟩,⟨Z1379,(R (R Z5544 u93 93) u106 106),Z1379,Z1379⟩,⟨Z2423,Z6953,Z2423,Z2423⟩,Z3521⟩,⟨⟨(R u71 Z748 71),Z4998,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R Z5666 u106 106),Z1659,Z1659⟩,⟨(R u52 Z2672 52),Z7227,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4360,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,Z5310,Z1046,Z1046⟩,⟨(R u102 Z1969 102),Z5823,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2962 121),(R Z7620 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4772 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1215 84),Z5440,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2243,Z6466,Z2243,Z2243⟩,Z3339⟩,⟨⟨Z623,(R Z4892 u76 76),Z623,Z623⟩,⟨(R u84 Z1431 84),(R Z5572 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2507,(R Z7022 u104 104),Z2507,Z2507⟩,Z3569⟩,⟨⟨Z804,Z5030,Z804,Z804⟩,⟨(R Z1734 u38 38),Z5684,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2758,Z7314,Z2758,Z2758⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4484,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5345,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z5850,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),(R Z7690 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4803 u76 76) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),(R Z5471 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2260,(R Z6634 u104 104),Z2260,Z2260⟩,Z3415⟩,⟨⟨(R u46 Z661 46),Z4946,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u126 Z1546 126),(R Z5608 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,Z7078,Z2560,Z2560⟩,Z3614⟩,⟨⟨(R u65 Z854 65),Z5054,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5705,Z1788,Z1788⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7385 u111 111),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3860⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4603,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1128,(R Z5378 u106 106),Z1128,Z1128⟩,⟨(R u121 Z2121 121),Z6070,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3203 126),(R (R Z7751 u28 28) u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z483,(R Z4840 u76 76),Z483,Z483⟩,⟨Z1338,Z5500,Z1338,Z1338⟩,⟨Z2308,(R Z6896 u104 104),Z2308,Z2308⟩,Z3469⟩,⟨⟨Z705,(R Z4972 u93 93),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5632,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z7130 u28 28),Z2632,Z2632⟩,Z3661⟩,⟨⟨(R u84 Z904 84),Z5244,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1818,(R Z5771 u106 106),Z1818,Z1818⟩,⟨Z2864,Z7495,Z2864,Z2864⟩,(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R u68 Z1002 68) 84),Z5290,(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨Z1897,Z5802,Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z7587,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4724,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5409,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2217,(R Z6362 u28 28),Z2217,Z2217⟩,(R u126 Z3305 126)⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4876 u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1388,(R (R Z5548 u93 93) u106 106),Z1388,Z1388⟩,⟨Z2454,Z6971,Z2454,Z2454⟩,Z3527⟩,⟨⟨Z774,(R Z5013 u106 106),Z774,Z774⟩,⟨(R u65 Z1689 65),(R Z5670 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2680 52),(R Z7248 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4396 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,Z5322,Z1056,Z1056⟩,⟨(R (R u102 Z1975 102) u110 110),Z5830,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7643 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4780 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1221 84),Z5447,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2248,Z6502,Z2248,Z2248⟩,Z3375⟩,⟨⟨Z632,(R Z4899 u76 76),Z632,Z632⟩,⟨(R Z1443 u76 76),(R Z5579 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u57 Z2518 57),Z7041,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3575⟩,⟨⟨Z808,Z5036,Z808,Z808⟩,⟨(R Z1738 u38 38),Z5689,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2769 u125 125),Z7332,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z4508,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1107,(R Z5353 u106 106),Z1107,Z1107⟩,⟨(R Z2051 u38 38),Z5857,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u121 Z3058 121),Z7712,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4810 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5482,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2268,Z6884,Z2268,Z2268⟩,Z3425⟩,⟨⟨Z680,Z4950,Z680,Z680⟩,⟨Z1574,(R Z5612 u106 106),Z1574,Z1574⟩,⟨Z2596,Z7095,Z2596,Z2596⟩,Z3620⟩,⟨⟨Z873,Z5201,Z873,Z873⟩,⟨Z1793,(R Z5756 u106 106),Z1793,Z1793⟩,⟨(R Z2849 u63 63),Z7428,(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z3866⟩⟩,⟨⟨⟨(R u102 Z286 102),Z4624,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1137 7),Z5387,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z6122,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z7756 u28 28) u111 111),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4844 u76 76),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1358,(R (R Z5511 u93 93) u106 106),Z1358,Z1358⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6901,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3475⟩,⟨⟨(R u7 Z714 7),Z4983,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,Z5636,Z1638,Z1638⟩,⟨Z2658,Z7154,Z2658,Z2658⟩,Z3690⟩,⟨⟨Z915,Z5251,Z915,Z915⟩,⟨Z1823,(R Z5776 u106 106),Z1823,Z1823⟩,⟨(R u127 Z2869 127),Z7513,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4092,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u20 20),(R Z5268 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u52 Z1832 52),(R Z5783 u106 106),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2888,Z7546,Z2888,Z2888⟩⟩,⟨⟨(R u102 Z293 102),Z4644,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1146 7),Z5395,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z6146,Z2151,Z2151⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7776,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z503,(R (R Z4861 u76 76) u106 106),Z503,Z503⟩,⟨(R Z1365 u28 28),(R Z5524 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6918,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3500⟩,⟨⟨(R u7 Z723 7),Z4989,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,Z5645,Z1649,Z1649⟩,⟨(R Z2663 u116 116),Z7176,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4300,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 (R u68 Z1013 68) 84),Z5296,(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨(R u102 Z1903 102),Z5812,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2951 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4745 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R Z5419 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2236 u111 111),(R Z6410 u28 28),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3321⟩,⟨⟨Z559,(R Z4884 u76 76),Z559,Z559⟩,⟨Z1393,(R Z5563 u93 93),Z1393,Z1393⟩,⟨Z2472,(R Z6982 u28 28),Z2472,Z2472⟩,Z3547⟩,⟨⟨Z783,(R Z5018 u106 106),Z783,Z783⟩,⟨(R u65 Z1700 65),Z5676,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,(R Z7280 u111 111),Z2719,Z2719⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4416 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u93 93),(R Z5333 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1986 7),Z5840,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z7667,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4792 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1227 84),Z5452,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2253,(R (R Z6550 u28 28) u104 104),Z2253,Z2253⟩,Z3384⟩,⟨⟨(R Z651 u93 93),Z4931,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5590,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z7056,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3594⟩,⟨⟨(R u1 Z817 1),Z5042,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1751 102),Z5695,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7353 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4567 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,Z5358,Z1119,Z1119⟩,⟨(R Z2056 u38 38),Z5866,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z3118 u116 116),(R Z7735 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z453,(R (R Z4824 u76 76) u93 93),Z453,Z453⟩,⟨(R (R Z1312 u28 28) u58 58),Z5489,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2289 u106 106),Z6889,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3437⟩,⟨⟨Z692,Z4960,Z692,Z692⟩,⟨(R u127 Z1589 127),Z5618,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2611,(R Z7108 u28 28),Z2611,Z2611⟩,Z3641⟩,⟨⟨(R u84 Z891 84),Z5215,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1805,(R Z5763 u106 106),Z1805,Z1805⟩,⟨Z2854,(R Z7469 u104 104),Z2854,Z2854⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4108,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z952 84),(R Z5272 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u68 Z1853 68),Z5790,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2926 u116 116),Z7556,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4668,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z5400,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,Z6202,Z2194,Z2194⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7834 u104 104) u111 111),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z531,(R (R Z4865 u76 76) u106 106),Z531,Z531⟩,⟨Z1372,(R Z5529 u93 93),Z1372,Z1372⟩,⟨Z2402,Z6934,Z2402,Z2402⟩,Z3506⟩,⟨⟨(R u71 Z739 71),Z4995,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1655,(R Z5663 u106 106),Z1655,Z1655⟩,⟨(R u52 Z2668 52),Z7209,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3725⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4332 u106 106),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1032,Z5301,Z1032,Z1032⟩,⟨(R u102 Z1956 102),Z5819,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2956 121),Z7599,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4749 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1209 84),(R Z5433 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2240 u111 111),Z6446,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3328⟩,⟨⟨Z609,(R Z4889 u76 76),Z609,Z609⟩,⟨(R u84 Z1425 84),(R Z5568 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6995 u28 28),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3564⟩,⟨⟨Z798,Z5026,Z798,Z798⟩,⟨Z1706,Z5681,Z1706,Z1706⟩,⟨(R (R Z2743 u54 54) u61 61),Z7301,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4476 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5340,Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5845,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7675 u111 111),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4796 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5468 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2257,Z6602,Z2257,Z2257⟩,Z3390⟩,⟨⟨(R u46 Z656 46),(R Z4942 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1542 126),Z5594,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2550 121),Z7070,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3610⟩,⟨⟨(R u65 Z845 65),Z5049,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5700,Z1765,Z1765⟩,⟨(R u126 Z2813 126),Z7371,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4579 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R Z5375 u106 106),Z1125,Z1125⟩,⟨(R u57 Z2095 57),Z6054,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3123 u116 116),(R Z7748 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z460,(R Z4834 u76 76),Z460,Z460⟩,⟨Z1328,Z5494,Z1328,Z1328⟩,⟨(R (R Z2294 u76 76) u106 106),Z6893,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3446⟩,⟨⟨(R Z702 u110 110),(R Z4967 u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1606,Z5627,Z1606,Z1606⟩,⟨(R u52 Z2619 52),Z7119,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3647⟩,⟨⟨(R u84 Z901 84),Z5235,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1815 u67 67),(R Z5768 u106 106),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u127 Z2860 127),(R Z7479 u104 104),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4200 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z998 84),Z5283,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1893 u38 38),Z5796,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7577,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4703,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5405,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,Z6326,Z2210,Z2210⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4871 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1384,(R (R Z5545 u93 93) u106 106),Z1384,Z1384⟩,⟨(R Z2425 u63 63),Z6959,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3522⟩,⟨⟨(R Z754 u111 111),Z4999,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u1 Z1663 1),(R Z5667 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2674 52),Z7232,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4364,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,Z5315,Z1047,Z1047⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5825,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u121 Z2963 121),(R Z7633 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4774 u76 76) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1217,(R Z5444 u106 106),Z1217,Z1217⟩,⟨Z2244,Z6470,Z2244,Z2244⟩,Z3341⟩,⟨⟨Z625,(R Z4895 u76 76),Z625,Z625⟩,⟨Z1433,(R Z5574 u93 93),Z1433,Z1433⟩,⟨(R u57 Z2509 57),Z7026,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩,⟨⟨(R Z805 u76 76),Z5031,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1735 u38 38),Z5685,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2761,Z7320,Z2761,Z2761⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4485,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5347,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z5853,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7691 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4806 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5476,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2261,Z6638,Z2261,Z2261⟩,Z3420⟩,⟨⟨Z663,Z4947,Z663,Z663⟩,⟨(R Z1547 u93 93),(R Z5609 u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u52 Z2564 52),Z7083,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3615⟩,⟨⟨(R u65 Z856 65),(R Z5194 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,(R Z5753 u106 106),Z1790,Z1790⟩,⟨Z2825,Z7405,Z2825,Z2825⟩,Z3861⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4612,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1129,(R Z5379 u106 106),Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z6082 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3204 126),(R Z7753 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4841 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1339,Z5501,Z1339,Z1339⟩,⟨Z2310,Z6897,Z2310,Z2310⟩,Z3470⟩,⟨⟨(R u7 Z707 7),(R Z4976 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5633,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2651,(R Z7131 u28 28),Z2651,Z2651⟩,Z3663⟩,⟨⟨(R u84 Z905 84),(R Z5248 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1819,(R Z5772 u106 106),Z1819,Z1819⟩,⟨(R u127 Z2865 127),(R Z7502 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4256,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R u68 Z1004 68) 84),Z5292,(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R u102 Z1898 102),Z5804,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z2946 57),(R Z7588 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4739 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5410,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2223,Z6370,Z2223,Z2223⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z545 u67 67),(R Z4877 u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1389,(R (R Z5549 u93 93) u106 106),Z1389,Z1389⟩,⟨Z2459,(R Z6972 u28 28),Z2459,Z2459⟩,Z3530⟩,⟨⟨Z777,(R Z5014 u106 106),Z777,Z777⟩,⟨(R u65 Z1692 65),Z5672,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2683 52),(R Z7251 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4400 u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1070 u93 93),Z5323,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5833,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7646 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4781 u76 76),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1222,Z5448,Z1222,Z1222⟩,⟨Z2249,Z6518,Z2249,Z2249⟩,Z3376⟩,⟨⟨Z638,(R Z4901 u76 76),Z638,Z638⟩,⟨Z1461,(R Z5582 u93 93),Z1461,Z1461⟩,⟨(R u57 Z2524 57),Z7044,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3579⟩,⟨⟨(R Z809 u76 76),Z5037,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1739 102),Z5690,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2770 u125 125),(R Z7333 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3824⟩⟩,⟨⟨⟨Z194,(R Z4560 u106 106),Z194,Z194⟩,⟨Z1108,Z5354,Z1108,Z1108⟩,⟨(R Z2052 u38 38),Z5858,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z3059 121),(R Z7718 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,(R Z4811 u76 76),Z436,Z436⟩,⟨(R u121 Z1277 121),Z5483,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2273,Z6885,Z2273,Z2273⟩,Z3427⟩,⟨⟨Z681,Z4954,Z681,Z681⟩,⟨(R Z1578 u63 63),(R Z5613 u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2605,(R Z7097 u28 28),Z2605,Z2605⟩,Z3632⟩,⟨⟨Z882,Z5203,Z882,Z882⟩,⟨Z1794,(R Z5758 u106 106),Z1794,Z1794⟩,⟨(R Z2850 u63 63),Z7438,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4628,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1139 7),Z5390,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u106 106),Z6126,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3246 127),(R Z7758 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4846 u76 76),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1360,(R Z5514 u93 93),Z1360,Z1360⟩,⟨(R (R Z2346 u110 110) u125 125),Z6905,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3486⟩,⟨⟨(R u7 Z716 7),Z4984,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,Z5638,Z1640,Z1640⟩,⟨Z2659,(R Z7158 u104 104),Z2659,Z2659⟩,Z3691⟩,⟨⟨Z917,Z5252,Z917,Z917⟩,⟨(R u52 Z1824 52),(R Z5777 u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2874,Z7516,Z2874,Z2874⟩,Z4064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29006 ok29006)
