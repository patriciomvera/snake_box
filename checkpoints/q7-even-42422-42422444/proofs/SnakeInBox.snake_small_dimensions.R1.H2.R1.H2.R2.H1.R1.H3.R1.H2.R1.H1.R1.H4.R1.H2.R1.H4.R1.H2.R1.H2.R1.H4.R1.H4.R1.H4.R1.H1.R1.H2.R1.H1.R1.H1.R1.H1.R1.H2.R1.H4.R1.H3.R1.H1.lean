import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s27188 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 864790093561856052) (lf 155659) (lf 155659)) (node (lf 810742502202318980) (lf 7822257251347178405932) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 180325276237832) (lf 909811795379175450) (lf 180325276237832) (lf 180325276237832)) (lf 140203907735783)) (node (node (lf 112710479093893) (lf 112159514984524) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 8855355988668131672116) (lf 97318390292645) (lf 97318390292645)) (node (lf 7584096337) (lf 7231916385199915925512) (lf 7584096337) (lf 7584096337)) (lf 2089198)) (node (node (lf 99516339626117) (lf 8264961085922410414108) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 8855401025763917086774) (lf 12148170899) (lf 12148170899)) (node (lf 122059885199514) (lf 7305604288900155785236) (lf 122059885199514) (lf 122059885199514)) (lf 3457353)) (node (node (lf 4228112411) (lf 7527109343968265453608) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705583) (lf 1008911876358930496) (lf 69823216705583) (lf 69823216705583)) (node (lf 1603345245796859940) (lf 936836688792502304) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3187075))) (node (node (node (lf 1335435) (lf 1080962875944468532) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447494) (lf 8265060173910305767468) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388921925) (lf 630578718783406088) (lf 44535388921925) (lf 44535388921925)) (lf 202317723713584)) (node (node (lf 1695889) (lf 1080981567642140758) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 8486511179185817124916) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 5682263784414951669772) (lf 1745107) (lf 1745107)) (lf 3195163)) (node (node (lf 963857191810515078) (lf 8265006121918684200988) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1499191) (lf 7527136375461634375738) (lf 1499191) (lf 1499191)) (node (lf 12913153249393488019486) (lf 8191237155624174780436) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3473749)) (node (node (lf 53330676293661) (lf 7822338313941447966760) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581232) (lf 954875277900152908) (lf 1581232) (lf 1581232)) (node (lf 1071983720075411622) (lf 7231916401692590342182) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 756690508633669660))) (node (node (node (lf 13221798021) (lf 1035927976698888199) (lf 13221798021) (lf 13221798021)) (node (lf 11879653543) (lf 7822239241346715402292) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132676) (lf 6051207670890045292552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1007715)) (node (node (lf 5436088337) (lf 6641584557038233780252) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 7822257256844736544822) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295802005) (lf 6493929530858903093260) (lf 14295802005) (lf 14295802005)) (lf 3457325)) (node (node (lf 10671595675) (lf 6862963506918730334248) (lf 10671595675) (lf 10671595675)) (node (lf 450601) (lf 8265105217603160948794) (lf 450601) (lf 450601)) (node (lf 140202699579551) (lf 8191102048734865047574) (lf 140202699579551) (lf 140202699579551)) (lf 3375461)) (node (node (lf 1335331) (lf 1008898682219397160) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 1053958868151599188) (lf 15235375299) (lf 15235375299)) (node (lf 130307900137643) (lf 1071964470836232254) (lf 130307900137643) (lf 130307900137643)) (lf 810740300963545128))) (node (node (node (lf 92368641532038) (lf 918839886160166976) (lf 92368641532038) (lf 92368641532038)) (node (lf 6862972516324592599178) (lf 9371783757939645825076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 7674566185375712411656) (lf 7449862223) (lf 7449862223)) (lf 8523800631)) (node (node (lf 12013707411) (lf 6715425576528734748700) (lf 12013707411) (lf 12013707411)) (node (lf 106114751733905) (lf 7822338321638029361206) (lf 106114751733905) (lf 106114751733905)) (node (lf 118211661586583) (lf 7674566187574735667212) (lf 118211661586583) (lf 118211661586583)) (lf 3522875)) (node (node (lf 88521223397525) (lf 8486313014205142695976) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362575931) (lf 8486421113790339317824) (lf 4362575931) (lf 4362575931)) (node (lf 1013431976714698912) (lf 8191291199919214952470) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3539307)) (node (node (lf 29140078370853) (lf 810742497637990444) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 1053968763756265572) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 92368305684520)))) (node (node (node (node (lf 548899) (lf 963869285632622644) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 8633913990591875072044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 936836691678330912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203773485287)) (node (node (lf 7526974222789667537028) (lf 963886877818667092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 954862083760619572) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595533) (lf 8781442887394336833544) (lf 132505178595533) (lf 132505178595533)) (lf 3416479)) (node (node (lf 810733704834072708) (lf 9371765730346996776988) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824099) (lf 8855446061760190873654) (lf 12550824099) (lf 12550824099)) (node (lf 1810589) (lf 6493974571253223391252) (lf 1810589) (lf 1810589)) (lf 3244363)) (node (node (lf 6375858207) (lf 8633913988392851816488) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 9371954901322555981888) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 8781532972581023940640) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3416479))) (node (node (node (lf 1597603) (lf 864791193073483830) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 8486457131592242069548) (lf 2751782949) (lf 2751782949)) (node (lf 1495239061920104516) (lf 5534689829625983565832) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16175194289)) (node (node (lf 1302663) (lf 1035951066443415563) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 1035926877187637300) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 6272559594774731063308) (lf 14430134467) (lf 14430134467)) (lf 3522845)) (node (node (lf 188437) (lf 8855301932278463594524) (lf 188437) (lf 188437)) (node (lf 3691307031) (lf 864793389747929146) (lf 3691307031) (lf 3691307031)) (node (lf 15101321423) (lf 6051252714582900473878) (lf 15101321423) (lf 15101321423)) (lf 3408215)) (node (node (lf 123705863954589) (lf 8855355982071061905448) (lf 123705863954589) (lf 123705863954589)) (node (lf 1597507) (lf 963882477154910284) (lf 1597507) (lf 1597507)) (node (lf 1974441) (lf 7305793449980110340134) (lf 1974441) (lf 1974441)) (lf 819740903416971292))) (node (node (node (lf 581639) (lf 864793392096739386) (lf 581639) (lf 581639)) (node (lf 11342749833) (lf 8486322028001467220020) (lf 11342749833) (lf 11342749833)) (node (lf 8707854107422429315212) (lf 7231799291609604079624) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 811059)) (node (node (lf 11879456909) (lf 7822176177757792567324) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 8486340043499488362550) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 6051225687487578062860) (lf 52232641372183) (lf 52232641372183)) (lf 3244337)) (node (node (lf 12550660251) (lf 8264916056523206393896) (lf 12550660251) (lf 12550660251)) (node (lf 1405158271735988264) (lf 8486511182484352008250) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 193520556818512) (lf 792716001950433302) (lf 193520556818512) (lf 193520556818512)) (lf 3506533)) (node (node (lf 11208532131) (lf 9371954888128416448552) (lf 11208532131) (lf 11208532131)) (node (lf 6778626117) (lf 8855473099850629562452) (lf 6778626117) (lf 6778626117)) (node (lf 1071986469458690250) (lf 8781560015069509140550) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 819747500486737960))) (node (node (node (lf 221195) (lf 963875882433953856) (lf 221195) (lf 221195)) (node (lf 8633913991695749628042) (lf 8265006135112823734324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 6272631650169745866760) (lf 16040730831) (lf 16040730831)) (lf 1040507)) (node (node (lf 14161207443) (lf 7822230220953321111580) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320616) (lf 8486421108292781178934) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1843415) (lf 7674728317161321299980) (lf 1843415) (lf 1843415)) (lf 3350935)) (node (node (lf 121506572181645) (lf 6863008542915004121128) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575925) (lf 8265096213702441074752) (lf 4362575925) (lf 4362575925)) (node (lf 6778806339) (lf 720660606935629850) (lf 6778806339) (lf 6778806339)) (lf 3342703)) (node (node (lf 55528357404677) (lf 9371756731943835041836) (lf 55528357404677) (lf 55528357404677)) (node (lf 127008023044291) (lf 1144042956669141092) (lf 127008023044291) (lf 127008023044291)) (lf 69826572574823) (lf 1144006672784883719)))) (node (node (node (node (lf 1204357) (lf 98965375451188) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 7822284272944942678060) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980291) (lf 936856482887630916) (lf 13758980291) (lf 13758980291)) (lf 9372026984762366017742)) (node (node (lf 647185) (lf 1035944471588290644) (lf 647185) (lf 647185)) (node (lf 1062946280693907596) (lf 9371900851529957670964) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008921229322190992) (lf 1071931485487349768) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162383)) (node (node (lf 954862087519248516) (lf 8264979100320919928860) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074901) (lf 1080963973644058678) (lf 4094074901) (lf 4094074901)) (node (lf 14832804045) (lf 7674566191972782178324) (lf 14832804045) (lf 14832804045)) (lf 3391821)) (node (node (lf 10671579287) (lf 7822284270745919422504) (lf 10671579287) (lf 10671579287)) (node (lf 4362592289) (lf 1144019866924908608) (lf 4362592289) (lf 4362592289)) (node (lf 15504007335) (lf 7305676355290286866468) (lf 15504007335) (lf 15504007335)) (lf 3539325))) (node (node (node (lf 10000343173) (lf 954863185621057590) (lf 10000343173) (lf 10000343173)) (node (lf 3288670245) (lf 963864884968865836) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 6124985639985762959368) (lf 114912724082885) (lf 114912724082885)) (lf 132507057660081)) (node (node (lf 1695903) (lf 126450683117579) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 8634112153373526245428) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 7305577262904345001996) (lf 1744981) (lf 1744981)) (lf 3260711)) (node (node (lf 2214764553) (lf 8855392004271011168284) (lf 2214764553) (lf 2214764553)) (node (lf 12282380438) (lf 9371810782835944980538) (lf 12282380438) (lf 12282380438)) (node (lf 140202833862863) (lf 7305631311597431685142) (lf 140202833862863) (lf 140202833862863)) (lf 3277151)) (node (node (lf 123708011454621) (lf 8486457129393218813992) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277955) (lf 1144026463994675276) (lf 13356277955) (lf 13356277955)) (node (lf 13355992209000575549514) (lf 7305793455477668479024) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 954848891969896476))) (node (node (node (lf 1630343) (lf 1008908580172857402) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 7084387492795500675124) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 5903651732698609958920) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 14026940553) (lf 6641602571436743295004) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783085) (lf 7527136373262611120182) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248573974) (lf 7231817308207136849932) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3424565)) (node (node (lf 18143888236565) (lf 6715425583125804515368) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550665770) (lf 1144016568390025274) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556703776) (lf 909809593067487254) (lf 193520556703776) (lf 193520556703776)) (lf 3424615)) (node (node (lf 11476983971) (lf 9371981909726180720680) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 9372026969911710318676) (lf 117111747289283) (lf 117111747289283)) (lf 1071985919098699946) (lf 864783496760524840))) (node (node (node (lf 1269899) (lf 105562445217856) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 8855301945472603127860) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 7674584199774221926408) (lf 14966972615) (lf 14966972615)) (lf 1941725)) (node (node (lf 5704425491) (lf 8486313007608072929308) (lf 5704425491) (lf 5704425491)) (node (lf 8855301943827363070096) (lf 8265096208204882935862) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967087259) (lf 7231799298206673846292) (lf 14967087259) (lf 14967087259)) (lf 3547567)) (node (node (lf 990878240020267148) (lf 7896026211044618059816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 8855392024062220468288) (lf 4094074909) (lf 4094074909)) (node (lf 15504007331) (lf 6493992592248802672672) (lf 15504007331) (lf 15504007331)) (lf 3457393)) (node (node (lf 99517413531813) (lf 7896026213243641315372) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575865442438) (lf 666609718919331852) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 69826438324303) (lf 837764098019508268)))) (node (node (node (node (lf 1204359) (lf 1053941275965161479) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 8486367059599694495788) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772278987) (lf 6051162634893771505672) (lf 15772278987) (lf 15772278987)) (lf 9372026984762097385646)) (node (node (lf 1187979) (lf 1008923973335646294) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 8634040095779488186420) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 7674737322161552801800) (lf 1728595) (lf 1728595)) (lf 3293455)) (node (node (lf 84023517546408279781031942) (lf 9371783744745506291740) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148162724) (lf 9371981917422762115126) (lf 12148162724) (lf 12148162724)) (node (lf 69825498701911) (lf 7674638249566820237332) (lf 69825498701911) (lf 69825498701911)) (lf 3178833)) (node (node (lf 6509830175) (lf 8486367057400671240232) (lf 6509830175) (lf 6509830175)) (node (lf 35738221944865) (lf 8855491103254022799424) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143526599) (lf 1071946878650138660) (lf 131407143526599) (lf 131407143526599)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 1008906381149601846) (lf 11074117765) (lf 11074117765)) (node (lf 10920688686960707141640) (lf 1080958476085919788) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 130305886871693) (lf 7305577260705321746440) (lf 130305886871693) (lf 130305886871693)) (lf 958515)) (node (node (lf 5435957261) (lf 1080990361923141643) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 9371999930721760002100) (lf 1450033) (lf 1450033)) (node (lf 1531287650685190164) (lf 8781316788803793485836) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3162411)) (node (node (lf 1269787) (lf 1080949679992897564) (lf 1269787) (lf 1269787)) (node (lf 3691421737) (lf 954865382295502906) (lf 3691421737) (lf 3691421737)) (node (lf 14967038111) (lf 7674584207470803320854) (lf 14967038111) (lf 14967038111)) (lf 3440993)) (node (node (lf 1008911880453079196) (lf 8265105207707556298792) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13624729795) (lf 8634085149367948017748) (lf 13624729795) (lf 13624729795)) (node (lf 131407546245347) (lf 8781532981377116962864) (lf 131407546245347) (lf 131407546245347)) (lf 85771235917852))) (node (node (node (lf 756683911430455428) (lf 1035930178205564986) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267569981440010) (lf 837768493448773684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 6493974564656153624584) (lf 6375989323) (lf 6375989323)) (lf 958549)) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 1204243) (lf 1204243)) (node (lf 97318390276241) (lf 864791190724673590) (lf 97318390276241) (lf 97318390276241)) (node (lf 14967038103) (lf 6272613637970259607564) (lf 14967038103) (lf 14967038103)) (lf 3277113)) (node (node (lf 10477894764999764770828) (lf 7822230227550390878248) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12550815898) (lf 7822338327135587500096) (lf 12550815898) (lf 12550815898)) (node (lf 123710025113761) (lf 7453367393773962166294) (lf 123710025113761) (lf 123710025113761)) (lf 3391851)) (node (node (lf 15235113123) (lf 6862999537914772619308) (lf 15235113123) (lf 15235113123)) (node (lf 112163408068740) (lf 1144031961552814166) (lf 112163408068740) (lf 112163408068740)) (lf 16175177933) (lf 963862688562855976))) (node (node (node (lf 42334217805837) (lf 1080969472745799744) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 8265060178308352278580) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965263) (lf 7674593206973476683784) (lf 7583965263) (lf 7583965263)) (lf 14093884496544902529118)) (node (node (lf 46732801187861) (lf 6863008536317934354460) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 9371900852629469298742) (lf 3959873587) (lf 3959873587)) (node (lf 122060556353738) (lf 6125012668180596998164) (lf 122060556353738) (lf 122060556353738)) (lf 3293511)) (node (node (lf 2214846487) (lf 8633895973994342301736) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 8486466149786613104704) (lf 69823350956087) (lf 69823350956087)) (node (lf 55531981545509) (lf 7674638256163890004000) (lf 55531981545509) (lf 55531981545509)) (lf 3473779)) (node (node (lf 810742502202319010) (lf 8855256905078282829868) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5436399625) (lf 936830094608564244) (lf 5436399625) (lf 5436399625)) (lf 110621361574202983892762670) (lf 1035922479140667403))))) (node (node (node (node (node (lf 286731) (lf 954862086109429812) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 8264979109117012951084) (lf 1368103) (lf 1368103)) (node (lf 180325276221448) (lf 891800695001890848) (lf 180325276221448) (lf 180325276221448)) (lf 132507192058031)) (node (node (lf 112711552835717) (lf 1035940071326973963) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577771) (lf 9371864822732938641460) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223377) (lf 7305703361494888349704) (lf 6510223377) (lf 6510223377)) (lf 2089182)) (node (node (lf 117108525670533) (lf 819740900799725596) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550856883) (lf 9371909859828724056118) (lf 12550856883) (lf 12550856883)) (node (lf 1843421) (lf 7674539170375017906196) (lf 1843421) (lf 1843421)) (lf 3490121)) (node (node (lf 6375596059) (lf 7822257249148155150376) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 8486511185782886891584) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 1071944679626883104) (lf 1892455) (lf 1892455)) (lf 3219847))) (node (node (node (lf 1597579) (lf 1144013270459334708) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 7896161321232462676012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 7231754255613330292744) (lf 44535388921869) (lf 44535388921869)) (lf 202317723467824)) (node (node (lf 1302667) (lf 123154362826848) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 8634085131775761973300) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 5903624713299868942348) (lf 14295916739) (lf 14295916739)) (lf 3277083)) (node (node (lf 963870385950048390) (lf 864776897073512476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309043) (lf 7822284280641524072506) (lf 4228309043) (lf 4228309043)) (node (lf 12913288357932668928030) (lf 7674737328758622568468) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3490133)) (node (node (lf 6509830161) (lf 7896125290236420390952) (lf 6509830161) (lf 6509830161)) (node (lf 1581216) (lf 8486457149184428113996) (lf 1581216) (lf 1581216)) (node (lf 1974503) (lf 7674638259462424887334) (lf 1974503) (lf 1974503)) (lf 774704907143184412))) (node (node (node (lf 73735) (lf 1035927978913873974) (lf 73735) (lf 73735)) (node (lf 11342766217) (lf 7896026217641687826484) (lf 11342766217) (lf 11342766217)) (node (lf 8117504253868195217548) (lf 6124994647185017716744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1007699)) (node (node (lf 5436219409) (lf 6715371533333206204444) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446953) (lf 7896044233139708969014) (lf 62126769446953) (lf 62126769446953)) (node (lf 990909030104334484) (lf 7231799293808627335180) (lf 990909030104334484) (lf 990909030104334484)) (lf 3522861)) (node (node (lf 102814874558611) (lf 7084324435803647606824) (lf 102814874558611) (lf 102814874558611)) (node (lf 532533) (lf 963872581550260282) (lf 532533) (lf 532533)) (node (lf 9371954918370892693662) (lf 6494019608349008805910) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3391845)) (node (node (lf 2617548835) (lf 8486511172588747358248) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 1080980466318475348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411962059) (lf 936857579513495614) (lf 131407411962059) (lf 131407411962059)) (lf 810740295393411083))) (node (node (node (lf 92368641532036) (lf 954868679756480519) (lf 92368641532036) (lf 92368641532036)) (node (lf 8633859947400709554314) (lf 7527136372163099492404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 8191075019440519381000) (lf 14027448523) (lf 14027448523)) (lf 7986798679)) (node (node (lf 14161191059) (lf 6862999529118679597084) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607913) (lf 7896125297933001785398) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976533143) (lf 7231871351402665394188) (lf 122609976533143) (lf 122609976533143)) (lf 3244351)) (node (node (lf 86322065875085) (lf 8633886966795087544360) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124085) (lf 8855355995265201438784) (lf 4094124085) (lf 4094124085)) (node (lf 1859683) (lf 6051252716781923729434) (lf 1859683) (lf 1859683)) (lf 3260783)) (node (node (lf 55528357437477) (lf 8486313016404165951532) (lf 55528357437477) (lf 55528357437477)) (node (lf 6912925767) (lf 1080990361923141732) (lf 6912925767) (lf 6912925767)) (lf 62129856929895) (lf 1035920282332479528)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008905281637974068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 8855274919476792344620) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175328513094792527882) (lf 792723702625468452) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 131407411994831)) (node (node (lf 7527046280383705464964) (lf 1008922873824018516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 8486457135990288580660) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353741) (lf 882780298319216648) (lf 132506252353741) (lf 132506252353741)) (lf 3482023)) (node (node (lf 954848892909928580) (lf 7084387479601361141788) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824083) (lf 9371954895824997842998) (lf 12550824083) (lf 12550824083)) (node (lf 15101305045) (lf 720657308400746516) (lf 15101305045) (lf 15101305045)) (lf 3260747)) (node (node (lf 10805829787) (lf 8855274917277769089064) (lf 10805829787) (lf 10805829787)) (node (lf 4362592317) (lf 1035933474257403968) (lf 4362592317) (lf 4362592317)) (node (lf 13208400238163494748198) (lf 7674737335355692335136) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3441021))) (node (node (node (lf 7158066364012550996100) (lf 864791188308672523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 8634031084182186917932) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104460) (lf 5682263782215928414216) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 132507191877809)) (node (node (lf 1433735) (lf 1080987064931844192) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 1053941275965554740) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 6493920523659648335884) (lf 14430134419) (lf 14430134419)) (lf 3227941)) (node (node (lf 2214780937) (lf 9371810766343270563868) (lf 2214780937) (lf 2214780937)) (node (lf 34638307581975) (lf 8486367067296275890234) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114603743) (lf 6493974572352735019030) (lf 17114603743) (lf 17114603743)) (lf 3424599)) (node (node (lf 123708011454623) (lf 9371864816135868874792) (lf 123708011454623) (lf 123708011454623)) (node (lf 4765294659) (lf 1008918473428697164) (lf 4765294659) (lf 4765294659)) (node (lf 16108011688) (lf 7674728331454972461094) (lf 16108011688) (lf 16108011688)) (lf 837755301926486044))) (node (node (node (lf 1122439) (lf 918836587893719098) (lf 1122439) (lf 1122439)) (node (lf 11879653513) (lf 8633895980591412068404) (lf 11879653513) (lf 11879653513)) (node (lf 8707854109071898083468) (lf 7305586267904576503816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 679987)) (node (node (lf 14026940557) (lf 7895963154052764991516) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191824) (lf 8633913996089433210934) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104422856248672326) (lf 6125012663782550487052) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260721)) (node (node (lf 12550627475) (lf 8486276985408123666472) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 8855446063959214129210) (lf 1531963) (lf 1531963)) (node (lf 193520556818464) (lf 7231916392896497319958) (lf 193520556818464) (lf 193520556818464)) (lf 3539301)) (node (node (lf 11476967587) (lf 1053934678895788072) (lf 11476967587) (lf 11476967587)) (node (lf 6778691653) (lf 9371981933915436531796) (lf 6778691653) (lf 6778691653)) (lf 1071986469458690218) (lf 837761893560287243))) (node (node (node (lf 352267) (lf 1008911876090232839) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 864790091213045812) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 6493992579054663139336) (lf 13893198023) (lf 13893198023)) (lf 1007723)) (node (node (lf 12013756563) (lf 7896017197248293535772) (lf 12013756563) (lf 12013756563)) (node (lf 8855234388183685070992) (lf 8855355989767643299894) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1843413) (lf 5682272796012252938260) (lf 1843413) (lf 1843413)) (lf 3375425)) (node (node (lf 720662262378037388) (lf 7084369471799921393704) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362575917) (lf 954868680830386240) (lf 4362575917) (lf 4362575917)) (node (lf 7181492323) (lf 7231844337501482516506) (lf 7181492323) (lf 7181492323)) (lf 3375473)) (node (node (lf 88253503491431971867082756) (lf 6863008545114027376684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 963883583311200390) (lf 1144046255204073572) (lf 963883583311200390) (lf 963883583311200390)) (lf 62129856897071) (lf 1144006672784883723)))) (node (node (node (node (lf 1335429) (lf 1035926879402246196) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 7896071249239915102252) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206375243971) (lf 5460866824533992112136) (lf 129206375243971) (lf 129206375243971)) (lf 9372026984762366017710)) (node (node (lf 385035) (lf 1035944469373550603) (lf 385035) (lf 385035)) (node (lf 1062944631225090188) (lf 8265105214304626065460) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080978823360118928) (lf 7305793433487435923464) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3211535)) (node (node (lf 5838659603) (lf 837755299309240348) (lf 5838659603) (lf 5838659603)) (node (lf 3557072917) (lf 1144014369366769718) (lf 3557072917) (lf 3557072917)) (node (lf 14832803997) (lf 7231862348601457147924) (lf 14832803997) (lf 14832803997)) (lf 3457357)) (node (node (lf 14966579355) (lf 7896071247040891846696) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 8634112159970596012096) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911047) (lf 7231916400593078714404) (lf 16040911047) (lf 16040911047)) (lf 3359103))) (node (node (node (lf 11074084997) (lf 954863185889493046) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 8855401020266358947884) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301387) (lf 6493920521460625080328) (lf 121510062301387) (lf 121510062301387)) (lf 16174948529)) (node (node (lf 1695919) (lf 131950455947364) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 8855473082258443518004) (lf 11745452199) (lf 11745452199)) (node (lf 1531287650685304900) (lf 7453151215494289850380) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3309863)) (node (node (lf 270357) (lf 9371900838335818137628) (lf 270357) (lf 270357)) (node (lf 100617260679318) (lf 8265060181606887161914) (lf 100617260679318) (lf 100617260679318)) (node (lf 140202833862815) (lf 7674566193072293806102) (lf 140202833862815) (lf 140202833862815)) (lf 3318163)) (node (node (lf 123708011454609) (lf 8634031081983163662376) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 963886875201421396) (lf 13624713411) (lf 13624713411)) (node (lf 13355992209000575549482) (lf 7453367408067613327408) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 954848892238331932))) (node (node (node (lf 1122313) (lf 1008908580441292858) (lf 1122313) (lf 1122313)) (node (lf 58827831861283) (lf 7822257255745224917044) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 6051252706886319079432) (lf 6376005711) (lf 6376005711)) (lf 1728691)) (node (node (lf 11879587985) (lf 6715389547731715719196) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783081) (lf 7822284278442500816950) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134471) (lf 7305604284502109274124) (lf 14430134471) (lf 14430134471)) (lf 3473717)) (node (node (lf 18143888236557) (lf 6862999535715749363752) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665754) (lf 9371981919621785370682) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212065) (lf 936831191234363414) (lf 123710025212065) (lf 123710025212065)) (lf 3457383)) (node (node (lf 12013854883) (lf 8855491090059883266088) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1035945568885309526) (lf 117111747289221) (lf 117111747289221)) (lf 16175177963) (lf 954855489039663144))) (node (node (node (lf 1400971) (lf 1035933476472012864) (lf 1400971) (lf 1400971)) (node (lf 33538124898341) (lf 9371810779537410097204) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714439) (lf 6494001586253917896712) (lf 16040714439) (lf 16040714439)) (lf 1933532)) (node (node (lf 3557007381) (lf 8633886960198017777692) (lf 3557007381) (lf 3557007381)) (node (lf 1466419) (lf 954863183272247350) (lf 1466419) (lf 1466419)) (node (lf 14832722075) (lf 7305586274501646270484) (lf 14832722075) (lf 14832722075)) (lf 3211591)) (node (node (lf 990879889489035404) (lf 8264961092519480180776) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094009373) (lf 9371900858127027437632) (lf 4094009373) (lf 4094009373)) (node (lf 15772442819) (lf 7305649331493499338784) (lf 15772442819) (lf 15772442819)) (lf 3482023)) (node (node (lf 99517145063557) (lf 8264961094718503436332) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466157489704943750) (lf 720657312494387220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 110620845065368920025317422) (lf 864785695515344940)))) (node (node (node (node (lf 1335431) (lf 1053941277911760948) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 8633941012189639344172) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772246211) (lf 6124949611188743929864) (lf 15772246211) (lf 15772246211)) (lf 1974385)) (node (node (lf 1187975) (lf 1008923973604081750) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 8855401024664405458996) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 7674755336560062316552) (lf 5839167571) (lf 5839167571)) (lf 3326223)) (node (node (lf 118209782145171) (lf 7527136358968959959068) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148162708) (lf 8855491097756464660534) (lf 12148162708) (lf 12148162708)) (node (lf 53332690001951) (lf 7305793440084505690132) (lf 53332690001951) (lf 53332690001951)) (lf 3375445)) (node (node (lf 4362346525) (lf 8633941009990616088616) (lf 4362346525) (lf 4362346525)) (node (lf 4362477601) (lf 9371999937318829768768) (lf 4362477601) (lf 4362477601)) (node (lf 131407143526567) (lf 7305793448880598712356) (lf 131407143526567) (lf 131407143526567)) (lf 3473791))) (node (node (node (lf 13221601413) (lf 1008906381418037302) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824421) (lf 6863008549512073887796) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323589) (lf 7674512142180183867400) (lf 130306155323589) (lf 130306155323589)) (lf 974947)) (node (node (lf 3288473609) (lf 1080990363735162982) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 9372026952319524274228) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916693) (lf 5682272791614206427148) (lf 14295916693) (lf 14295916693)) (lf 3195179)) (node (node (lf 10404098780955983101962) (lf 1144000075715608604) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 450613) (lf 8486457139288823463994) (lf 450613) (lf 450613)) (node (lf 17114587343) (lf 6494001593950499291158) (lf 17114587343) (lf 17114587343)) (lf 3473761)) (node (node (lf 8265006124671624773776) (lf 963862685945610280) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161600707) (lf 8855446078252865290324) (lf 14161600707) (lf 14161600707)) (node (lf 131407546245323) (lf 7674737344151785357360) (lf 131407546245323) (lf 131407546245323)) (lf 1035913683047514123))) (node (node (node (lf 79174032212100) (lf 1053944576715079738) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082665643) (lf 8486340042399976734772) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 720650711330979848) (lf 7449731147) (lf 7449731147)) (lf 958517)) (node (node (lf 1812127763) (lf 774704904525938716) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833321) (lf 8486367065097252634678) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430036119) (lf 720652910354235404) (lf 14430036119) (lf 14430036119)) (lf 3359035)) (node (node (lf 10478020867438799962124) (lf 7896017203845363302440) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12550750362) (lf 7896125303430559924288) (lf 12550750362) (lf 12550750362)) (node (lf 15101305041) (lf 7674728322658879438870) (lf 15101305041) (lf 15101305041)) (lf 3441003)) (node (node (lf 8338730055520019054755) (lf 7084360466799689891884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561454579844) (lf 1053965465221365856) (lf 116561454579844) (lf 116561454579844)) (lf 16175177901) (lf 1008898684568207400))) (node (node (node (lf 81000833945388945089052676) (lf 1144019867529101376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068316686594672508964) (lf 918833286741590068) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6510223437) (lf 8191102041038283653128) (lf 6510223437) (lf 6510223437)) (lf 14093884496544902529086)) (node (node (lf 99516339626131) (lf 7084369465202851627036) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 8265105215404137693238) (lf 12282405043) (lf 12282405043)) (node (lf 122060556353690) (lf 6272586620770541846548) (lf 122060556353690) (lf 122060556353690)) (lf 3342663)) (node (node (lf 4228128799) (lf 8855256902879259574312) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956063) (lf 8634040102376557953088) (lf 69823350956063) (lf 69823350956063)) (node (lf 1603345245797105732) (lf 882793492458749984) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3506547)) (node (node (lf 774711505958748292) (lf 9371765739143089799212) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436383241) (lf 891795197443751958) (lf 5436383241) (lf 5436383241)) (lf 132507192090855) (lf 819754097288069172))))) (node (node (node (node (node (lf 548875) (lf 954862086377865268) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 837764095402262572) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 891800695404544032) (lf 1663051) (lf 1663051)) (lf 140203907735759)) (node (node (lf 112711552966797) (lf 1053954472319729740) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 7896161325630509187124) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965201) (lf 7674638242969750470664) (lf 7583965201) (lf 7583965201)) (lf 3195139)) (node (node (lf 117110136348821) (lf 8486322014807327686684) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 1008906378800791606) (lf 12282388643) (lf 12282388643)) (node (lf 1810645) (lf 6051252713483388846100) (lf 1810645) (lf 1810645)) (lf 3162443)) (node (node (lf 4228112407) (lf 8264979106917989695528) (lf 4228112407) (lf 4228112407)) (node (lf 96114251527134608588390430) (lf 8634085138372831739968) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808136231) (lf 7305793446681575456800) (lf 61029808136231) (lf 61029808136231)) (lf 3375485))) (node (node (node (lf 1335443) (lf 837769595577647158) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 8265096202707324796972) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 7453115184498247565320) (lf 42336231399437) (lf 42336231399437)) (lf 16175194349)) (node (node (lf 1433739) (lf 123154631262304) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 8855446060660679245876) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 6051198665889813790732) (lf 14295916691) (lf 14295916691)) (lf 3440925)) (node (node (lf 963870386419851398) (lf 8486367050803601473564) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309031) (lf 7896071256936496496698) (lf 4228309031) (lf 4228309031)) (node (lf 105785658228184424395685918) (lf 7674755343157132083220) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3539285)) (node (node (lf 6510092321) (lf 8265060171711282511912) (lf 6510092321) (lf 6510092321)) (node (lf 12953452704) (lf 8634031101774372962380) (lf 12953452704) (lf 12953452704)) (node (lf 16175128745) (lf 882796790993633318) (lf 16175128745) (lf 16175128745)) (lf 810733703893778460))) (node (node (node (lf 188423) (lf 1080963975187660854) (lf 188423) (lf 188423)) (node (lf 97318121808009) (lf 8264961099116549947444) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707800064226900869260) (lf 6493929528659879837704) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1007667)) (node (node (lf 9731940489) (lf 6862945485923151052828) (lf 9731940489) (lf 9731940489)) (node (lf 91880723694654925561987088) (lf 8264979114614571089974) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761367) (lf 7453160222693544607756) (lf 1761367) (lf 1761367)) (lf 3178801)) (node (node (lf 10537361555) (lf 7527046293573482151976) (lf 10537361555) (lf 10537361555)) (node (lf 434217) (lf 9371909862027747311674) (lf 434217) (lf 434217)) (node (lf 1843297) (lf 765694404186161174) (lf 1843297) (lf 1843297)) (lf 3424613)) (node (node (lf 2885984291) (lf 8634085125178692206632) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 1144030862041186388) (lf 1613893) (lf 1613893)) (node (lf 131407411962027) (lf 1071965570347876414) (lf 131407411962027) (lf 131407411962027)) (lf 810740301231980584))) (node (node (node (lf 1138699) (lf 954868683179196480) (lf 1138699) (lf 1138699)) (node (lf 8633913991695816810634) (lf 7822284277342989189172) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 8781370829800298774536) (lf 14027448519) (lf 14027448519)) (lf 7986798647)) (node (node (lf 10403111059) (lf 7084360458003596869660) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607889) (lf 8265060179407863906358) (lf 132504104607889) (lf 132504104607889)) (node (lf 999917328870719638) (lf 7674593209172499939340) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277119)) (node (node (lf 88521223348365) (lf 8855247895680004816936) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124077) (lf 9371864829330008408128) (lf 4094124077) (lf 4094124077)) (node (lf 6913040483) (lf 6125039693076896153626) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 55528894308389) (lf 8633886968994110799916) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 1144040757645852772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826572574827) (lf 1053934681110429736)))) (node (node (node (node (lf 1106053) (lf 1008905279020367883) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 9371783753541599313964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 93466340605994) (lf 113813212455107) (lf 113813212455107)) (lf 131407411994799)) (node (node (lf 7527046286980976582794) (lf 1008922874092453972) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 8634031088580233429044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178579089) (lf 891787497708175368) (lf 132505178579089) (lf 132505178579089)) (lf 3383707)) (node (node (lf 954862087519248530) (lf 7527109337371195686940) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482805) (lf 1035927976699265078) (lf 1482805) (lf 1482805)) (node (lf 15101305037) (lf 7231844334202947633172) (lf 15101305037) (lf 15101305037)) (lf 3342667)) (node (node (lf 10805829783) (lf 9371783751342576058408) (lf 10805829783) (lf 10805829783)) (node (lf 35738356260913) (lf 1053947873035321408) (lf 35738356260913) (lf 35738356260913)) (node (lf 16040911075) (lf 6494001601647080685604) (lf 16040911075) (lf 16040911075)) (lf 3473789))) (node (node (node (lf 2483134469) (lf 918834388602028086) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 8855392013067104190508) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495237412451287052) (lf 5903624711100845686792) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16175177937)) (node (node (lf 1695879) (lf 1144037459715145824) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 1080962874132430900) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 666609714825691148) (lf 1728707) (lf 1728707)) (lf 3211559)) (node (node (lf 270359) (lf 954848889621086236) (lf 270359) (lf 270359)) (node (lf 100617327796375) (lf 8633941019886220738618) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321375) (lf 720658407912374294) (lf 15101321375) (lf 15101321375)) (lf 3473751)) (node (node (lf 106113677893777) (lf 8265096200508301541416) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033730115) (lf 1035940071327170636) (lf 5033730115) (lf 5033730115)) (node (lf 1925227) (lf 7674737338654227218470) (lf 1925227) (lf 1925227)) (lf 864776899422322716))) (node (node (node (lf 1237127) (lf 954865384912748602) (lf 1237127) (lf 1237127)) (node (lf 792726454291169416) (lf 8855256909476329340980) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695823) (lf 7674521149379438624776) (lf 1695823) (lf 1695823)) (lf 111830139851395718072385586)) (node (node (lf 10805715081) (lf 8264898035527627112476) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491159056) (lf 8855274924974350483510) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12618104422856248672278) (lf 6272586616372495335436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309873)) (node (node (lf 6862900449933387776138) (lf 8633850937998068514856) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638710399019) (lf 1053944574500438074) (lf 34638710399019) (lf 34638710399019)) (node (lf 1585320401457250336) (lf 7674638250666331865110) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359079)) (node (node (lf 12013838499) (lf 1080956277062664232) (lf 12013838499) (lf 12013838499)) (node (lf 6778560517) (lf 8855491114249139077204) (lf 6778560517) (lf 6778560517)) (lf 1071986469458493610) (lf 837761898996252712))) (node (node (node (lf 614411) (lf 1008911876090232843) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 8486367063997741006900) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7231862342004387381256) (lf 14966972619) (lf 14966972619)) (lf 1007675)) (node (node (lf 7748434236364146507923) (lf 8264952078723155656732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 9371864823832450269238) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15034138836) (lf 5903633724897170210836) (lf 15034138836) (lf 15034138836)) (lf 3408193)) (node (node (lf 990879889489084564) (lf 7527091329569755938856) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362575901) (lf 8486457142587358347328) (lf 4362575901) (lf 4362575901)) (node (lf 15772475619) (lf 7305631313796454940698) (lf 15772475619) (lf 15772475619)) (lf 3408241)) (node (node (lf 99517145063587) (lf 7084369473998944649260) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035941177349128326) (lf 9372026982006338224234) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826572574767) (lf 810742500255236140)))) (node (node (node (node (lf 1597573) (lf 1035926877187244043) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 8265006130714777223212) (lf 127005338427555) (lf 127005338427555)) (node (lf 15772262603) (lf 5682227753418909384712) (lf 15772262603) (lf 15772262603)) (lf 8855513644349823500462)) (node (node (lf 647199) (lf 1080980467862077524) (lf 647199) (lf 647199)) (node (lf 1062946280693858444) (lf 963869283015376948) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898670224) (lf 7453367386077380771848) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3244303)) (node (node (lf 5838725143) (lf 8633913981795782049820) (lf 5838725143) (lf 5838725143)) (node (lf 93091568025196665124454420) (lf 8634112154473037873206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832738461) (lf 7231889370199221420052) (lf 14832738461) (lf 14832738461)) (lf 3490125)) (node (node (lf 14966579351) (lf 8265006128515753967656) (lf 14966579351) (lf 14966579351)) (node (lf 4362575921) (lf 8855473088855513284672) (lf 4362575921) (lf 4362575921)) (node (lf 16040911015) (lf 7305703376888051138596) (lf 16040911015) (lf 16040911015)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 963870384875814966) (lf 13221568645) (lf 13221568645)) (node (lf 2751766537) (lf 1008900881242652716) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323595) (lf 666607515802435592) (lf 130306155323595) (lf 130306155323595)) (lf 1085498367919390896)) (node (node (lf 7600842271574581133446) (lf 131950724382820) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 9371981916323250487348) (lf 16040452267) (lf 16040452267)) (node (lf 1531287650685304852) (lf 7674512144379207122956) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3326247)) (node (node (lf 172041) (lf 1008892085149630492) (lf 172041) (lf 172041)) (node (lf 12282282134) (lf 9371864826031473524794) (lf 12282282134) (lf 12282282134)) (node (lf 14967038159) (lf 6272631657866327261206) (lf 14967038159) (lf 14967038159)) (lf 3375457)) (node (node (lf 864779649745649808) (lf 8855392010868080934952) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161584323) (lf 1008922871475208276) (lf 14161584323) (lf 14161584323)) (node (lf 13355992209000575352874) (lf 7674728336952530599984) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 963856091493089308))) (node (node (node (lf 335881) (lf 102263910334522) (lf 335881) (lf 335881)) (node (lf 90067113590792198824411146) (lf 7896044232040197341236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 6125039683181291503624) (lf 7449747535) (lf 7449747535)) (lf 15168323762)) (node (node (lf 14027071633) (lf 6862963500321660567580) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607919) (lf 7896071254737473241142) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134423) (lf 7674539165976971395084) (lf 14430134423) (lf 14430134423)) (lf 3522869)) (node (node (lf 15944730714125) (lf 7084360464600666636328) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178115550791936065562) (lf 8855491099955487916090) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321425) (lf 1071939182068744214) (lf 15101321425) (lf 15101321425)) (lf 3506535)) (node (node (lf 15235080355) (lf 9372026945722454507560) (lf 15235080355) (lf 15235080355)) (node (lf 116561924366530) (lf 1053959967663226966) (lf 116561924366530) (lf 116561924366530)) (lf 15906726093) (lf 954855489308098600))) (node (node (node (lf 1663115) (lf 1035933474257109003) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 7822338320538517733428) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 7231871349203642138632) (lf 16040845519) (lf 16040845519)) (lf 2089087)) (node (node (lf 5704491029) (lf 8855247889082935050268) (lf 5704491029) (lf 5704491029)) (node (lf 3691421747) (lf 8486457137089800208438) (lf 3691421747) (lf 3691421747)) (node (lf 14967005387) (lf 7674521155976508391444) (lf 14967005387) (lf 14967005387)) (lf 3227975)) (node (node (lf 1302559) (lf 819747497869492264) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 8265105220901695832128) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442787) (lf 7231871362397781671968) (lf 15772442787) (lf 15772442787)) (lf 3506545)) (node (node (lf 99517413499013) (lf 819749696892747820) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436399685) (lf 738671711003901972) (lf 5436399685) (lf 5436399685)) (lf 110621361578709332567638062) (lf 963864887586111532)))) (node (node (node (node (lf 1597575) (lf 1053941275965161483) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 8855301941074556616748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634004080183119200394) (lf 6272523563778688778248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856716849)) (node (node (lf 1302673) (lf 1035945571099918422) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 9371909858729212428340) (lf 4228259887) (lf 4228259887)) (node (lf 5839151171) (lf 8191291192222633558024) (lf 5839151171) (lf 5839151171)) (lf 3227927)) (node (node (lf 118209782210711) (lf 7822284264148849655836) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517749035156) (lf 9371999931821271629878) (lf 99517749035156) (lf 99517749035156)) (node (lf 69825498701903) (lf 7453367392674450538516) (lf 69825498701903) (lf 69825498701903)) (lf 3391829)) (node (node (lf 6509830173) (lf 8855301938875533361192) (lf 6509830173) (lf 6509830173)) (node (lf 11806208975238779502624) (lf 9372026958916594040896) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 127008828350631) (lf 7674728330355460833316) (lf 127008828350631) (lf 127008828350631)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 100064618643510) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 7084369478396991160372) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793800333) (lf 8191020976244990836744) (lf 121509793800333) (lf 121509793800333)) (lf 974931)) (node (node (lf 5435957257) (lf 1144040757645852683) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605737) (lf 7084387493895012302902) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804037) (lf 6051207673089068548108) (lf 14832804037) (lf 14832804037)) (lf 3309867)) (node (node (lf 10404224882845061103626) (lf 6641602578033813061672) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4362526761) (lf 8855392020763685584954) (lf 4362526761) (lf 4362526761)) (node (lf 17114587295) (lf 7231871356900223533078) (lf 17114587295) (lf 17114587295)) (lf 3490145)) (node (node (lf 1008911880453079184) (lf 8855401018067335692328) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235342531) (lf 9371954912317672259668) (lf 15235342531) (lf 15235342531)) (node (lf 131407546245291) (lf 891820483057057854) (lf 131407546245291) (lf 131407546245291)) (lf 1080949681804935196))) (node (node (node (lf 756683911430455428) (lf 1080966174479351866) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167038635) (lf 8633913994989921583156) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 7231844327605877866504) (lf 6375989319) (lf 6375989319)) (lf 8523800679)) (node (node (lf 10134659219) (lf 8486276978811053899804) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 8855301946572114755638) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 7231844329804901122060) (lf 122609976631495) (lf 122609976631495)) (lf 3391803)) (node (node (lf 10478020865789331144716) (lf 8264952085320225423400) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 102816283967642) (lf 8265060184905422045248) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101304993) (lf 7674737329858134196246) (lf 15101304993) (lf 15101304993)) (lf 3457387)) (node (node (lf 1351717) (lf 7822230229749414133804) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 1080987063388242016) (lf 954875284410613892) (lf 954875284410613892)) (lf 15906480301) (lf 1008898684836642856))) (node (node (node (lf 112710479126669) (lf 954875280517398604) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068316686594672508940) (lf 8486421107193269551156) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7583965261) (lf 6494019600652427411464) (lf 7583965261) (lf 7583965261)) (lf 14093884496544902398014)) (node (node (lf 117108525670547) (lf 7822239228152575868956) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 963870382527004726) (lf 12550840499) (lf 12550840499)) (node (lf 122060556288154) (lf 693635710636474388) (lf 122060556288154) (lf 122060556288154)) (lf 3408201)) (node (node (lf 6375612447) (lf 9371765736944066543656) (lf 6375612447) (lf 6375612447)) (node (lf 34638576148511) (lf 8855401031261475225664) (lf 34638576148511) (lf 34638576148511)) (node (lf 1603345245797105700) (lf 891800691847708704) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3252619)) (node (node (lf 810740302977712260) (lf 7084387488397454164012) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 180325276237892) (lf 936831194120192022) (lf 180325276237892) (lf 180325276237892)) (lf 140203907735787) (lf 819754097556504628))))) (node (node (node (node (node (lf 286739) (lf 963869285364187188) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 8486340038001930223660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175202411205714526218) (lf 936836691275677728) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 140203907735727)) (node (node (lf 6346382602072256233604) (lf 1080976070084001868) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 8265096207105371308084) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461298487312) (lf 8191147077034557440008) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3318163)) (node (node (lf 117110136283269) (lf 8855256896282189807644) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 8486511180285328752694) (lf 12282388627) (lf 12282388627)) (node (lf 1810637) (lf 6272613642368306118676) (lf 1810637) (lf 1810637)) (lf 3195211)) (node (node (lf 6375596055) (lf 837761896379007016) (lf 6375596055) (lf 6375596055)) (node (lf 96114251522628260181950494) (lf 8855446067257749012544) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13208400242012121219142) (lf 7674728328156437577760) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391869))) (node (node (node (lf 1597587) (lf 864791188308672519) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 954857685714108460) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 7674476113383164837896) (lf 44535388872717) (lf 44535388872717)) (lf 16175194321)) (node (node (lf 1695883) (lf 1035951068658057312) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 9371954894725486215220) (lf 4228243495) (lf 4228243495)) (node (lf 1761491) (lf 6124985642184786214924) (lf 1761491) (lf 1761491)) (lf 3490077)) (node (node (lf 7896026205551422750854) (lf 8633941003393546321948) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309015) (lf 8265006138411358617658) (lf 4228309015) (lf 4228309015)) (node (lf 15101321431) (lf 5903651740395191353366) (lf 15101321431) (lf 15101321431)) (lf 3359063)) (node (node (lf 106113677910173) (lf 918826689671823400) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953452704) (lf 8855392030659290234956) (lf 12953452704) (lf 12953452704)) (node (lf 1892521) (lf 936839987327385638) (lf 1892521) (lf 1892521)) (lf 810733704162213916))) (node (node (node (lf 319495) (lf 1144014369970962486) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 819754094939258932) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132620) (lf 675614715057192968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811091)) (node (node (lf 10805715085) (lf 7084306414808068325404) (lf 10805715085) (lf 10805715085)) (node (lf 91882494649641645491191848) (lf 837769592960401462) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 52232641470487) (lf 7674521151578461880332) (lf 52232641470487) (lf 52232641470487)) (lf 3211569)) (node (node (lf 12550643867) (lf 7822194198753371848744) (lf 12550643867) (lf 12550643867)) (node (lf 532521) (lf 1008908577824047162) (lf 532521) (lf 532521)) (node (lf 53332689952801) (lf 7305676347593705472022) (lf 53332689952801) (lf 53332689952801)) (lf 3457381)) (node (node (lf 2886000675) (lf 8855446054063609479208) (lf 2886000675) (lf 2886000675)) (node (lf 5704884293) (lf 8634112170965712289876) (lf 5704884293) (lf 5704884293)) (node (lf 131407411765419) (lf 1071971067906097214) (lf 131407411765419) (lf 131407411765419)) (lf 819747500218302504))) (node (node (node (lf 106507) (lf 954868679756480523) (lf 106507) (lf 106507)) (node (lf 8633913990596238000266) (lf 7896071253637961613364) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 6125057697579801018376) (lf 14966989007) (lf 14966989007)) (lf 7986667575)) (node (node (lf 12013723795) (lf 7527082315773431414812) (lf 12013723795) (lf 12013723795)) (node (lf 7084346957107568115856) (lf 918834386253217846) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1761493) (lf 1071933684510605324) (lf 1761493) (lf 1761493)) (lf 3309887)) (node (node (lf 121506840682645) (lf 9371756729744811786280) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094124061) (lf 7896161332227578953792) (lf 4094124061) (lf 4094124061)) (node (lf 7181475939) (lf 6272613645666841002010) (lf 7181475939) (lf 7181475939)) (lf 3309935)) (node (node (lf 55528894341157) (lf 8855247897879028072492) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 1080992560946430052) (lf 118211393151171) (lf 118211393151171)) (lf 62129856929871) (lf 1080956278874701864)))) (node (node (node (node (lf 1138821) (lf 1008905281906409524) (lf 1138821) (lf 1138821)) (node (lf 100616656707747) (lf 7527136367765052981292) (lf 100616656707747) (lf 100616656707747)) (node (lf 13893214411) (lf 891820486613844036) (lf 13893214411) (lf 13893214411)) (lf 140203773452495)) (node (node (lf 7527046286980775231620) (lf 116557561495636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907620) (lf 8855392017465150701620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898670284) (lf 936823494652968968) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3244301)) (node (node (lf 954862087049461892) (lf 7822257242551085383708) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074917) (lf 1053942375477182518) (lf 4094074917) (lf 4094074917)) (node (lf 15101304989) (lf 7305631310497920057364) (lf 15101304989) (lf 15101304989)) (lf 3375437)) (node (node (lf 14966595743) (lf 7527136365566029725736) (lf 14966595743) (lf 14966595743)) (node (lf 4362592305) (lf 1080969471202197568) (lf 4362592305) (lf 4362592305)) (node (lf 15504007367) (lf 7674593222366639472676) (lf 15504007367) (lf 15504007367)) (lf 3506557))) (node (node (node (lf 9463472261) (lf 918834388870463542) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 9371900847131911159852) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920055308) (lf 6051198663690790535176) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16175177905)) (node (node (lf 1433759) (lf 126452897726564) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1144013269855141940) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 7231790286609372577804) (lf 1728659) (lf 1728659)) (lf 3227943)) (node (node (lf 188425) (lf 8486457122796149047324) (lf 188425) (lf 188425)) (node (lf 12282380454) (lf 8855301948771138011194) (lf 12282380454) (lf 12282380454)) (node (lf 140202833862871) (lf 7231844335302459260950) (lf 140202833862871) (lf 140202833862871)) (lf 3490135)) (node (node (lf 123705863938193) (lf 954855486690852904) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 1080976068271964236) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 1071950177185021994) (lf 61030076604459) (lf 61030076604459)) (lf 918820095219302428))) (node (node (node (lf 1368199) (lf 963872584167505978) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 9371765743541136310324) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 8191029983444245594120) (lf 5436465227) (lf 5436465227)) (lf 1859795)) (node (node (lf 11879456905) (lf 756690506016423964) (lf 11879456905) (lf 11879456905)) (node (lf 97318524526761) (lf 9371783759039157452854) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104419007622332438) (lf 693631312589963276) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3391797)) (node (node (lf 1286173) (lf 9371720700947792756776) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 1080966172667314234) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 882787994900611094) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408231)) (node (node (lf 15235063971) (lf 1144006672785375272) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 9371999948313946046548) (lf 55531042086981) (lf 55531042086981)) (lf 1062978719843958954) (lf 864783496492089384))) (node (node (node (lf 1155211) (lf 105562176782400) (lf 1155211) (lf 1155211)) (node (lf 33538393350187) (lf 8633941016587685855284) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040714443) (lf 7305649318299359805448) (lf 16040714443) (lf 16040714443)) (lf 208915397509180)) (node (node (lf 1220629) (lf 810733701544968220) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497287824) (lf 7896161326730020814902) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14967087307) (lf 675621312126959636) (lf 14967087307) (lf 14967087307)) (lf 3473729)) (node (node (lf 990879889489084556) (lf 7822239234749645635624) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094074925) (lf 8634031095177303195712) (lf 4094074925) (lf 4094074925)) (node (lf 15504007363) (lf 7674566195271317061658) (lf 15504007363) (lf 15504007363)) (lf 3441009)) (node (node (lf 99517413499043) (lf 7822239236948668891180) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575395639430) (lf 666609718516678668) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 69826438324327) (lf 819749699509993516)))) (node (node (node (node (lf 1138823) (lf 1035926879670681652) (lf 1138823) (lf 1138823)) (node (lf 127005875298467) (lf 864785693166534700) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198019) (lf 5903588682303826657288) (lf 13893198019) (lf 13893198019)) (lf 9372026984762365821102)) (node (node (lf 81605370723245044590002182) (lf 1080980468130512980) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8486466143189543338036) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653840) (lf 7674728314962298044424) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3260687)) (node (node (lf 5838921751) (lf 8855274910680699322396) (lf 5838921751) (lf 5838921751)) (node (lf 99517816152213) (lf 8855473083357955145782) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 7231916391796985692180) (lf 1826911) (lf 1826911)) (lf 3539277)) (node (node (lf 1318945) (lf 864783494143279144) (lf 1318945) (lf 1318945)) (node (lf 4362575905) (lf 9371981922920320254016) (lf 4362575905) (lf 4362575905)) (node (lf 15503777959) (lf 7674638258362913259556) (lf 15503777959) (lf 15503777959)) (lf 3408255))) (node (node (node (lf 10000375941) (lf 963870385144250422) (lf 10000375941) (lf 10000375941)) (node (lf 3288670217) (lf 9371954890327439704108) (lf 3288670217) (lf 3288670217)) (node (lf 130305886871749) (lf 7231790284410349322248) (lf 130305886871749) (lf 130305886871749)) (lf 958547)) (node (node (lf 1187857) (lf 1053968763756265483) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 8855491096656953032756) (lf 16040452263) (lf 16040452263)) (node (lf 12544308434414017740820) (lf 8191020978444014092300) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3424553)) (node (node (lf 270345) (lf 9371954881531346681884) (lf 270345) (lf 270345)) (node (lf 100617260679318) (lf 8265096210403906191418) (lf 100617260679318) (lf 100617260679318)) (node (lf 17114587351) (lf 6493992586751244533782) (lf 17114587351) (lf 17114587351)) (lf 3408225)) (node (node (lf 1008894837821505680) (lf 9371900844932887904296) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 8486511196778003169364) (lf 15235326147) (lf 15235326147)) (node (lf 13355992207350703931434) (lf 8191237171017337569328) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 1008892087766876188))) (node (node (node (lf 92918464454789) (lf 1035930175722176523) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884478223274941366282) (lf 8264979113515059462196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 6272613635771236352008) (lf 5302214727) (lf 5302214727)) (lf 958565)) (node (node (lf 14027202705) (lf 7084324429206577840156) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766697) (lf 8265006136212335362102) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967038151) (lf 6051252709085342334988) (lf 14967038151) (lf 14967038151)) (lf 3227961)) (node (node (lf 18143888187405) (lf 7527082322370501181480) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550815914) (lf 9371999934020294885434) (lf 12550815914) (lf 12550815914)) (node (lf 15101321377) (lf 7305793441184017317910) (lf 15101321377) (lf 15101321377)) (lf 3359083)) (node (node (lf 12013887651) (lf 6715425585324827770924) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 1080981565830103126) (lf 954875284410613892) (lf 954875284410613892)) (lf 15906726061) (lf 963862688294420520))) (node (node (node (lf 1155085) (lf 1053947874981527616) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 7896125296833490157620) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 7305658325498614562824) (lf 1712209) (lf 1712209)) (lf 69826438225983)) (node (node (lf 5704687637) (lf 9371756723147742019612) (lf 5704687637) (lf 5704687637)) (node (lf 3959857203) (lf 8855392018564662329398) (lf 3959857203) (lf 3959857203)) (node (lf 14966939803) (lf 6051225691885624573972) (lf 14966939803) (lf 14966939803)) (lf 3260743)) (node (node (lf 2214846491) (lf 8486322021404397453352) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 963875880085143616) (lf 69823350956091) (lf 69823350956091)) (node (lf 1053968771877191842) (lf 792721499508572192) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3359091)) (node (node (lf 6641602578041397330052) (lf 8486322023603420708908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4765294601) (lf 891794098334777364) (lf 4765294601) (lf 4765294601)) (lf 110621361578709332299202606) (lf 94567328940076)))) (node (node (node (node (lf 1204363) (lf 1053941278180196404) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 9371810775139363586092) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 6493884492663606050824) (lf 1679437) (lf 1679437)) (lf 202317723713616)) (node (node (lf 1433745) (lf 1080981567373705302) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1008905279289163828) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 5534689831825006821388) (lf 14430150867) (lf 14430150867)) (lf 3277079)) (node (node (lf 819742003734659206) (lf 7896071240443822080028) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148048020) (lf 9372026953419035902006) (lf 12148048020) (lf 12148048020)) (node (lf 69825364418591) (lf 7674728321559367811092) (lf 69825364418591) (lf 69825364418591)) (lf 3424597)) (node (node (lf 53328528777233) (lf 9371810772940340330536) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953452704) (lf 8265096220299510841420) (lf 12953452704) (lf 12953452704)) (node (lf 131407143297191) (lf 7674611237864660615206) (lf 131407143297191) (lf 131407143297191)) (lf 126452897726475))) (node (node (node (lf 13221666949) (lf 100064887078966) (lf 13221666949) (lf 13221666949)) (node (lf 11342766245) (lf 7527091336166825705524) (lf 11342766245) (lf 11342766245)) (node (lf 130305886822541) (lf 5903633718300100444168) (lf 130305886822541) (lf 130305886822541)) (lf 974899)) (node (node (lf 3288604689) (lf 6346436651858344083484) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 7527109351664846848054) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832803989) (lf 6272568601973985820684) (lf 14832803989) (lf 14832803989)) (lf 3326251)) (node (node (lf 87421711769747) (lf 6715389554328785485864) (lf 87421711769747) (lf 87421711769747)) (node (lf 532535) (lf 9371900854828492554298) (lf 532535) (lf 532535)) (node (lf 140202699579599) (lf 7674593214670058078230) (lf 140202699579599) (lf 140202699579599)) (lf 3514795)) (node (node (lf 1008911880453062800) (lf 9371909852132142661672) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161633475) (lf 1035944469373681748) (lf 14161633475) (lf 14161633475)) (node (lf 130307900334283) (lf 936856480001851454) (lf 130307900334283) (lf 130307900334283)) (lf 774711504212951080))) (node (node (node (lf 92368171745412) (lf 1144016569262653498) (lf 92368171745412) (lf 92368171745412)) (node (lf 129205167022243) (lf 8855274923874838855732) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 7305631303900850290696) (lf 7449731143) (lf 7449731143)) (lf 8523800663)) (node (node (lf 10403094675) (lf 8855211860285916020764) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 9371810780636921724982) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631447) (lf 7305631306099873546252) (lf 122609976631447) (lf 122609976631447)) (lf 3473723)) (node (node (lf 10478020867438799912972) (lf 810740298614734888) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 102816283967642) (lf 918839883811356736) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101206689) (lf 7674755344256643710998) (lf 15101206689) (lf 15101206689)) (lf 3506539)) (node (node (lf 55528357404707) (lf 8264952087519248678956) (lf 55528357404707) (lf 55528357404707)) (node (lf 116561924366468) (lf 1144037459110953056) (lf 116561924366468) (lf 116561924366468)) (lf 1080994218401956012) (lf 92368037249064))) (node (node (node (lf 112711552868493) (lf 963882479772155980) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068316684945203691532) (lf 8633995059783214399540) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62128917192781) (lf 792708305369038856) (lf 62128917192781) (lf 62128917192781)) (lf 17114710238)) (node (node (lf 117110136283283) (lf 7896026204447548293148) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 8486466144289054965814) (lf 12148170915) (lf 12148170915)) (node (lf 120960373571738) (lf 7231817312605183361044) (lf 120960373571738) (lf 120960373571738)) (lf 3424585)) (node (node (lf 2080595991) (lf 7084387486198430908456) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705591) (lf 9371909865326282195008) (lf 69823216705591) (lf 69823216705591)) (node (lf 13134604253569890156580) (lf 909815090625626144) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3449251)) (node (node (lf 810742502000967812) (lf 7527109346167288709164) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 180324605132808) (lf 909811794976522266) (lf 180324605132808) (lf 180324605132808)) (lf 132507192090799) (lf 837768496066019380))))))
set_option maxRecDepth 524288 in
private def p27188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4a259c659096519ee334867a8e8b37646eb45818cae16022bdc6570af515f632b857c8e7f1dfc3a8472b8efe1caa37fc77f0dfd1ade3bf86b68e231dfc3a247058f121c4236bc77d0dad1aae3be86aa8d231e0434846f18f021c12370c6f10dc11b5637886d48d871bc436146a98de21aa239ec73f0e791cbe39f872e8e471cfc39147158e7e1c52381c73f0e051a9e39f86a68ebb1dcc3ae47538ee61d4a389c7730e251c063b987008e8f1dcc3a347658f2a1dda3abc7950ead1d363ca874c8dd31ba43b447338e661d9a398c7650e611b663b286d88cdf1e44337478d8f1e19ba3bdc78d0cdd19363bd864c8ef31de432647778eee193276cc34f03020a8c1c14783808e1e0a76bc0c5005e0162743c4651d0d396e0278e5a8cfb19a433e4e2380e6388a6f5c0511bd537be0688dee9bf303546fc408f80de023a045c06f0115086e027821a883b01d420e4223809e088a10fc04f043d0876027821c8443013c110426980e609a2130c07304c1098e039826284cb01cc1324de180e63782133c07304cd0fb602883ec823f013408f4125809a0492093c04d024d01860258060811301bc044408780de021a046c06f0119048e026812282430134090414d80e205321f7c05107dd0fc602883f087d701441f54e018772380276ac0351bf9373e0278dce8d731ae412b4ed3831a39b60268e6c9da315cc0154ecf8baa19ca766c04d031a047a73cc5dd051d1aee73c86ba9aff04b46bf4ecb806637f2764c019004e0fb2763c55f09293b160c78557036d0fce02883f29d87150c760c4a709fd1b9e39986e68e1b1ba43864ebf804e00441ed405d8066017275ec18d01693aee0e481fa9d273a4c12c4de380e6378a75cc0351bd93ace0238eb28d2f00cc6f640978d2e025a75bc0d708ce02d247cc8f906f2242a756c6330b55018e01a824b00c53a1e0278e869cc70ebc75646cd8d9a025a3c1c2a11cc51c1e3c187069d6b01cc15680b49d670c941064eb181a606da757c04f055e02d2292c5450a491a6e34d80969d5b16bc20546918d22025a100c20104113aae1bb89689d5318cc17746cd8d9a082a737c67707091b963b286e48d0b18cc175400b8016025c73786848d7b1ccc35e4ea789b61682752c04d032a136409046fb8dd21bea349c693012d3a8e04e82e69c27013c709425580d60952750c36306d22cb236ec7890db93a1e2cb83f0850b01bc06482851d0d3a7e07a88f29d3b065c1d14e5b855e086a709c2af1cb51a6634c80968e3b1e2438e46b98d72384c162467d8cbe146433e4e9b805e031402d4e5d85f20dfc1a946db818e3972346c68d0db53a66019805e9d2f11a405a4e958062017a749c0971cde1aea70cc0331c313a460e3858504191abe3be86ae8d3b011404b869d02313a3e3ca86da9d1b03542af81bc85931aec73c82c89bcb19f43c9c66f1bca1e4a745cddb0e8139ae3268e6b0e813a26701857c8f171e2c3374e878072021a73fc06b008e071c73f82570d5a3a163c186ba8d9b1b343574e8383620e9a740c0471cfd1a5634a80968deb1df437a46b38d661ccc37c4e7f838e082273ec3af09920f9273dc0311bf937de0198df69cf31e0c3634e77806203340314e7580ea118c05a469d8d3a1b363be86948d0f1a1c3664e5d80de059472e46a38eca1a8a739c39b0589016602580588d431e0c3504e71818e0e9a737c7830d2539b606e811e8d3f1a7c3b286b09cd71e543bb4e69817e3982733c6870d6539963cb87598f121d62100c6b3012e1a1c34c41f983f2004c1004e63838e081a730c2c51cbf025c36287810d21397601b80869cb7072410d405f8096017a72cc79b0ee31884345c68b0ee1395e30086809cab074c0ea86549c4f14547134e53833a152a728c07d08951b3e3c486ce9c9f1054223468d8d1a1e163c2866e9c9b1e1c2a44e4b8cc60f8c265440189a204bc2004e4985f60c6a723c54b0f0f1cdc344c6890f0e19ba722c1cd0055390e330867c9c830bf418d4e3f8cd219f271ec5070ce538ee24686348d4b1a9438fc77f0e3d38e601e81fa9c6f034c1734e35899638ce38d87278f2a1c9a718c35906b60c241314e2f9c521952368c77f0da138b617282d5016938ae31286729c53009401385769c4f06b403e816e9c4b199c08b84cc9c470acc1314e218baa141c20a8440892f19a433c861f0f261e543b5448f891e028424b4e1f8cb2126c2594e1d8022009c1eb4e1b89c613740764e198096092402f4e178a1a0e840dc4e15821200940fe4e138f021b12708c0a1016206da707c7650d3d38361f68e0b8b1e1952704c2fd0631381e05380ad0055381632b85811c0719bc3a2877f0f1507360e681cf0ca93806028846b07d537fe2868446890f113c2434dfd819a016e025805a837f037408541b9837e02740dc4dfb8bba19ca6fcc559048b119c24a405d8096033c122805c9bef012c124805c9beb034c1764df3856218622a9c18f036e154c3394df180a20ec41f64def88ca12526f6c04b01a2016a6f5c46507d537a62ee8de78a2a19ca6f2c7950f09378e15a82649bc3074413047438f121d0a360c66f0d821dcc3c64ddf8bba377628686729bb71e543c94dd986da0dcc50e4dd792520dac46f4dd5894612940154dd38582188a6e8c66d05f20dd41b083509b9f074415982229b9b11ec6e5c3e307f9) (ReplayFast.packedGroup 6 0x37c0a6406782220044086406580ce01a413e87bb00ca1d84354815b06da0dc41b38875102a215c17e831b01de3a740ac415d8bca19ea0adc06502b61d7a032c15d04fa1eec1b980650ff2175c7a7415d84fe056e353806704fa1eec034815b02ba0d540ce88a886ab09f43dd84eb01ea224a13fc27f06aa22f4334806508561e32032c0651e9d10ae32b88b080cb09f43dd879f00ca0dcc1b883670ff2205442b82fd04ba0c6c18c835d007a07bc06f802b0ae6106c2e7427f84fa1eec1aa88bd0cd222c432b8f41116e1e342eb83730ff109f62848673116209fc45c8355117a01b4035827d0bae177445b88830b6a1d7c38a842a84fb1fe413e836f06ca205442b86c1828e10b617e835884fb195c1aa88bd0cd21b043fc827f1172019c035827d05720b041d0887484ff10b4284827e885b14241aa88bd0cd210b445c86730bb63d0c3fc88b10eba3db432b877a885b1424339842d0e1e22a47a388b11106195c7a8470f885a01b403384eb112619647a88dd9110510b61aa88bd0cd201b4035870f0e261d5c2da88b71162175c32b8f790ff109fe03680670ce6176c7a185d90ff222c43b0875f11061aa4361871504fe10b27c2c5d30ce53e0e1dc83ec9f0315ec3adc7110eb50f7e0ee831884ff03bc034806700d63e040ae827f0f76079c1ef4f8186e60dbc3dd83df820a20521eac3d5002a0f7a7bfc77b1efb1a2c3114f7b8e461e327a8c355117a19a42ee8f510ff21d747bccf6d0ef53dde17e835c9eeb1c743a1857b1ee7191c259442d91260f3c2164f718942130a7b7c2fd06393db61b78365102a390442b4f6b8a0e02140a381709ed31c1439b4f6785f60c722dac5e50b693d960d883a29ec7141c20a84f89ec314247ad4f5f8e3a14647aec7370a913d6e0a384fa9eb31c7c25a42e385c60e9a7abc1f11e113d560d285509ea7040c2614f4988ee15427a2c4a109f137667a2842c9803140c3394bff820a0c721aac35511521c5e2958682885701b4033847d08551b862dd867289e30b7c1d343558e2e19cc1aa875f0e2a13c21aacf4f0e2e0d54339466f84ba0d5a278c06d00ce141c441847b08550d56034806d06aa215c34186810bfa22e428487bb0cde141c27884ef110630045ff8dd91e8d19be1b983710ff2205412e863985fa0d5a1aac35506ce14243dd43558cda01a4035866f06aa18e4340877b0bfa1c4c45c8f470a0e220a337c6e10cde196428288928e2f01b4033871711723d0c2ec85d30bb61d7c3ab8883116222dc38a842d0cae19ac1e788930f0a1fe41b2837306de215c3dd881505fa04143408357063a0ad4131c1cb04c51c5e7a487171e8e220c7a8c5d51e9f22dc7a088b09e8f01b40338f468e2f22c438b86c30e2a019c03586571e8222dc2eb87f91e9e1e3413f866d03ba079c42b8e0910293d3e2eb87f906ca0dbc42b881505fa1a042de83569e8301b40358f409e93186c03680670ebe1d7438a8f490bba17543fc88b7116219ac32b877b06ca0dbc42b881505fa1a0c3408357056a11d430a4f4d820a0c7a7a5c2d707413d264418f4788fe10aa7a2c3cf11613d0e036806b0ba622c445b8f418ace16da79fc5d70ce53cf602386f90dea399c34a800304113cee036845b0d213ce603780c701693cde28384fe9e6b1d4c3bc4387869e0e1a799c189030e3522798c29d07260e0a797c56d0b913cb628781729e5714d4794c4a709f13c9e0c880e502993c962ee84488d0b091c3424f2381d60bf40a64063819e018a790c4a70a06149c27c4f1f81be062c0b0814c9e3b07e40fd82ff06350b2613681c505913c6e17580b30925398e01f8e629e33033c78bc24b00c13b462ba8ed08b33166432a4f158aee1952789c5130ce5148604b87310a413c461de83bb0ca93a4e03582a3069e3a4a3c7c0cf0f1d3c3e23283ec9e1b043c289816e8c0b181433f4f0b88e60fb2784c2fb06313aa606b8ea89e0f11c41f94f05832a047a781c5d50b9d17ce30d85f29e0317f42e64eff801e016a77ec2b10c520baa77dc22500b11e0e19287829d7b013475e4ef9850e19ca77bc55903793bd628886729de7042c08880e106313bc62b685ce9ddf13140904eed8bb219ca775c121004e0faa774c03d09823b9e1da83da8d1b1a341a84ee587620faa770c4711dc13b8e2e985ce9dc3138c1f84edf88e20faa36cc6d90d613b7627183ea9db718b43394e9189ae0faa73fc02907b139f60e681fa9cc713041ed4e5d839a07fa164c2990592095a721c02501ce0c6c0ff46b980d609b40e286b89c2f00cc02c41bb8a1a06ea1dac3b7076a1952145c28b0ce538563c986789c1b1cf42a44de581aa12426ecc7150f19375e35787828d730a6435c4201808e0802366c0470d991e563348de48f230144706478f8062016a3c4c06d1cc51e060248e908eff116473e477d8a2a385a3bbc03d1c291dce1508e7e8ed319b472e47678cd2390a2dac66b0b6916de33585b68b6719ac2d945b18cd616c22bfc6570afd081e023820684af01ac12b413b80d204ea09ec06902791026036840887cb01241f2420d808e0832104c0470411082e023820a8233011408c440780da101a03dc06700f51d4623f8428862b196c18a44b98cb212e225bc659096d12d632c84b484b301ac12c440b80da102a33cc6690cf10d46336835086ab19b41aa43538cda)) (q (ReplayFast.packedGroup 6 0x1a9603c83730d491806300867e91130f2c43fc5670af5217e287856090b7129c27c885709c921661e58f7490ab19c40b7816d006e022a429c4150891213e2f285671f0216c2426c30101fe0c72425c5e30ad616c2412c1370aa11a960af86a5096d1ef603a80731de11ed63da83d68f730e8415c86208f6b3c042d547b38e221dba3d5c06f00e60b5c3d4c1f105191e8e334866b10be336c42d43d78f4620947ef87a907ae1eac2d483410f991eae3d588590fe21ecc42e8853014e02640378073092a12041948d9f19ca09c413a8da3048e363a3d9c85510ba1fc40528099001e00843e682eb03f60afc0f182051b191eae42987f1014e029404c800f0042169c2d187cd10ba0bac24a885503f60afc0f184811b2d0f5e3d187a910a63f7c4128fb1014e0264011800f0f66213c273884d0f563f9442583d709221ef23d9c7a3104a199c3d98fc30f6a38cc42647b589361334394871d1f751ece71987a30f523ec43d5c84d0f56028c04c806f003e003c03881b7021603d467547a9904a3ec403a806f003e003c0388f0d09d21eac42784eb109a042c3da47a38f521ecc3d147b5893603d408b8d6519d6145c2ae84fc8f673c347d8887f09d21ed404c8023003e003c3dc84eb0f66042c02d83db022e0f2c6788135189120de03a806f0046003c41b487f9fbe3c342758503003e003c0858fb100ea01c427e855719751fd607a850a8d1b196417c837f0d191e8e7ec87a28f7b11ec1e387b79b560ca46ad47af83c616023d1c7a91fc633a43d187af0cda1fd444d888906ca196403780711f8a391a3d7c06f00e2144c2738171020a0cec40447a39c6633a433680a70146026443f87a30f6e0d940db87af092a18cc1d347af8f661964726807500de008c007848108f61ef43d785d907b6111243fcfe30f523f7c7d8806f0046003c7ec87f51112338c43f8079078e0f5c6614ce38a0e3f5a661ccc30652338a674cfe3014e026403a806f0046003c03885171c663f6427e8fc10fea226c3da88890a0e0f5c248887f00f20f1c23d8ce89fcf11f430f4cc79fce331c2108cc29fcf108c2128d5a9fc713147f14fe58a2a3f5a7f1ce3309d93f8631384949fbf0294010821b1fbb169c1114fdb88fe39327ebc0a7013201d40378023001e0f6c221844919b318b424a483787b6110a419c2eb074d1fbe23d85488f5319b403a80710fde0d9466c883b1c6620cc32c878d0e463f6441b8fd70a16145c07784fd0a02142432987a9063603e43fe4fd9814602647608509036e0e8a7ebc66d06ca19643c6872300de01c424d8e47032e12d4077816b033a1ea27eacf7b0a153f4e6ad8fd1825e325a66cc0a7014601d403885031e42336427e8f9b0745333e2868cce9f9f376c33d4ccd80ea01bc011800f0baa333240ac37f1029336e2e98cda9f9b0f3c2bd464d8c9a3f2e39184b29f931c8c3264fc78a2a111a7e2c1970a1205ba7e1c5171f83142403a807109f93efe2e785d10ba618627dec3d909853ece2818cd8999f17647d94ccd87b6112265dcccd199e0d3c65d46d38e8e1b4a780c06f00e60b7c7804f0d80de01c47864fbb80de01c428481711d8203bc285884e9f731ccc34c4fb79a0a054c6524cbb80de01c465d8cce9f6b3ed40f081e70fc13ed63e281e310213ece03a806f0916111a683c5670af9336603a80710a5613f2666c073199a33640a981551a0d3366666806f00e632a40a88cd89e1b143c0d8816e9c6701d4038850519951e9e3d380f501e620123d3c7a701ee1eca675cceb193e054c6764d658cce045c07a84cd1c6612d2693c6d50e4933e6037801f001e01c4786816a9997128427f4cbb99960cac6758d2702ae32ea2c6c58d0ca9332e03780711aca33e40ab8cca9f571dec345861e9e03176c14847718ee21dea6b3c77b0e8e15ea67dc1e30b693336037807300e233346b3815719f51e4e3c9867a8d1b19b41b2868c9ad301d403884a70a6e140266dc07500e63c02667c06f00e2333c7d58d0b02aa336a667cccf1ad13b0603a80711d813ec600f80a3023d33560ab815119a93d667ac878a9f5f3dec2594fad8bfa18d267ec7430d1219042be4ccf99fa055c6674fab82a2054c6564fa98566074410e4fa784763aea7d2c2af039208ec10e4fa38076022a4d0c9af079226827d0c63b0c8e132a346c2510d193e7e0eb81d90ca93e7603582990d313e6e2ab85429f33116c1d7858507c93e5e20e8f958a0e0442348c06d08b21a427c9c2a703121a527c8c65d0cf53e3e069818f01693e3623983f09f170ab414081cb04c13e2601388bd1baa042a7c3c0cd1c2d3d6e2538f5a9f0701047734f79884610846574f6d8aca15ac5874f5188e619fa7a7c0d5018e32d27a3c03d021d167e2cf82229e87027c0de4f418b5e17d26ecc041005522f62b786548d770a6416286bb04a922e614c81c504da095a45bc0b3014222c610e801300b122a630e82cc9127064407281269107135c43ac47107e1215e2358f8285e3093c1ab40c98512032404542e985e2027c174481584a217946d747f98746059c33947bb86060d5a3cfc515010a05ca3b0cddb0cf11d7e1b48a608e1f29841b78a0c8d4f243c1b68b228b6b15942be450b893612d2215c5650bd215f42c483558e9a1d0213fc5190cfa09f62a5815b8e7a1e720acc50b0ce5044625384fa821b) (ReplayFast.packedGroup 6 0x390a7f4c65d1fd13f0e14e8fc299c738cc67148a9818622a27c9c0471f2539ce05f8e72870f0a8c1c34fff8bae3ffa41bc50d106d40de0c1813c90a7141c4294f9b831e3e6a342c0d70d091e2622b87888f030a943c0477f80921dfa817c509205d40962829024a017113c8054c2b8a2a30aa666c50d199940d60c681208b3f0adc2cf4f5b8a123d6a7fec5911ff91e8e33687a29bc30acc6f05033877613e2818c5a507d940be0a384fca05b11d415a80b4a05711fc2a450298cb619b41b1877aa04f06c442f5025828e4042811c303065d4086311901f832e0ae41d3501d879215ea80dc2af044140660e4821e9c27194c199423b8476384a046c0cb0119081e0e18229040d330e0e38cc2923b14dc08846a78d4e0d841b3891ca02f1c7425a50158f661882809c1c3054e081a808c4a109f5403e0c9810ca01b15c4015500b875a108420350098b263c2a711c1d11c45401e15383250d9940160668060a00717542b984130b914006800900311a2079446d500383c2078c4775001917e233c0f388c08c27034c0da81bd05ce0bbc2878fa08c23184405986129fff09741474ffd8c9e090472a82af04393fee01d80869ff300d402d4ff780c2017c050801507d508262c282089fdb01347f683f707f2356a7fac51109853fce39b85509ebb070c7ae4437803a003421b83d88f0f1e1c2a84ff18ab619ca0ddc0a9013614540dd4fef98ba31841fa8c5e9fdb01340258c491fd70fd46264dd184a237427f4c5e90b0d3f862f483791f213f6632984e49d03071c10042a185423a027d0c5db0ce53d761138fc0993713044574c27993610946134edb828e3eea6c3cfa10b0d361621a84929adb36141fc8d8699bf00640068cd39bce042a628cc511ada055466f4c5182ae0544669463f8c9618fc2654c2d882a1722615c5dd010a112a60acc15185a304c0a98c2a982b305460b815518a130560ab8151182934f60f3858099db02a404d81bd064d22464488838993b0c4c2bf47c7868e1f1a44ac5650af5211624d8e4a8fc701443f1882d87f20fec68d47e380a2012c3e9cc3907ea30da193c04d009633b2102cfd7064e014402682050fa60fe41fd8135025e33cc2608d568fa708141938051009e013402587d318ee310c0948c31098232723e9c20509ce0c9c3e9847b09021f8c44a8845105a22ce2ec8ef4912b045c44a47e3913e16a42d187e2912b013402587df864a311a3e9c051009a012c41c8899022e0d0462587db07c6169c4534205809a012c00e800d1a7a3b6c1ed82051072222c7ae88a2840b0074006832707b60814026804b090222542d487c70fa63d743ef4895809a012c44a884511663d761e583291891081610285a3068222462408844840b089400e800d07b616ac4488205068202a404d804d009611ec1e5882d189217640968de7036e3172448c8910fa53b6e19383fb003a00341ed812f00a20134712c3f91aad34f6193804f009a38941fd812f115e34f2712c04f0096014463b88af193b0fd463a48af803a00341ed489d81ee12e2102c83d040a22ba448c891040a20c23f1c7d7106a081444e4327864e32743f14ced8d3e33b40998d61825a30a2676c04d0d3e012c66ccc3f025230b234fc137026a04bc6764119841a1a7c08c4c9d993a02b404d8f5d1fbd327605680a90a86139c04d801d003200340db85090ce631ec66c8c9d021e35d47f04d4187ee357266cc04d009604d40948c4c993b01340258c3b025e33d2627c4bf0ce51f8e3f180ad0136313c2488ef518f702b404d8cd8989f01340258c9c8fc7012c02687e3193a026c0568495092218cc3be8eda8fc713b4026805109ca013c3278c7b015a026c7ef8fd9092a18cc2d085a9074e1f8c117804d0096313c0968c6298f7013c026804b18f604bc6a04c9d9ac204bc64e4e0d9c7e34fe706879c9933003400d85dd03fd204e69f8e248ff714243394327815a026c3fd832710261254248862d1de9204e6c48fdf0152026c00e800d036e144c0828673063e0c6c3298f1d098617741ec432789ce169c2d480ad013612540548051009a012c7ef81b71fae0c9c4098d5d025e3262193c3271069204e026804b07c6210c08b833b189a204c09a810519e93f8e085831e9b133f5c3e047fb9fc63f6434047c18ff60cec1a087c08ff71f1c1a287fa9aeb013c02682fb06651f8e00e800d07b6014402787db0fa61f7c3f187cf079606946c48d750b0a36127f1c04f009a0cd47f14fe5837a3f7a7f1c01d001a3f861ed8fe1003a00341ed804f009a012c6268c79192e0ca441883cb10793f86028804d025e35741fb8d5a9fbf01340258fdf189a04b46304fdf826e04bc6994f5d892a12443168e3c9b4f21647ae4d3f8e4e1cd2193c04f1a7e0c9c1948da69a7f013c0268d3f064a354a7ecc0ad01363f827ebc04f009a0cd27e2c0f70a153cc60bd8f309f870e3c11582cc9f830a6c1004fbb86060d627c0c4db02413bc628481729b47070c104c2a90411367e01a805e9acb381c1f64ceb816202840de417f9caa086a06dc17f01b60462674c4a919cb0f0432a4cdb81c2004c17f810899870a84106492d8a0e103c79548038caa11bc2e183c108391ec63d880f301ee24b23d8c8ef01ea2a223d2c8030f4a03dc3d8480381ea03cc4014cbb809a048400f80b49137013c10e80210169))) (q (q (ReplayFast.packedGroup 6 0x466e1e487ae8c0f181c340426f8bc609ba8ccc5e50902125a8cbc655201b15bc80650e3a1c600aa8cac3d10985464e01481faa22b07b40f9802aa1ff43fc88a51918bb2112a84dc5e504dd09ce25488bc84df195c13786890f0a426c3b687570c4209b42d9426f84de1db43a187591a0e09cc2d9494f83ce253a8c7d0fd01693f3e7e7876a9f933f2425b518d970e0d0c552518b86822652873c36f0f15437e87390dea3130d0c5435187867e29128c2c7110b693ad6578833f16d138c602a91670f5d389e381874886131c4439c408181020c2436081470a123d6c25385170a6a14e427f8359040a0c2c7188e271d6a0d6a718ce31083909f613e8e3ea3073a2c683494f929e27a2881c5151dd90c268818308a30329ac1b589e0a2ff00f475d517d88fe1e1a8bdc343151141461a18a8e84df159c310826f04ee41442d9514586862a4289ec6571acd417682e85b2a2130d0c88445b38ace16ca893c36906de285a87dc34317213d0e83785e31569020688181470a1202041848f5b094e14d427f8359083a0bf41858e31802a449c273810e8613451487d40818a12051c89e8ec11eb6129c29c85171e6e08142088359061202047188f4302dd44f60a39103227a45ea87dc509028e3d8427f90fb224145ee0a38f371ec2103c87d8542a2f3120485d51778f66188a6d3c4811b4d45b61e5885900aa12048b651758902216483d517388ea1a0a8b8c681056a18e2881c1472205332e289814719953da67b48428a2df3dd48b6c6fd080545ae0a38358a2d3041427651678e921c0c201516588f63d528b1c657213545868458580a1a30f3c868515f88fa10a28aec0a10a851bbe34586ee90971014425515b8bc2145c33f515981d2048a8abd1470a91204e4098548a2ab1dbc3105153895219528a8c405078a11023cac3910f29453e3b5861e8ee30b043b8514d81de39227afcf5f1c3d452e0879126a293146483c51478e7a1dd28a2c147227905c6893803b02e1450e28b84e4a28311ec85d513f878e3eba89ec65306b144ee3a6876aa27317a4310513785820afc4ca513588da1072899c3c71c3d44c628b8f5aa25f145c817512d8a2e1522895c3c708f612cc21491298e261c82893c16d02e2031c04551258bca187a26fc4df0ca9448e29b8f5aa1f7028c87d512188da150a88fc30906ad44760388358a237048419a50c188da430288cc56b0bc616ca88bc2fd020a0c6a88aca7306d627a2889c9e506d629ba888c95506d624f2887c07100e60d6a886c099014606f467c430986120c2c015510b80e201bc0b8510986760d144b55107837a05ba881c35b00e6440a882c33b06862b5a881ce3106b60ad434050e786d2439a880c3b3083943fe1b4836f143d43f60d683a4a1f702bc71850f98e3e1dba87bc5190a9143d6334819d213d43ce160819b1ae1394e28c8e52a1e30f8c7f447618f0a19742f485190ec143be14f8e60a1db047c27250eb86d20dbc50d50e986de2862873c36f142943960f381e51291438e2b88654a1c329b41b589e2a1bf277c1b58a68a1bb058c26148db86e20dbc46d50db878a03bc26150d98a0a19ca86bc5050942010401e84c2a1ab0c0c32a50d3879643464448fcb9f961d22867c1e703ca250a355c6ab11a20dac47250cd86d20dc41b788d69ca3145472850cb879612ca864c5ef0cba19e2863c3cf1ee943161099022a187132465b50c188de19fa368c77b0f161d1c3688649862a19242be50a7a14e1d224a7c1e5129d42fe28c8678a17b15ac2f79066a17706943c3506d8e7a1cbc391865f0936146483650b981a60b9c85bc0af03693ebe32c8faea16b196485a878ca16342c43dd415f80ee057a85ac7231f8942ce07a84b8a163388c81150af8072023a7b9c78d0f161c8c3888f730afd33961df8ce49acf159c3358d668d570dcc1b689da83d71aac0f550ad86d20dbc50850ab81de429a854c6d30629192e3a4874b0daa1c8c18a864b096d429e39184b8a14b0f042bb50a388c610725afc34316bd4286320857a9ef73dec25c509f8a32391a84ec3b908d6107284dc66b0ace3a2284cc463092941360ce8922924f249c8264f538a220f4c7a950978902154284ac363165d424e52b836114d12cc61b18b30a12312a4015503b804e00540874915922a40ea847c2290b11423625b908b8e461d22844c8f106da29b2843c0d5092942162378616a1071c8c25b50818aca359a83fc4810f0d41f63ac907b8eda187a83cc65d0bd219e2839d073179941de06b82eea0eb0dc41b48928a0e717a45e3507186e20da44954bc98bca17bc5e4506f8bca17bc559506d8966132c1fa8548a0d712ac32a475b8ace1d6c444506980820f6a75aceb507411d6e3ad85b69797178c5e5506787c6161a832c56b0cc60bdc7e450638796387a830c3eb0b41417e47a836d14e141763ae879b0cf5416e47b836d14e541662f48f90a0af062c05a491186c60dc4488505583421e1a48ac36306e22452829c8f506ce297a828c75b0af9249e1b88369124d40f681e8a5106ce2392827c4810c454136479836d14dd412e16f83a0a09307441598268921f0d8c1b8890ea08f2acc2f78abaa08b0d8c1b883691215410e15a8616a08329641b388eea07f19b43358a5ca07b0db41b088e2a07729741b388f2a07319a43358ab89d2706047494e4381ba) (ReplayFast.packedGroup 6 0x4a06338816e818b19c4148402f805e031271ace1f093638d293fc37f05f20d422fdc56d0bf549f606f80e309f549ee28984c2a4f317a432e8496a4eb0c9493a527780e60ad474b5275854e082a939cb9716560dfc56d51738c2245cc30a5271856a09a26b5c46507e1337632c868899a333440aa815119b9334666881571ad534066808cb0a4df33fc0a98d0c9a03343c0a98d0093eb49bc52381e113e949be0f281e313ad49b605a8021043549ae0128108a4d33e7c13052678b2a0872932c09d0162124a880c4632201498e1fc8cf2a4c3053492cc01124b1497e0c9814ca4bb06540924d618266065c34f8d609cbf0a7c72f88a88d77071413686baa4b732ac65286b91951496601383d8a4af01ac14c826d1cc149560688060a4a7175c889525183a20acc10d51ed81ca47b2927c46b07720fca100c2fb007a0c6a002c00500120802926c519249706940ce891e926f24dc5c4819d125524de0d2819b126d492623084550a9117e623085f8a48f3a6c1265245882a3cda921c0dd0245490615b8220a47f0ae4311523d8a2e13e289ac1051c910f0632784fb09fe0f0489a523b8a6e19fa91cc5e520f6341a91bc5e90b6a48d63a187b98eda1ee2919c47d079248c630f87b30af51b66192922b0db20d2279acf350b0d48be101832ea45b1d4c3cd51298d1615ec7f483f50c3d3ffe16b8ffea0fb106c27c4e8ba0b23a2c2da50438186114c73050118ace1d1c3ae922d0af916c683e85b09be319b40ce83670f0d36263a891291c3d326e0c5814c915b165c6f848ab8392086a132c073056602d20ecc26504c207642e448a781a215548e748a38b8e410a44cc5052021202e38e86fc8dc3202c6c480ad015608142d385a90a2e19fc27686150a0a1284370488b86760d0c41448518796347a405c80b100e3f5c411c33b1069202e263880b10461464102480b8676131c1028fd71015211e20285c890730bdc1b183528dc31b8427c480b906a146442347db894e14dc27247798ca20cca3b2c66d05ee1d92263c4c7040a145c91787db00a2013c026804b0032003464d87791132139c272888b0932194c094812f186212d408787210632169c3a381dd114616d44534779898e0814028804f009613240978c76898f081428b922f0fb60144027804d193648c441c8d750b52202c19988ab0b4e196c32982f30606229c45184e510a2159444c866d0cc60f8c26387790ea6161c7f485e10cfe22b2918c329193748bc3ed80ad01360144026804b0b5212549188d5d18960fec09a8d57193633ca918d22f0fb616a4056809b092a169c453801d001a3fb41f183db09ce2262917d22f068220e2917cd75068a202a916c5b303ba093c14750cd85720e82838ce4903f9416e838905a8857197421548a9853e22a21c3c181070d17ee2e985fa9e4b021479246aba19a1aaa429c5d510a546ae28491aa96af19a45ab503581ba40d27c4c0291f11111632b8e46888711143388442a4570c9480946b38b0a3e64359820aa453195c3444cfd8cae33f2913c2dd05a202d27acc0f51eb1387601f8e1d02154896295867ea44707c418c522186020c6a74bc0d51d2d487e0ee8580873b0dac160839ca43b19b41b38688a43707c470452198d021a0c1d183a1242f0ac47c75215852a0a4c1688268a42702bc0588616a20f01c40379106a42301bc03a8448a41f01c403a84fea41b046c199520ba3a241aa062c0c5011537f66fe8172a40f142490352098ca20cc2903d1af09fe3cac0c980b4a40b118c2484f4782e605bc06f8f46a40700fc0875201813602b424851ff89520f0a8fec5191c9947ee0b0842ca3ef05cc0b780fb23ed22f617d88bc84f7094413d51f986c227620fbc03d03ed2d5e336866b16ad17ee2fd85caa3ef01c401551078132028c88351e980ea47a28fac37906ee27aa8f9c4670a8546ae0a291aaa3e30ab41324ec39d8613f2173c0b305cd47be1568260a3db06440904ea3815e3a8a173c0a105cd47ae0c880e5023d47a61d9802aa3cf0dbc1b18a02a3cb0d941b189e8a3c702cc13042578b5e095a8f0c6530635448689084fe827f11c41f640ed827e05b40c680ec9b770bec32a476986ca1da26dacc851b6a0fdc6dd51dd8a1212bc0a291dd23bf44d427f51dd8a1246bc27d841d028a381a0a0c14109f547364be898d06ea267a755d1cd1d5625aa8edc4a1235d17fe2e785ff04c1476607d802aa3af0bfc180802aa3a30c148e851d589aa19528e9c4a7235d4746183802aa39f119c24851cd86f20dfc4bf51cb88f615428e4c47b0805471e0428fc6a38b194c19751c386ee0de456151c188fa372a8c5d18b15ad46fe1a18966a37b2c8c1bf8ad2a37714248dcc14109fd46de08e84e4a36b44244a8833f12a946ce07080e30ca946c6183832e9e4b145479251af8a1213e28d6c1bd02d53a4e0e38e92a35712bc27d51a98bca125a21ac4350ce5359e1e58d669c4b356c7128c48a34f079c4fc45b7849e16da889c50f0ce543ae87591128b6f10142db430b810213ac18551a58ace16c28a5c6690cd62f3a7b0d115063110e62548ce907850c2e8b5843905fa0c2c32980810a1e051c7b084ff0a52107400a914aa0cf178c83344398102143c3398653028e3d8427f84390aae05ba8d1c5df0ce546860f18e04a0f71d0c83d519f879229d28cec2770c45)) (q (ReplayFast.packedGroup 6 0x9a2371c6e3194600cc0c688a88dc71b8c09b824318253af6058809d0929383e05f80bb1163328c0198c128dc71b8c45848b78b2e0872458c6c91825036e64f834d01b522a606d8c9e8dc7027403046c9826e328c0c692be8d3b117c230845b196232dc9438cb28bef3b94657452580b2304a1d5c47307e50d360618c9e858f086c0128122858b08d4652425581a63af2106c3f91961062e09b8ca282f30fec65740c3806604b46514033818632c40198cac818703340618ca7048622dc00a8058818703340618cb92012005402d40c3995a0c940bc80c3193d05e60668df7194a40141128cad24561abc364824b19560e3c4548cb508ca1ac4398818d1dd6016c00a852480670eac65380332009036e0978c12818704b40978ca3182605e40668cb71bee0184652822501861b8c35790130486329a061c12f182604b465180cd00c2016c00a818525760a741c783850cee402465c4033819a37dc652822524561abc36486b11c1e1ab4742824b19560e3c19282a7038600cc65c80c3195201cc15a820d0162062c0c68f4101b63282106c2b500e603340259277196a22c405a40c3806603346fb8ca517de2fc41368255058e0b141a680c31f5504661a7813c800f32e430e84550186160c14b80b3098a3b5464f8045030a000465382b319523e7439985f70cee000e26b8cb680030614022832b00021a5434e86af000e0832000c0010006046276ac3e92061385e03581c71eba3f046528225045a385c6094dd9823e327a35fc4c509921afa06dc0db193d22de2cb88b707d9229e0968c9e8e0f0fe42aa8cb4854701ac15186948d2716b492d4299846e3ff465541d1876a37620bcced5195e155c0bc8cb1019a3b140e883f5196907464539103048905e644184d70b4e3fda031c049089e01b406083f5053232bc65b8063195607440bc86950d261abc3838ff882f305d40bc8177193e328426c80e50241402e2d6840a9ff338646528ff91b3e402c6574ff9844a090c7fc429980da0fd46578063195607443638ca301821144024817d0d32399c86141d1852e0a6414d829f1952329c65c81d10486499a861c3f5195e00d402f8e19044a090c6528ff9994e48ac65648b181421be61fa8ff9195d1afe0938c9e875700cc65c80cd056e165412188b080670eac0198caa8757092c8024033819a00cc6f680590d7e32d2019c0cd1ff232bc8618033194a089c653824300c1089e11383ab0b0a1be47338da2a58f3c6465550c3898a430c64f80cd031a04840088ded00b232d435f92bb849632aa861c4c5019a132465b8ed50aae3b1427685131ee13d06066804b1d7a02d464f818f21851b1e1fc83f518263b5465746bfa5760dee1fc8c12859716bc14c806b117209b435f8e850dd21b1c3498f4106f60b2a740c06b1d014b1619486cca587089c1168ca518264b0c34b8cb4a5870fe470c8c12a20310c488052c1886232ba27bc4f719654af60c48181257a32da95fc12f193d4af627b8ca0a5770a7c30e82250186090c1248ca7194a16146d183f50d5e32bc3648ed5059a0e6c651503189b60faa1d5c5850756117c1f24525898a138c8188cb7092a118433b81890a4921562ec8854966300f4085475f96620d843af4b31966229ca95cc36906c62c8a95bcb8b06862aa2939cf7906ca0dac5284d159a2634541368d1696a749cc5a9837516312e465898b9106ea2d428fad1f515b20dfc59451f586f20ddc5634d37a4e60de41bb8ac89983134c32a4a0d941a27b44fe837f143d28368fa89fb06ea283265eccbd04ea09b46604cbd997a09c469b48d9a56e236407b88d0a56f03cc07a89dc828314240a04f7986d20dbc1b189fc9a5f04dc0978d2e9a4b3de468f4425a56e34942128cb4a56f109c2108cb2a56b3ea47d282929e830a947a0505586da4152497c92f01ee23c2959c0f701ea23da4f9ca4513e6079c58252b1a56206940ce88c6a56326540cd88cca55f340405a40eb81d60532956caf9167e0dd45b94b45968a2c0c1ba8b7ea23b2554867899699b34364276469f8d3e358466c47ff8796291a3f8c10522391fb63f887ff06ca1fb288ec51322153b8e03a80731dc53ede23f85508fe30d8c1b787f09d87030c35d4d639d8234160908330802f38cc00b806f0046007c00780210216043c28491f69a03029c051807500e23b0a3dec5d70f791eae63487ab07ad33de0ee828c99af3edc67b4c5199ae358c0aa8d04983f31446804c1d983a447460c826d183d4476138827518d53bfe04c8efe9f7f140c27f4f778606447263ec0a7014a01d40398fbe98d301cc0388f76983b3074634827918f90f76011800f1c660f72955c4a70a014aa60968c5ea54f009c2568f3724bf497c27c52a58896111c1e28405109d4a8e207852909f14a867d48ffd0b954a7e1b98688a53b168470085c8a53719a47024ff390b23fca94cc481153543964ae8a9f03c6277a0f0d0e5146a07844e0529783c627728c7d227231d4a5612e87ba9cd739ac2bd529384460932302c53f0c09397e0618e5ea307460c0ae52918bae15b42e5528f8a223b3a946c18b1d614a2e16c8294a0230ae4808528983c6341a943c4d71c01403e79b900f09f109ee1b2827a9cff004c73f528585fe0c62905d20b0055485e341868107460e8423a9216a507182433f5177a2ee16022a0c5410d05) (ReplayFast.packedGroup 6 0x1a465880c30dc60fcc08d821e818701a46588009194e0244059802704220fb2034c0d901ca32840488009194e32b41598ca9069e04ec707806901860464609804308be0e0a08cc0e5194202440048ca7195a0acc654834f01ce0d7c04f80111df632b40198ca30726383c15c86bb194a08f41cf897e8013024404f80110012089411685248013383c08c8cb708c204ec02380e5194201a406186950dea1a647338093030232c42c282090d9a002419083e5098a04920c0c091016603a407380270f210466013818108aa117c65a8119196106067078cad027603946508069012202cc0138edd19621614803413b812202cc04f80e5194203a40738027030605dc65b8ca30066304c09d8cb107f20fdc3838cb5195e473c2188f368277138c70583f28233138c6f5409799461b1c7a74091995a084c653804701ca328403480e70186036401281810122067c04b86a302321134239847508de1a6c6588cb719661c3481b83af069e04ec2054119812203a4073858d003e006404980b5012e1a8c048819f01ca32840c08213194e03a407380d9004e00940ea820719660a6408c4207804e024414082071962067c0728ca100d2030c0c08213194e011c07380e9003e006404980b503aa1a6c38680970d46036401283af20160466152811919510a0604880e51942039c07480970d4603640128cb7206e0d3c654828105490a6602385ad0b8e3a4c65441d5853232dc22e8459196232cc1d581d50ca90a661038cb108a232d414c845719650a661c3848d1005081e27183aa812f02440cf80e5194206041098ca7008e01a407480e70186009c04b8299196e081c228844f196232cc2718599249d081e01380e701d202440728ca1030201a40618213194e011c0cf8097003e0064049844d016a0a6465b86cb0d62009465a8f4f1d6e03446518cab18260e4c11682cd0c36081c658845719660e1c2c182a11952171c15243878c2a170c32a429988ba32c4103c5991e15067e00c801f012602dc06080b508d232d2048c0e5194206041098ca701ce030c06c8019003e00940498cb9040e02dc06080b5196a11942338463196232dc65985850cee02443b1870b0bf21e2409dc5ad054a32a2048c0c1196a119c65b80910d461cc409d8523029e15140cf8e111945081e65c80e5194206041098ca7008e01a406183870b361a6434a8e670dea081c26284db196216141f280091d65081e0728ca100d2030c0c08213194e011c2cd86990e66399c0138207196e0a642c283ef19610a6633b8213194e039c07280c3004a17e42d682a51952330c1908298840f084c653804701ca328403480c30302166c34c8e67004e3c1c6588585064a401c10392c3045e3294655805d1825166e07380e508c2117c22d8cb7196232cc70d924e853303946508213194e039c0618025054a32a41928298870f32e40728ca10302084c653804700d203a407380c301b2009432a856d054a32a41a7838707070e0c04b438781ce0394013846108aa117c65b8cb51962386c6f543838d4604f2152c35904d10a660c0804700d2093c1a78cc306be2b2c35886af0dca1a542f8838684270394650806901d2039c0618093054a0c8432a8cad0302167465880490706084c2cd856d19721b24824845f19520d3c14c86990dce3b641c4838f072232ac3098ca28533412465480110032007c04980b7018202d402c8cb508c6304c65982990b5e26221c1c0e501d2006400f8093070602dc06080b5196a118c23385008707009410e859d196201240728ca1054a32b40c080e701d21954190806901861a1c65c86f9196a114434c86e707060e443638ca28707060406180251db20e0c654834b0b8a49c237cc0e519420a941908cad0b3a32c4012821d0d0e32e400c801f01263a5c2348ca3016a034409b8c128d0f0894024818100d2030c00c801f004a024c22f8699012e1b9c34386a30e621be465a88b1016a3d3c06b8ca3195639cc1c88f3104d63b641a58261195122c665a845f0302030c06c8bef17e2119c65b867702760e1482a85228df3090c1bd459d81ca0a9407380e90caa046c013859d249e0fcc23885008dc7167432a42a581d2039c01282230b221952061c025052e0a941558cb90dc6088c0618c9f01ce03a42cd46e3855632e415283070dc612bc2cd46e3854a0a5c012821d048232ac14e8cac85570aac65640c3825e030a364c30701ca0d622cdc59b0ca90a9665382a719590a062e2865483ab11bc2e18f9683a70a040e981d519810a0601483ee84af034c0c541c1855a0a020c8c0d71e2d05d665481c1017f0a9412b4093812632dc3648c130df232c4058809d00b6005474840938d92304c05f8cb501821be465886e3194e05d4058809d08a637dc02d8ca5002a0fb42c180931eba4b1a049c0bf196a030437c8cb10dc6329c058806d00d2024c6598ca10772064464f8cad000213141f540c1817a030445846f9817e32d41bd80bf196a027437c40c38186304a05fc6c9182600cc65186e3194e3bac655829b017e3b92775c0b1013a02bc125863305d612546ef92649dcb1b246098697194a00cc65186e3194e04b464f8191032a3b946568ca1196e1abc0348f930d0b11743428cb09dcb1b8c6538cad064a081a342c46108b232e465983b920110a0614086848c5718ac24a4ed59f3e)))) (q (q (q (ReplayFast.packedGroup 6 0x383c00480930d9a0c841958dd8818732b42328093030a06240bd8c9f196e328c77084e31bf2156472b85428003024465888570b0632b40488cb11c0202540318e0f0092329c14d84c50002136c64f4095812a327c2268091196201440198c1301261a7465c80c3196e114c22c8cb5196639d442b812b0c060392061c69d1972024465884d70183164c7c640958182024600480930186025404840c38012024c06c83211bb2036402480c281b305dc08c8cb50066304c0318049194e0a6c116813d008e32e41fb8caf04161ad437480d90d6632cc231910102ea16b42f940d98012024c262811501b105de00480930123036c7778090827b16140bb40918122115c22e8cb3027a32da048c119196a018c0248ca70536383c0488177808e32e209ec119196a119c0198c1307ee1c1c9608490809300cc609813d196a083409e8cb5009202cc0198c13115a05e209ec049056632a465682b71972018c0198c13027a32c42cb8e871e1e215c1de8cb30b5e05dc11f901922a60cb495f41779952383c0198c13194a08cc1c786b8827b01241598ca900d632b415b8cb9052e018c70780331826010c22f8181027a32cc88083b3086216b41ec92bd00821a6465286bd117104f60248cad056632a415b8cb900c6383c15c85af027a089411f838f24b504f602482b319520adc65c85af030205dc22f8cad0166018c70782b90066304c021813d0306329492d82cb0726186c0724183839201048389018830300cc0c08c1282ef012415b82b3195a0a5c05980a5009e018c0198c130b22084410c821502ee32cc0c081750bf644020bbccb908be32a403582b90066304c20285af0ba204f44bc83f7195e05dc652828d04da25320bbce0f0066304c0218009008207440fe81fb05fa09ac4c4838f06fa398209ec033046e304a024c04f00c600cc6098093009232d473a8cb302ee32c411b813c82ef012465a804f0126119405a80230b2e3c3a09ec049196a013c0318093080a04f465b846704ca02d46548047197216bc0bb84670066304c383849482ef011c6548e0f0c3618b416485cd194a08fc3f2413d809232d403180471972060c14f83af08ae01b470780331826010c00480930d2a1a6437a86e7027a0f9435f8321195a0e3c737413d853e383c03680331826010c34d870d1e761b14049818b017f0a7c2af8e8d07120b3430d85e3091e107c2044049809205da031ccab009200cc6098063017e18cc09e413b892604ec6fd418187ee32ba0bac431092503967638ca2817f067c65840639962018c0598207017e0394754819e81cb018c0728ca7071202cc05680a70066304c0498cad045e0a9c19292750d621b940c08cb9023232d475b8cb70cee06241c240e582ea19c40318207256a165465c817504d6018c103819f089a02cc05680a701263adc2318cb701ca32ca0bac063040e02cc0198c1305d618cc0ea40bf80c632c410380b3017e05d407482ea82eb00cc6098673050e0b1205fccb10066304c05f81d481d318bc33940bf80c6081c22680b3015a029c04980470c663adc2318cb905d632dc659826b01ca329c05f8ca5038232a42d7877281cb0ebc07283e50de61bdc74286e501d2396c928817481d3060c15580e881cb132407240bf84d6368c0e186ad1d0a02fc33982831951081e05980ad014e00cc6098093044a091c1208ca5194e060465c8da30d6a1bec1fc8cb51d6e118c65b8cb30efe3e64072c0e5193d060601982071825018e0198c1300c6329c0c08cb10413161465c8207808e07561fc8cb48303160c0c08cb50c6611946b581d389d212520c0c0331826160c1fd8caf076206041f740498066304c02492be833f046465a40638b0609040318ead1969018e2c1806302ef32c408cc03306f5018e1578118806b033c0304033869a06442628033196a1a5c0238ca51972136c78c92551d7232c46558243195e089c6534033832200cc651803502fa05dc65b8ca109c632c403184f6806b00d496341918012024c0904035806a030665880498012024c7c040358066328c0318cb300120fd4657804b006a47a422880490182024c1cd8e191b3e0484652822509aa495c7cf8ca883070624656418189b64afa08cc24103a622da068c8570b91011e0c08477008e3d3c068818b1825011e3138469092a124c6558e0f012615542af8cb719461a140be839b0322329c023822b0306160c0cf8119056a32b465483251bae0a8a08cc615023202d20cfc04b009a22a20c8ccab1c1e024c02782b70b2a226c132823f0c2a089434941839c1e024c70b81371952304c03982b5009602d20c0c62708d2035c0c88c13027b12542af818a8277124c2868494823313ac66640e9864218cc1209077195a0e2473740e58012024c77740d98242327a048c5852586001679e800507c900260488c130066328c00488a681870ca4653409180124afa034c6e307d90026048800919720ac465582b7194e08ac65682b519521e0c0488009197203946508cad056a32a41a7813b01b201a435640098122002465582ad055e32b46548ca701861ab40748583064a330a074c0c30d5a02440048cab055e329c65682ad195203a465883250f0103a604880b31d91030e0728ca1012200246558cad055a32a41a7813b01b201a6350813c8013024405980e901ce009c0128009194e) (ReplayFast.packedGroup 6 0x3c428b808d156e2ac41f18431155515662ab80f082db138c831415982b2143c0788557069e3a9406e816c82b305640788195024a2a6424d88f323da3eec81f891503bd14c629580f08a3711d430b411587ea118a078c0f10d062ae481c84eb09d22a3454c849b022a29bc28d8a7f078e44cc7d78721124e0d843898a5d0852101481745239bf643aa28dc08d156e37742ee89e515560f2c1f98e311562169c4b141df8cb23d6208ac4e9153213ac54686830a361db438e913314fe14347b281df02290e763b786ff0739146e0468ab709d22a642758a8d01e21a0c55c85230c46187c37e85e90e3a2ac489985a714fe258c28682bf0a35148e30f84678bd22ac42d3896300aa0e76233840283d707ac34741e9a47e0e9a08ad03919b9044e32b8aaa81e303c40ac400b822a044c00541df91e60dcc28d40f18a4629fc292850d0cb21a0c81c849b01e223cc07a84b50e3e124428d40f189361a0c55c865f08ee14342b08197011a2adc40c881d036229bc23c84851bd2279455583cb061629741bb839d03061bb437585ed0e861c746ed85810af612dc71f81e903be15a4078851f0015148e046847d156d146e6fd89e488cf0f2c555408d811a05662758a8c811b119c04686011562070453f83c709d22a6489983e30e421c042d4896300aa0ffa046d0390a3602342918159038229fc1e386592072146c0468523222623cc49380f51ef5148e0e08a7f0bb62aac87583c909d62a34152830b1d3d146e52e851b14de023629184eb11e62a3403380f5011a14962748a98811b126c28181c114fe0f1c47984671f42279403c86a50002065c04685608a47070453f84670362409c171847712c613a4275805515322a341e391330e421c04201451ba072070453f83610b462ac455584f78cae1594701901c89c7422c2bd44e1a18a2ac2248c3730f1505660ac8a8c88d714ac55c446789d2168c54c84eb151a126c28b8ab11c961ca438e90631555118e2b2858688c327941b2837314ba0204479445f8942435c73e403b87aa0f6c01d8dfe88bb079c2da44598afa1b4c1d5445788d218aa229d207083202d40a0c5390281074615f81d0889b105480784af021600fc01b88528863159483c922d1fd1108e2f2907b10fd102e2e785c9056a1862204cfcf0c3d0fce2f480d88543130415043e58abe379213cc279197a32fa1d7c0d303790eae17b83630629046618181191f750e4e7528682870f06e434f43858baa379a1c1c5370d050df629b84a71ec50dee39f8fe886bf079c3a186cf0c910d4654c8a6f14ba0ddc33e434f89b247b21a6c99f06822b7a196c3cb07922e9a195c4d924b90b362508415201e130a165c59524810b2629882c58c1e19fa159c6630e4e1d346c342ab8556235c1b088d485570dac1b2890a854b19647bd42a3992e108c64a4297998e3562136c26d052e269a150c03f20760f6a13cc077197a34d413c8d428537004c012810a8533027c85b4297878e2682141c10101f64032140c03f1dcd09b61e589a084cb24bc07a80f31515097e01d8ee684b3094488c4257a1421e2a11ec0e3212108ce17d88bd21c508b62ed90d8818f031c01b8088844f0c0409142159e220fba109d1c315a9084694c8a92841b11ec7b491ca841714b40a042098baa30b2103c02904c2099c15a90028403176c42a41d5804a00440fd41d18bd2405467d41c7822a146c26841c388fe187a0e0c5d91bb9067e2fe868083230f4c7fa418b84023c2208dc2fb06320cc40fa811b0055061e2ee8294830b0bec7848e4907420cbc01e8fa683070b041ce86ef0c4106060138015021105ee07a80f711d905e60bc80f501ee23d20bcc93101e62a3a0bbc17719ea04d46264177825204bc61d41758ca60cc209ec0af04390466197833107423ff48ea91ec81cb09041d040db8bb6177424940d98aca48c2061c0d7048902fe2f1861e812f094417c837f06ca0d4204ac3c5243d024e16b83a681230d9452b406b8bae09742e74069805615d412f8063882a3c0a024c1f5020e0c72023c5d50bba0202019c0cb010d00262ee91c6800f194419740058a0e112a001c6110c3211bc2e7400181b600040198c1304ae06440238cab0006329c0c884c5000a136465b4005853600cc609822d00021174002817d012d001600080b70066304c1048004800700040198c13000632c409b80968007024c004811f065a064400080a109c23c4403440018012024c0488cb1000e00042388cb7030e327c00181208003000c0008cb5012232c40198c1307f617da001c007012232c40248c9f030e000a024c091008f136c6584007800232d40198c1302f2024465883b1008e32a40398001196a0244658805100c6024c02483ed016a0fac65682b5000d012665680630092329c14d8e0f0066304c0218091196211ac6598471196e1a443628001196a11cc65c861d1f85011e0008cb5012a024465880630092329c14d8033182608b4707804300d6071c7408f9d0b061af439983fb195e0ec442b8f0b196632e42d7861d1cbe09642fa83771959000602380911962030c0008cb300da02fc06c8cac817f018c0248ca70536383c0008cb300da00cc6098043012a1a6c3868cb91e761b140488cb108ca08b4049858307da35ac1d484db193e04ac05f8ca281b302540318049194e0a6c0198c13045a)) (q (ReplayFast.packedGroup 6 0x15cc20d85d08b7f193c2df84fe8d7306341d18ea28d6b035c24a46b38ca6128c252911517fd1ac61e790a71f991abe2238ffb08811ab670f880b07f91a8e2b2901c80ef01dc67b46a18c123cba34ec48120a91a6e49480f314e11a66037828c8d2f4acc49980f3152103e6530891901f22cfa34ac68711f10eb61d684068d0f1a1c495837f11f51a1e1bb837512111a1634386848d271a4c4ce834514e11a4e1a3834312c91a4612090490519130e92c84c28d1f0b3c16c92ae875712e469383aa8d0f0d1c1a1895e8d0b29ac1a289968c9b136479381108c9347d45c8463b8bfa48ea316c6531da918ae829836306e2245a312c53f1ea1184e488861311d9185e92f84fe8c2724441b38a568c070dfc3b3460186c61a22298c3850a6117fe32f90be8bf7104495343c1831e3bda012c0250781115e06b84568bf3177471e45f784d649ca2f9c511232917c628192a28bd711bc45145ad8a0a3d12063c165018d16760118f888a4b19643264523894e481a233c5d30bfd1186334909a878300448ee426f8cd609ba1ccc30d129d0e360088e4285770ec41dd84c2841b00f4722415987ca157c7fa84ec82630aec2f586208227389c6e6408d8262044c493808d08c205642cd8ab682b304c4537811306c22974493808d154614c453f847f02b22a342898aab0792332c23384050c460e64106415982b202340988113124e29bc1b08a5d0a6229fc1e38aa322462a646c48aab080a44bc6d34159826229bc089836114ba249c0468aa315720e3454684810a12051c2918a7f07820f1c7af8a991eb6129c28b815921aa16b2291c08d026229bc089836114ba14c4493438d811a2a8c24081131572148c0468aa3026229bc2a4873b0e6a1a2c6ed8623071a19f42f84523826229bc1b08a5d124e145c81243518a461542089c08d15460d4453f847b0225068628c8e0c82270d4453f8113151a068432c808d154604c485d8a6e83430f1c0468aa3026229bc321903f225612cc202871d0e6e1fbc2a88517034240bc479411386a229fc0468aa3026229bc2928ab708fe123c08981a5181216740dc411386a229fc0468aa3026229bc08991408be3139c54c45c38bb63c4a2cecaab08f6195c1e48787041a40fc2028cca86a302341a88531207e2aac32b8aa3026229bc2ce9179156d16761a8859d151a1764789459d95560f2c04683510a6240fc2ccc6570ef63ebc3a386470af514c66f4808086a3149455b813114de023455188f3034212042a8873b0d16141c6fd83508a4b04c453783470a61148e7be873a826304c454c85251572023455185190a45149640d881f242d138628b868288cf0f240468aa308fe1db43ba870510b21cf43a88a8d0a921014250923c873b1a2424087371f56456c2a441e985c243f2098c39d11e607a42738a8d0262170c5554131811a2a8c2708ab70902145423386fd0e6e100c2a881310ce61494023903f0549119e42c8aaa83d307a42338a7f011a2a8c2708ab708fe145c2a4873b0d16070c265c5e10d01119e53f808d1546138455b847f03d2145c0ac85490c761cdc3a1859c83d329fc0468aa309c22adc23f839d11e6474c20284e7151a0f1c3a8820d0e2a065c3ba81e8873b0e741c18ab8873b138455b839d011a2a8c2cc873909021bfc23384ca873b023455184e1156e166439b873b0d16070c53f86690a0e14941ce4599811a2a8c0ce84e1212e2ada270caab09c214c62d4896289c3206c40f84e11532485c29844e1811a2a8c27088f3033a195c2cc881b103e485c81c909f157117b62ec8e3c8b8f11ec2b444e1811a2a8c27085170b8e2a6428c8ab90ff6189433f45c789c2145c2cc85a912c61a0c81c87fb0bb62aac4f281e31c0a170e1e584ca8b5b1984525459da03a2aaa270c3a30b3202340cb904b010240fc04684e11545166e2ed87fa8b3302342308599045a2a322cccaab011a11842ed83cb0b462ac42b2857b0e921c8c25c80f50ff623ca2b4d01d0792459a2acc5e9081114960468dfb08c10d466e989e482b302340ac8aa31572148c1a885591c7e1e7439e854b011a2a8c29185248ab329bc1c88569011a152c5514351956e02345518ab909020d42270c44515550d4653784c5011a2a8c0d2833f068e153c52589630e6a376c8a484e106a1148e29185588b1b16342a44559956e023455184810ab2163639d868b0aeb43343114559811a2a8c2a781970ab1148e2ba808d15462ae40ac85d90a4641b486c8a8c8aeb02345518a7f0fde15a639e85228ab3023455181a5074629ba291c7490b4616a45558ab112c6159467d901d13ca29fc2ed8e3c82b3056454c85a91556258c2918531811a40e4273904b151a279423083cb234114960d28a6e82b32aac54c81590997139c546446b878a459a0edc21703b5056655b808d1b4e2a8a078c48124f1023623589630a46023407884e90aae13ac0ac80670d3e3c641d3439da4522aaa046c531011a2adc23589630ab213ac546805509960e740f48523868e29ba265c08d156e143c23e8a7f09961ca42918f6514dd148e2758a8d0cb240e41c485230d11132e0468ab708fa29fc55c84e91532197c2758a8d093603c428b84cb099a0fd42928e3f1eca29bc1bb8a5d1bce1774185452589d22a642758a8d09361e5c38e8129096d125e2f4849688d71494078846b0b4e) (ReplayFast.packedGroup 6 0x646138421084e3092299c5330d0520d629f82c490630bbc1464829882a332a35fc29b0639003600686be8d8700343614823801a4862257c00d095d114600684508de7003437946e5801a1b92106c00d04191ace00686b28d1f00343474453801a114a08dc00d023508f6006823c903f0034806481d801a465a141c00d050508ce00682329037003473a4819801a463a403c00d223d1fce006926c8fdf00349134523801a148a3f2c00d23d11f5e00691f68f9f00348eb47c7801a47423e0c00d22291676006859c8f5b00347c747a5801a3ce23c1c00d1c5902d600680b4805700340154773801a37523b3cd1b1a421324678476385fa0cc23a8d1ed06610c2e6fd838506151cce11b8c748e630f3c7ba87370eda1f02370d2710d0109ee13d8d068b8317740428292898f1a2c808862084f709ec3a54327801a485a151c56d0c121742034c3d107a601a2138c5051f0908160a38ccb0ff617041ad403b807638820a6c14706b5052e006845120fa00aa034c00d07b249140a58068819302ac32a40ad86860232055c00d1da102a60068f60813700340f691150ae612ba028d1eb10b5013e8a381c2809b15448a38dd28097141c767401d801a04048ec401b81ba048200cc2a31845003600680ab0036012c00c831f09d63d9477940198096006400684eb021e0c9c006804b003213ac08780ab003a06c42af87a507b61f1a025c04b00360c6410285171c121eb418f84ed020a0532025c0ad0136007400c800d009616a424a86e109ce043c1ed87828097081428b87670dc1006e00d804f009613a441a83410fae13ac45787ce8097032400d804f0096081428b84ed00a20134138404b898e02a404d804d0096139c3f2883506821fcc3eb81b70b52041444f8437890205da138c4a709c9032600d804f019213a4273800d0032043c45780ad01361dcc24a87828193208c403404f9aea09c402780c90e65013e6ba8205009e1b8200dc731003602a404d84eb0fca10dc7208105036e1fca21bc01b09d6081428b8731029a144c3868673086e476a0a6c2050a2e02a400c814c8e6309c400dc01b098a13b200dc763115e1f3c056809b001a006c0fd813b0e621d440558019001a06c408581290f8d1f3e0558247074e1f3c2af87838f8e04a43a840c981560034889850f03623a0c7a38c9901911cce457800d0032043c056809b00361e943e387ef0f061ccc09d81fe90070fdc6d548018ad6419a3f9c32709821cc6398805100963f7c3a883f507f64aa23f7c0a90136157c0db47e598f63bd490047e38baa37723a8c051009a012c7f68e250ea235720a6c14d11311f3e0558019001a3a0c085404f8a2e013a3e3c05100961f8c6918d1f07ee30ea3e0d02b22b6070a3d6c051009a3f623cecf8501011e262eb85ca8f07003400d81fc8f030fdc6c5477f82ce13c23b9c2050a2e1b842d48767809e1f023b1c5a90156003400d81fb1f421574278475187f6312a0b6c3cb0aca05b2399c2e301551c562828f708a9f06942a74187810a061a027c051009e013470984e48e1b04148f0927a8e1719647ea40ab9fae02aa37cc5650936198c1e58e6a82b315941f1857b06aa3fa2055c1590b52169c05588430e1613a4275883507c61be2385c0ad0152026c24a88911fc91be641e8051009a012c00e800d07b620c41e58c93025e355a055c33f015509c627584e70dc10566055833f0f8d02ae0558801111621bc0558801015a013c026801d00320034709827109d213ac087886507b603dc19387e302b22142138c051009a1b848a18204815702ac3e78d75068220a20ddc22b18d502ae38587150e1a1be404d80ab03e20bb43f9886f015a0144025801d001a398c0dd87310796219408287ad010e1ccc3a8812f18be316460b83f504e23f7c62b84951fe21754131475180a201340258c3f07ee34c2399c19d09d6131a398c04d00961c1e6978c490db704b462e41bb803a1c2c38a8e630e1a21bc0f887f30152026c74681b50db606ec08284430896219420285d510ee0c2c383875a8e2b1c2c38686f910f221bc0ee80a9013639041938ced109206d42ab8e491bce20a42ea868310ee21ec330837f23051c2e37c80ab0136013c025824d05da1b1437c809b01560bb438685dd0e151c3643786f910f202b404d8051009a012c00e800d10c2124c1ec83c908fa3f44712470b9dea337a383c25110911bee2818f848df31be4274886900a2012c00e800d09d6168c2d4886507b621bc43987cf00aa0f2c1f18c928df30144027804d040a145c2d487cf068220a46ba8e1309ca1b8237bc8db13c20dcc47746f591be0dc44f346f3a21e485a377c0411e391bb62e485cf056a49a2375cfa920451ba619586828bcf44ec31041e18bce11e430f415783c243920aac15719ad05460a8815502a634420a8c00102a23382361c07120ad055e628815702a23322066c0cd074d09ee361827a8dcf0d8c500407980f20002372d15324150e6e1c8839b1a9112be32a8451895e12b40154297998e0a5c66284271abd113e2288455089e3722371d07701661ad2369c3c922bd1b3e5ee8bd70a322faa366caad06862e3a365c555091d1b26097812918691b1e6778135188d1b160f8831e8d7f01cc816469597460f2c5d646878d2a1a1c48c46bd86c623521ccc39912ce078c0f289e88d77))) (q (q (ReplayFast.packedGroup 6 0xf2c8b09062901711f44054cb5807e398c013810a996738448434cb191060f0a657c4bb0ca930b6616831e995b19643bd8747079615ec3238fae995712046f84c9388fa324a654c5650d61202e1e380f50806202c25c4c93878e0f8c356491d8e861d6443f9151234917062508c93076613fa156c1870b820ab476a45378a6e24742088ca7828a00aa4d0c9a112a90e3e1c78620856f0adc3404ca580e601bc1494b318a0e14da565cf231661229e5658361114d328e1e287149943026405282ec993f17947f343df85e60f7a64cc66b0ace39aa565cacb142932560c8831a992712848ef8898966f020459b4c278a063e82519cc270635025604a8f4c857b0af45194a13857e284a31cd2510c7131ee61587e5001131767a681050dde1c325f0c05523912cf6867911d03c6276a59dc0f5214d0a7614e904296472f9c5f08fe117d128465e386a31749249e493810a941f28445b88b6d04b22c8a502c481017d27fe1b0836b13fd24d6507836516411d965148dd116751b062408baa85b7176c16d80ec8b6f0f142db428f8d822cf2076c28f052a373c92340e78246049407380ec833724d40cd904d170104562f18115017d0646329819086af140c1ab42e58bb20b92359c65b0ec90c2e28a830a86bf0dbc1af45fb86ca28122f9c7f10d6516fe33885be894719ac04643c18a0e17ea06ac0d5078100960138024808b128c2f9400b808a002a12bc65704ad1136283844c88a7129c22942cd8a0e0b3262bc24125411b6611486d8900f443c40348018cc620022dbc5c10b6e3c9249ac923034a24d2628c19d15ad0e361c68332985b00fc77947a9a486488409140898d8a041c90d82d70f520222596ca1306e6247a504ca0914360d945964a0986d60d84504490d921a2c841b3891a921b0db41b0890c80ff177403f928a8c5b00dc01886910499022616b86c503e23d34083862d0d2239c404442698ca230b43e740838bba07c4362922305fe31247798083052a09a41494c498b82061c134c2cf04d11ea60f88e79209218b691181f1049a3a6c02d87a9013e18b2236c6510ca60f0c84285a0821b22f420e80b1021a11b2307c60f10452b861e58ae0893f15c424f4095812a1c3204bc09715ed30b61f485a0984f194c2f98190984b10fc7964c2390f61f0418f4c17890201320c8c2ff10f606443e74c138bca1ee2252c653094a128c054498b92ca0d8c4c54bffa2220dbc1b489428dcf1b9c4ee836514a51b9e1b786e696570da41b18b2a91f323e487490e097e342b44ee836b14c92ca68939180926302044988a5f06ca279a4ecc9d9212a29c24ecc36106d2297a48cc91916520d8c535451ba426146c87648e38102282a04bcbcd17a228b404b8b3c91a32764468836511c52fbe478837313c52fb60ce8550975b17945f24ba3a1120dc41b4892485eb0bd45664b53a08a40f20a4c14909fd281e69b8b5291e723cc1b58361140d280e336866b1311245e50189169497292c463836b117d23765d188dd06d624925d1c36d06e628625c8cb9106e20dbc45f4b9191820dcc49e4b31821a0c6a565c365164d1c3e8f2870e95732ae41b2836313ad2ae64f5836f14752ade55581f303da17da558c141094e46ac8764aab86320c7c08087ce8bef1f3c00e831a8a5b3de42fb91f913b50d5e0d5852c84c70bf4704826306ad2a8e18c831b1533075459846bf85fe1afa4ecc37306ce27624a6c6690cd62c724a0c9411299224628b8890951b177477a4a7f94fe0dac1b489e694ff28741b78a7094df064c2a14a5d8f9e127e43d831a81d7127c28284f909fe22b429c80ea941729741b0836b1415297650e8365165d253e336866b16a91bd637a894f06e623d2525c37306da250a50bc5030c2d28161b9836f11c5280e1b0836b140928061e38bae8d1b1a345a749e9839208724f2d1b3021526861b1897e866f1d5c19b868092c719b43358b2c866f0adc19b45378a6e3ca24a7c30d06de1bd24a6c9e306ca0dcc52d808111e125061b7836306e2281c04088dc926719a43358bec92630dbc1b186f50102282a497c0af013a0baa296c52d0ac124ae3368b3e891b3e941d04489891a122405a49279c5246ca48cc36106d2296248bca1706ca2ca2488c36b06c20da45038f5714b523e61b490e091e728641b28b2a91db422c2bf489f8722152a155c2ab113e0d9c1b989fc91bf00a400a81fa91b747b419a446d913211b445e4141894e05020ecc1d90b9922c6458836f06c6250246ac1a7074522f625085051173185c06f84fe916f129c29c91b69163254c1b2893c915f02748ae48ad89421952454c36114a5229e1b58a028b3b00542ce487b820e21ea451c3030ea20d6212fc44104be111a44fc36d0555226e76582e2912310142d64877894221da445c669213d21ee07f802a83bf126c0ef48798a5213e42f89027082e10648514877a1ae3972439c36d06e229aa437c7c11e11207632684e4895312a440e476385fa0c640f983591c82183606f810a898f1794263460b8c16183405a434f8d061d8c1a7842c90d33c443c848658a7a1a0a172c2e51c751e762e185130f392186079845890ab0b8416980b48eaf45cc34045b38e821d5c2d94851859e0b6405a48498b2a0cba421c18d024905360d681a7001a053241ecc1d025e09e2210c0ab0ba10a5e14b812f0033) (ReplayFast.packedGroup 6 0x14043e7860f083611b228dc0890b56374c2738aa30ca220742d0441d9bb20ac604486b9083a16ac18c865109ce1afc6ac83a1063e139c7798037001e0c641808653056220743078d0d0a361fbc2eb82930a7217ac63c481d9dfa034c1d1441d89ce0c7c7798015001e0c6432886530d7e38242d383a105a60b8416b826119be343405a881d083a14e463cc4e523d6140240ec0030ce214e440e4c7198e208a463c46b98112139c35c8d1d85f606fc19846b9811216a42d184e707420b7c5518c830ca60c0468686b9002a237c7f14d0d9c220e8a35cc2d505be1e0c1f686b907461eb42724cff9da6488408f4cf789823872157c2af02fd0bae05980a105d533062c78cc099e301046ea40cd99e203341fb83fb1b8533c66df8c8b07f236f266dc56d0951054e60f8c1507ee33440008cdb02a633fa254d06b095200aa416c82d1a3e0fdc6914ced87f60fe46d847d38fa630ea212c4251a4a347266dcd0d07ee343a4d4ccdb08f612044d44cdb938e11f44d24c959d961b0a646c7f10b7733b4386408981123d9404484ed1e9a376428986731e9a317414383a087bb1fc40828c9485c7144c28a83d481d303a4741427191660f62066cc8d07ea323a044c2e3011233c467082e101990226171808904e20f72252cd1100ea0ecc52e4421a4ca10821eeccdb1a2216ec1718089251e49641ee84a51cfe1f9492c84c1097a390430b4cdb8b76022417185a719b63c2418c8e09063e1eac329865105fe041c25f8a5d07423cfc8f784f11533380454c4cdb85c6022494785bb0b4e07c40f981ed048e37ac6418773074e1ea452e857309d6123c708865507e20c5c419cc4b19ee04a43e981768b7702241718833063e16ec25f8f848b7720cc04482e3063e041c18c82ff0ca238247848cdb09d6130425f8f3f0ce616ac6418a5d0b7638042c985d104c236a41d145bb8ca2194c1e185bb0b4120ce171808904e2380c70682e3011216ac6e9856d09d6237c419906107460e840698efc9c1b0b8c0448e0b8bae4362701c2e3011237ae72484bf1e7e061266dccdb0741349e1948c4b9c4a349c6254c8398d20f5a044cc831bd602226ffc29712d937ae171831f097e19cc6f2c62f07411b6e7f78de50db5022664182e3063e022425f86730bbe320c1718e0906320bfc18f810701123c241eb83c114b937960968c4b9fd6312a641cc830b52022422f82e29907376464185aa9a83026405282ea9907022417185a708bd124e401822b1a82320c6da83f5190102261718089209616ac1d0849306320bfc78482e30112396c168831f020e194482584c11bca01d47008a5d0b42183c2364de589260b8c18f8e09117937766a08d6a9baf36a41cf481ba09616aa249c3a105c60a1c86c42b587aa0f6c1d985d52006009c2b985cf056a124a171c2e30741124e130810b1c810b8e17182e109260c647048653060213b41d1855d1d8a326a249c24705c5108624984691036029c2104a999f1a1742278c41b07850b8e6ee8a990d7e375c17185d309e20e9c18c8e090c5247bc6f24a99953237766ee8dd69533375c17185d309e20e9c3148a991c820c6c7c58de58ca2172a6ebcdd70d7e3c2417183191c120c7c27686511de6003c2d583a30aba06cc0d58f3f0c16356470083a123de17426acc5a11cb60e82001c0030b952b865708ae69a870ad4130489b8b96173403a80aa8d8739ec18f42e385c6226c276855d0356155c3618318913735641d3862f1a850b8e6ac82e311363a62171c2e31ab2377627685a90aba06ac2ab8fa115461b0e3298f2309f5001670886c3000a363620e850085c70b8c6c6869e85c73564171831709e22a8a219c4332409359e7888dea98ef0ca41928d4f188e08bc1364803900631da6accd671ab2376612383a09ab316ac6ac8dd7063e3bcc00a83190ca23c2427683a3074206cc66d8ddc9ab3375c18f8ef3006e0c643298e090d7e13b490a86711ab20e8a6ebcdd71bb2374c2768aa30b56194417f81fb002a0e8c1d081b31bbb0bac77e80b320c13766724818b053607ea6ebc4ed07460e842ae8ef89bab464c1ed4dd384760e826e8c04107aa0f6c6ef91929b93009c00a810a9b5b3bcc18f4da9813e02bc0db4da38bc618826c6c7a905f606fa6c4c4650d69361e06981b7015e0baa6bac237046a08bc6c64d6b98de31c41fa8c6c9acf0c64329831f1c1213b41d18d5f8aba35662ab8f1f09f531de63b8c789a9349f40854d43980213b263bcc7507ea31da21ec43d01893506117880390060fec1fc8da89007200c6d64d3799020fd46414d358632194c27d4d2f825a0ca462a4c21825e349c7124c1b8bbe300236dc6db1c49306660c8c1b0db23082693c3fb1a813486085830101c638ba64dcc9b09f5346e09a812f24c5344601f8041063d33de09a812f24c605da658ccb10a0133d62408cc281af035c78d4cf19bee016c083831e881317942044ced898232561e88c9499c33a5474c831e906702cc0508e111065336e11d8e5b0632336c18f4caf98d20bf4720849f195d337e1d186830742034c762456f8ca20f0a24fc6510ade127a66ec8751f1a19fa66bc55d0ce5332e23e8568999303d46634b39967209445134cc78796429c4444cc58cbe42f2661d1570c4532fe32b8d66837f0c6418d803d037d32f6158861499732f1c7458bce996f)) (q (ReplayFast.packedGroup 6 0x194c32882fd0032033c0718ef3185a005401b8293052a0b6400281b909da03ac06885a705b6091478784e485b7110c42b842681a3123c21385a72012034215ac2b5026e04b462342b59a5a04bc62d40eb800a11347368ebd09da136c0dc85a71b9e033440186490d0e0c940758fef1ada0f2457040eb87223142067c1f10b4a0b6a00cc05d1d36033c04f801881c7000c36285d7189d000e075800303e60ad420e831b0216038c06f9244883b0bf43e7820708390ad62d4800303e603ac0f682b509da119c2ac87cf00560c6c66d80df000a0924276848f0372109c44188572555174632b8e888b970fb47858857016607622acc00503e6009c0858249070d119e27681bf09b619443e7841b23fd05262e984670b9103ae00181ed03e629743b980eb0a46390401385730ee6141420d81490296150c23884750786400c67b4523804e141420d861681d7000c0f681f314ba15cc3b980eb05fa1952176c0af013a0bb228dd1eb06b103ae52e8573083603aa237ca5d004e47ac782889881c3054c34380cc800716a423784ed08de30b418f8ef3006200540028e0906320bfc32880e10372000c04e80a1023e11342d383ed091e109a001c1b9089a000c24785a7022202cc1f6842682230bb49494003823e47ac78280af022209841768671049a000c2ca85ca88df0c6418f8e0905fe11bc43d44d79aee360c30e8d80891b0fc48f18a9888df106c45e441d8ca20a1c3e7440d8782141c680802a86a319742ac432d98fa1b92146c5731136381c30c428788263c0a0e6c5730ba1069e2f18bac8317448427d418588323caa09dc66d16a1031620683c28113126c868405d9bee016c018831e80330a3414a85d71da9001600c800500ba32541d34019800a0c7c73d83a7000a1e3c18f4005800a00647248089018a1dfc7d0408980320224002913505f6062c0628f571dce061403a8099014e3c9409d85ab0f7a0bec03a806f065e16446dd91d509320a5c442887d21a622020c2c01905f6022400280c51eae123413985aa82d7475419940c5830a006604484e9039a412c0e680050112139c6f4848f07aa069c039806f00ea026405180a5014e1eac63487b51f621fcc00c80c5051a146c8858317198100660448005039a37a424784e707aa069c7d8816b032e1eac04c80a3014e02943f9806f07120c3415c841d03ba0a1c3fc835100320f84196883f114a22d424087b68033026405180a7014a1fcc03a806f07aa200c6108c77003220ba20ec3d5083905ae0e681a70f5631a43da8089000a37a47d8806f00e601c427383d5091e05ac9408293062e330421341a7800a022427381cd1bd20f542468f4b0052009c00a85ab103e0fa46ac91ff08de0e8c0d387ef0741123655581ef03ea17da1fec48115d50cb619685811c4e183a0e6c1cd07410d4e3a48703051f04d41ff42698d720f2c5788bb9176e2ef43329182839b0734002823b8c5e1fea0e6c269000a022411d831b0202091c0fd84a7039908ee134828f1906148c1238285062e1bbc17f81fb0072110c11d865105fa17ac1f088df1f16077415c808909ae136c804867f0ba20e8c0cb83510c1e1bf438187430eea1604346904f0aa50a3e134823b0ca20bf418b8c830a46091c14286ef05fe07ec01c85eb080a0f8446f8f8b05e6077415c80050112402426b84db0a123bc491d86730222065c09c83530baa0a3c1fe85530db620521fec5810e821d2474787030e460ff41ff881d09021da442d875b109e12341288a36891b12344c2485b80aa271240ec097026a12e2147c28f0aa610dc40acb05168e2f6c51a881517bd154e51c855316210a3e1e58769086e2f34147827b14591da659b8a2504f62ee21a9c3510c1e1bf438187430dba1dd42c08353209e28e45f58b110ed22d3a1a9cb05168e28d45ef837f06ca0d4a307c3fd07fe01544d44351865a183c3d6848106a11eb65008bc28c1f2ed41e38baa865b0cb421b860e8bd700142d585a11dfa06b47784523800a02243868c5d1a220f741ec83b305a60b842914269800a0c7c134862f0ff109a600283190ca60c7c0808c83011217ac15785ab103a09a22f5c0050112320c55582d305c217ac1dc85228db712047e946b997ba0f2c5dd468d88860a5c5d5460f87920f2c5cf45eb800a0c640448c83063e0b8416986530746069c76980b50a6a13922a9cbeb17861a345f3453996222c6c6638af6800b00142748088884f308436d4005800a17b404484e7000a109c6718507125a16ac3b1864d10b60e8c6d487ad0741109e00285f9084d12361a08ac4884f169c16883a08563165c126428585d61ad2002c089000a3c24724818b05f6139c4f281bf0666164424640058d720ac421385390b56022426b84d309ce123c66083e90b260f5417e83a31b520e841428f8b05a2034c9488287000914e635c82b11bb2109e04484e7063e3bcc00a8d0d07da169c2cb8089063e139c7798037185a0e24186841d891e109c29c80550682306420e8c8b18ea1b64636453998e208d41178d8e884f123c13689a91b7e367436c8daa883b109c57042d19b0e0e8a158c6b90562107416883a08a37200c6258493065237fa236c2fd1c8200f416ec10b01be0d62168cdd30112139c28d82d105ba0a1c0fa83d50b56129c23684e50aa60e8a236c4a723d63ec426c81bf04d2) (ReplayFast.packedGroup 6 0x15e001870d077e0594014808b20060fa410385a716ae00140718057034f245c2a988150ef61a2434587970902187c0d38b8d16462c3a02bc00301160594801802907d2169c38683bf16ae001402b8dc102570984656826880af07341dd8003030e169c02b809790ea46ba02bc3bf039a022c0b280030b4e0f9c801870d00520fa400283cb04d2015c0ee80971a0e098a02bc187000a015c6f78e9b0885015e013802900ae0a4c648811f210e35540958d8284d30b6c5e49072839b00141df802708160b7418c8249019a3af4746811f0569025e3a1876d0e823a3c1e58269012e098c50281cc881710440b243bf800600a40b2808b20060fa42d3800508160f141df440b800a000c04581652006192401483e90b4e1c3408883cb077d0fa60f88c48877f192432b8a0716ae283444a8747077a195c3bd826f14110ef65ab88e30ef5059600181650776061c2d38883235d0b8e645812f1a9d09865058a090bc623ca0e6caf504c61d945b64165839a000c0b282e307aa041436291a282cb059416e922304c10b76329856e850f177c3fd416580060ecc38683bf039a09840f886c5003213b424783b3082e05042848e6d0d1e09343488165084d09860e685df0ff6000a0e6c015004e008c014808b0ae6106c2e481cd0ce2175c13080af016612b40a583c30a86139c1ea41738b0238143a48a0b114e0bb439e847f0a99022e002800302e6061c0458515220e2adc1d8828722060eec30883e905b9022e001800501160ede2068ab6811716a40b980290b3e000c1db83bd002a061c23980050b4e028430c8df3081602bc33885d7011601740de8f11086a09320c3c07507722ada0b9c00302e6440c21c81730006061c1dbc5a70c21061e1438d1107ba0f6c0148027076e02a40f88c7b08ae061a143c5d50a2a48447928ab70ae6081c143443982e6000c03a8411156d05ce2d4817285bb14248d784ff08ea29ba146c6490222281c109849b0aca23b425b417385ba000c2d3861102e6488c0f8844d1e9a0f520b9c5a701420b740018005051a0f541718fa3020a17cc273843902e50a362d382dd051a000a050c09f0142186221ccceb1f3646ba146c6110e1a13b42268319063607b40f980fb051a31f421c8ab6851b184405585c50b720294146444d8ca619441e18c7d156d05262b98148886b0c5c0b9440d8a12441a071c65701c5084e1098b4485db27fc49a42dd800601d455b85a90b4e106c308421384260dfc8e18b2485b72f445e58bce856319a470a42979a4e200a149cc911b820fec6e3426399722f320dac6570f16458c702871107962842088d2ad237a0ddc1bc8ac081c719646068b391781038632886531c0232c41f740c5883612b41e140a98baa3c0c6a185c8811f360409b8c8e810738cc2918c2280af02bc04e81108007000c02e8057018a09246d6400381060bf47208e0903e6000c27582dc810700140478099014606d4041408f818a000c04792230d8a194c6af86c503e23bcc00a8c2d2446194c067800309d2169c92183ef1bbe109c2aa855b24ca038a047c003011e155c2ae80a90636194c1808c9a8163063467f40a9811e031400185a70aba155c2d4800505360a641118df5049a07cc6a4408f8006023c18d830109d2048c34f408f818a32d42d4800301c2143476785a709d2490c06280b10aaa0a6c1339243000a34840088015006e07cc054808f0ca60bb4071cacb09f503862d480031836000c2d384e92486031414d80030a0602c42aa926524fa052c565801509f6194c05440c589d6000a058c42711061582047c2b5010f20f45064003800a06e4001809900ba020e00b8fb10d3d000e04386c503e2023c7798037002a488c32982fd0032033c0018083091e30b40028b570372169c058842707c2215c15a82970c92281c4868657195a159434492ad174e1d3c7f440b1a3d60cac73680b11b19023e04386c524460bfc43d81f10ca60bf400c8005060206e426084bf09ce048c04786c50982139c91182fd000a06e4180812301c5023e91181f10ca60bf400c80cf0ca2123c06285dd052603b2043c0870ec6021c131831f063609240f9830103da10342d484ed000a0f540478387091e00140dc91eb09b60382131c08704c600c41248ef284c7021c001826303e6042c4f285a71c51098e00285a904c60a6c27681b9063230b47798653002a00dc21a82db089a13947878d89056111360618245049a027c7ee42db8b4e0b6a21ac5a9055606e42478427213a2d5c15a82970c9228342d38cad140e2e9c1378ba484c70a6c00281bf1cda0c5c057809d0b4e0442043c5a9010d03466a9812d1b01021e00180d11c12390413181ed03e621ec04f80b3010e12542608435082203aa21ac44301d7177c86c40d181a2092407542d999ca22f2075c0d103da07cc00281b908de1a7c0688317000a07b40f9846f0ee6000c0ee82ab16ae06e407582b50c92281c14ac5650ba103ae24f865481a30c6418f84bf01a20174329809d1e460274273818a81a30c6417f884d1846001418f831901a212fc26082ff037203ac12682930446139c04f80b3092a0fc421342938632194432982b10786109c21a848e81d7001432980d10982194407580c5891e362406286b481d713040dc80e3884e0ee445e40d1897e193492140038006488c0f886c50bae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c704402f806204340418019005e000a018c0c30062049e041823f037d030e01882d88107139c0864031821a139c09380311eae0bec04181f3047e0e3408540839e1200c608684e7024e0a6c00c8031062e020a018c10d09ce049c1468dc90172001427481b9003200c42ee80ed0d02092c22b9009084d00c608684e7024e0a6c2d480310526249a018c10d09ce049c14d8223051a372405c800509d206e42d480190baa172c6d68031049a1a0c0618426824f001408684e903720c7c124868309b21a7a086c173021a000c8b885a902561d5a086c173000600640868c8d024d0436086817385f60984197410d821a13b438b8002821b04ac00c85111c6605cc25d819103da0c5c08641919c66006418c83c1032105ce519801882e336d40a4cced1a6d04ae00c87e3251e13b207fc3cb22dd00be1be82fd18d2006413a802f0f8233a4598402f85fa3dbc35f8dc9005d033e28a845108223cdc8d791b902c647cc7e3409ba30a1e2a041c37d078200be2538f148033006417e916b01050066041801900063d5c01780ce803300bc07f8f5703e2488c04d865305fe0064111824d059e1d5a07fc02f0106033e2d48286805f020c002802f019e03fc00182fb1c923c2408080fb03da0cb420680aa81ff0e0c01740cf8106143c07f80031c923c2408080fb034d026e7ab80ce805f026c01784ec8137020c07f800305f63924784810101f607ac04d40ff8256020a017c083000a44d47a681050e1a17cc289800303da07c40f984a504f20f640a4802f0e2e16b436586ed0a2e098c35d85e1226a144c082870d02e2224c1e28f4d03ba03fc04a87430eda05cc5058fe705d905ce6b0817281ff03fc062417382e633f433686fd0e6e152c5a08b49166647045a540ff81fe2d3c5888375171d03fe0bb80eb88fa1b02041c0831c120bf41ac81f31c8218340418e0903e607b417e92231c8203fc2d480ea81ff0bf463480ff0ee60322086c8b9214a1952041c08300060bec1bc82b7021a0b6c0f9892686f3020c001837907620e6c16c43b180061284719852301fe21ba1d4c65f0cba2f4a02bc3e300ad06fe00182fb037e0cca1cdc2fb037e08fc199437981060ada16dc08305b33c2400142b79c92000a149c03104460934341853f197a1a02146c0dd0725020e1c180828417082c01542798c9e15cc7de4083810609e417d8717051a13b4086c2d902190a3672482798106001413c85a90e2e06e427680170942043428288bd005243046728223062e19cc2ef8019049a214465e853d0cfd09e6041871709da141438a886524c21702041c083024d041e134869e8107041c18082ff0ca6020a083c107024f1c5c276410784f203fc083812684f31284291831d0e2a07cc1ec4275895638ba000ccd124de0002111c2b7044509a62ab868284cf378c34042638b7a1a02130c23f1e11084e46d835882930f6492c87e50291082e22884f0840f13bc33f41eb814631f40909208839b48bc21540e18cd219b43218b3501c22cfa0e2c74d0f09049e7198126834f0bec04d80a31ac5061e6b4853682cb15942c4414b941e2dba095c50f0a563ecc8d58ab7005200540a54127815622b2088cfef1ada0fec3c040e39d861882070c3cf211a3f3206dc36b0ee1034610580b48173130465a40b78cd232b2058c8570b9600a40a44097812e30d409b8d0a812f04d40998c5a8117022c099812d19dd022e68581291a5901ee2758cb480bb157c15a402d805a0dfc1bc8b20805b2afc1bb8ad0804f426422440038b52009c17e916b0005009e001802d0a1e009c55b910b01de0084007806f0fae1fc4053809900f62d5c00285a707da0174274911307b602c404580db0199022e2ef855f106d009e03d85a7005a000c27484ad1802025c01386c50636177c20891af05ba155c6124027800a169c03d8b57005a13a40778003020a02c425680270416049c014808b244607c41f483d5003202da04bc187012d02de15a81610abe0384066408b800a169c03d8b57005a13a460080ef000604140588027095a082c09383a9002a00a4308850f0a8a099c2ef841f082217c47df83f102c6058415a824b1bda092402e80b701a2113c04580b91afe101c3788719090e04b426b40b99aa2351469682790b5e0e6c50d408b8116360a058c0b107be02e2062c6c90d8d02e60888649140e084c32c86f8811704b409b8d5519223a6c045407b8b4e00b4001911300f62adc03885bf18f901ee001807b063604140168319222617541ea84e903da488c2d38573091a0312058c1110c920f2c146408ba3d602c40b7407b80f6000c2d3865118fa2adc00a82ff005a022c0f8841d083613ac24683d50899022e03d80030b4e194463e8ab7002a0bfc0168f4d24a6107424683d50836113203dc0030ca600b4287920f1e42149c55b83b9156100b6001802d18d20bf455b92230102051c28484ad083613fa016c003000a0edc2d4802c805f00bc6fe40578aca161c1aa857c805b059400180290116400c1f482070b4e2d5c00283bf00ae0f7407181a701160594801800300520fa402b85a707ba0efc002802d16ae04aa016c3c5200600a41f48005040e36bc01681dd0b021d0c3b68747049232441d88dc501c60fe430f83bc805b107c0a7830d044a36640e28de7087e10ec6738dc7017200b403d827503d5) (ReplayFast.packedGroup 6 0x420444a8c0f0e920a84381828f17ed040e47a83431251032e065868281b3225406c87490bc21cf4896867e8197388442980cb048902ae38a810301fa02ac10540318b5200c427484c50006169c27384310b3e0a9e1e585a50aca22543a087491bb61d34381873d0826156432e85e907e6154c82c90790b1211e4242886d10d60624153852088271204209459f853a15f4334865707964202218c657050e10a4126866908620d0c8bc8a868863137c5b4425f87e62254240855316d109368288b70806316a4001824d0862169c2d2825f0b5e00c428f859f14cd147e28f87410e9a0ef2018c66900620d0c29287e316b5149607b85248b5f16bc0b68a9c8b5f0d0c07b8b7f0a4b0f2c24d82f3a11a225212fc5650afa16bc54d849b07c60f2c32e86690aca12c40188a810a1a175429286ad05e611dc20a825e8b5f0d0c07b8b7d0796126c27184b68b4b02dc2b0459f8aa6147e1e58894886310c412644ef868612ac54b4431896213b214ecb9506862aca126c5a90006089412685a709d60a1c214865d09de219c532886316e22d9c2f483e3077a015c21887530e7e079c28f879b0ede416430f829d0c4113be1a18a8f09de2a122c3d18916d110a68a28b72849b169c2d4824d085115f655d8343173915ce1a18a9309de2a922accaa706862e22222c1a5088910a60018657050e10a41a18b7116ce2dcc2438b6888532a1c5478a850ab22a42143cb6d06862a2a126c5a70b52000c00684290ae613dc35183c90cd21d243818287068609322b9c57316ba2d8c5b2855916b515ce32b8343150629e42558a768853195c2b085710ade19a43bd86890e261cdc23d83c90852101489685ac801b128400692450ca21d422b8cb8306862a822b7ca7d06862d822b0cab506862e5a018c6570061156e331888906aa42f20e2c1c51001156632b848688770f2c21d41138792044c35144b3904222ec450885d0aca19b417b8e33112e0f2c25945538e821d0c6ed876d071d153624d90d28a8711f48bb43e7921e0f9a021c3cb0085137e24084de8a7f19a4495453d890215248a3861e8a6f28b45e881e70cd21742295c66923f9149e0f392368a47195c255443b87c6198c70f8e350e42145c3a9843b0cfd13d61e58bf089e3079c2e844ef877a1d4c39f879b0ede0e3a0bec17d1409137e32b84d78cd217a47d544b38936198c29244ad8a32227c33e421f8cfe126c10f438f8bd20e3a255c65f0a3219a43ca909e894b3dcc32086431f9615fa24fc5650cae15ec84087490c86420a24ec6410c86138c865448d8cae0a941898f72890f19a43b0442b85ba0f2c1e4836914e905f689d880081774ae421540438902369c42c91750dfa1cdc3b6924908061544311804301760e5c0be90ee871f0e3c82c44758902146493c44738d563b6c296446f9b3636741fc8d6a88cf0f2434a41938a0a119a031c481247100367b1820900c6491445781930019119e250818a88bb437c87f8a7f11f212041f940a98cd2115a019c4151c42214c05480130065115e0f384518cae1b42227ccad152111363a1835f21b634f2224c7430e3a12cc25c8647193910ee2f08462887341bc0464407879626d21b6c36d080d105e0fe8ca482370bec18c81ef1c92372408d41fd8042003c0fe4413904a100a16ec3cb07922d62064c773005603241e8900308263e3416e40f98cd219b407c8bf4860b01cc34c420f860a083c197416f810a14543cf841702dd00ee20a85d5007510d675e8e8c885722a4532441f8baa128441484151ea649140a280ab0dd910760a0892d10a9106e28a843f21b90b1629d82c4882f037c90143bf83320efa207c66d0c010d9e1b388c080d312840348e2086af12045f642e589160d5c667850d0bb20b9431a86af081e1e0a206c74318250bd617b82f4881721cc1b488ee827719a409d440794ce0dc448f43e9a27a42045c943e791d20d9c52943df8cd21e2a1eec5650e221cfc84785b487b326c422e8946852b19b414a43cf8ace179491943bf853e39a21dec56521e10df61be904081c319040704091a3ce02421ddc00319c1075e0eb86e083b715c40ed43b9800618e21dbc03d0c590ec649886f48343197c0d0439b95061a8c55a438d86e20d8c46240d19e1a143c43c80d086fb0dc41b1891286f30f1c5f043758bd23f9a196d19b079629d2176cb9904a22872005c3e31c96134424e800a85b73f9c8af85e1108d09361268b9c85b31bac3dd42cfa0ea417a15bc1ab073d084e18187bb1c46084a151c18d06690a4e46885fb06e21af20edc30503b50a36182821c832b065444c4287956a2a745418dcd154d09e626f833084eb02341b18b5484c702341b1898884c326244c68c9f130109365cb8b6523822dfa048c09113bd0926359871a846723a490e8a52844719b44c6421f8a2e392a103c50309f507ae25381ea83e701bc04c91ac83e3114411941a78ada069c32a41ed80e601bc04c80a5106107ae0018e7c837f02bc3ab41a7a50613d415141918ace332a0c3c5550d0505ce2b6929c825716cc68341278006170c62e410d8ba63eb2061cf9f0dc1020e2eb86090d42081c339404f83c61742024c003043e40649424031879e4202017c049063207bc52e4019809e3eda001c5a702e600bc00280190a2a04342749107156e00540148187000500be018802f069e)) (q (ReplayFast.packedGroup 6 0x2d4a0bcc003122229b20a1c0910016000c29683030d5643141ac8331028647b41c9845d09ce13d2048c00b012205e400184e9030e3d947a5829282f3000c06881190526024e049855d1e7d04c62b385e5090248cc29e84230b6214741d640cd8902131c39d8550815b02b45538aa114f211f41a840ad8902154439b873b0e861a2c1cd84390c3d02467a580cd00160c9c2d38003216225041d880910e1e17a48ba80ad0dcd0336005800302320a4c1c2848f019903961e483f2819b000c1498389038a0e842738241048e092c37383d5066a0f2c26d846f1006033418786d8801716a40054081866a471426181208017020400580d100163d2c040800b09d6169c19383890006195c098869702f2099433492290bd219743c5874f0f261c44072413189d613a42d38327000604c40c38b57195a195c3c5873f04a6115c0c6413189d60c9c08c81310fc603860708cac8263046427484eb0b4e0c9c00186570a7e04c415c87e304261e2c344873f0eda06340f3844f151e44e45454131864e13ac08c853f0006019c27485a70cae0adc3f182130f161cfc0c681311bc206520c6ca2d145e28a41de8a2282630f540ee81e7233e3452040c5a901023d2c00540e58b6a08440b240818016169c0df8327026202045ab80e50006195c0c6878b0e2232b4129831322c616d45e34253811a2a3c545826f13b906365ab8003031909363be8672831b06341e586570d121db4126808d150e2a3c5028a8a849b195c344876d08a215e40f38537145628a45028a24831b195c152913d21022f1a098c18d001606fc2848130842738142e8856508cd084618986d884170c1c90641bf801606fc0c641e9905a1f4a0dfc1bf07420474120833483c320b461b4175823a063c0ba84e4832710542838f6309fa194c3a8418d81ca13b20c2d0a90b6902b627381c507463844056818d0309039600583270016039427381930669071646a80e5032901160c08044837f0e841d18e1110a906568d8911a83171fec7a583a1083a177a0c3cf4b042506160728334819f128446a8f53019e062c1e88ca6828b05dc2408d1b08fa307451040d19d0607a41698241238a0342098c141030a02b642a83a08063079c02b400b8006195c2d48031001613a42d3813109ce051405683cb195a32fc32184a3040603dc17940ad815a19ac1ce8586828b093414e83cb112a1d24391889d197e0232098c0310016169c27484c50b52000c09881450297195c153842922960a1c12f84d70f1615941fa837a828b09344998cac8263139c00541038eda1e5c1c740fd995a0f2c24e40ad815a2dba005c0310006228c2d3800b09d604c407e810308aa2d9c53380f7198d040e1a18cad150903f60018031032a169c00584eb114604c42d48103028a337432b820b0296115416e85e3100214340c3874f123a177407e414b868607140464145995a0a1a081c521049a10ec14e40fd8e861d64444814a801706542d38cdd0062228c0018657020604c41ce857107a60f141e4814509da144400185a70ae2159466e88a3041e16a425086830e2a145c0058b8516ea200407e874f11721d64425413192c60d0c81f4103800616a401881951146169c290918d053a044c21883e3129e13b40df8cdd041e1b8434185170a76111459781311bd221440dc81030d360f040ce85771a1e22b41db87c6826329c443b82ed143a079c6c8400b8686023400582111526153c8a380be8017178c331817d10020f8c1598a57101a1d3c3aa87410ed61d64397887f017e04c40f09119079a1214129800a840702341a18b9281fb0f8c33181bf09421a0c38a8f530a2e006c07e802b08220f0c27f877902c6080c221858b08ee1d54381872f0801065601885a9000606542d384eb022b195c23c866906aa1a243a7876d0f2e106c1f4845508c6197408a441b86860e3c0468a970a9a0a1a1aac41b06860d5404644798ac216bc2144463850e2de453683cb01ee222424d908c88ab2dbc5c98b7b0a4a023220dc521049a0a742ad8b9886ab1484126855b05390ac64448355100106562d385a90062000c32b81950ab246342b886690ae61a245ba8b850e9e20020cac657056206543348455083617942408faa88ab19a434487970eda0e3c2774195832a12041a184a321750ac632b857d0a420a7432f85190a462e642f782b088372e4c23a8b7a832b2e6c5bf817d0ac1064e8f681950325032e28c80ca819f1c5425085051ea603f40158411019e16b427f91bb083647cc22140cb8cbe46a2018c031070600c438b80ca87a722543a487030e7a104c1e9820b87c6082a065c0cb006213b422a85a719ba083c2d480030cae2194064848f08c60f141e487150156051400d81b909020e745fe812d1811118e44a87490e061cf4209814523820f4e549834316e905165ae834314f1032e22a80310b4e16a400180c90ae2120432b848f0ade0e741e48641182215a4150813517f1032627684a10b4e083c2d480030196491415083d307a247b406487c706660514121838688ab00c42d385a900060a74290847909d610ec12641c787c6198c2b288950e821d24393874d0e06071c231858b1b960aa422a85f509063ee223cc0030b5200c42d38cdd053a13b429083e308f20f2494784308a432a6c1a18b7c88f3000c105443196c60d0c540420b8cae) (ReplayFast.packedGroup 6 0x139c06a8223868e0d145338a6d022622cc5314179868e0d144ed40d589ce168c005821302f2337411186070b46002c0fc81a50686256c4b086630226015c1f189570bc235cc2ec867f1c6e035431a422389ce264c4cc81131166263a0bcc00b17fe139c2d182130446168c005834302f2259a111cbff133e25544c989990cbe14642da83e30e821d2c39386d509a218fc0948314801b002c02381570cae00341118bff043206344c84223868e088a10cc657068606344ac400d8016011c349821305d207e40ab8657090211cc00682190586302c7bf421984321a4a006c00d008e002c349821309020ba40fc8157047606941a1893d0582365c21a8d708477002c3498481128625542508505089a1db4265861e801b011c0ab84e7001a0d1c006800b04471a4c109821983f2120434982e9068a01544ed82bf1b2e4954635400d80162ffc00586930426003467e8737034a425a006c657133e264c33480630a32266c7ed800d131d084e1098347068a29a2109c95d06862652108c347068a2392101c5510a92493449b415783ba3c240ab41ff8796127a0f4c6690445078617d84ed037f006c25d8e55065d055e0df804700162cf41a1834717fe07a40ab84e712b232fc31d808c82af06fc023800b167a0d0c2d1834712c207840ab41e9808e06fc0058b3d06860d1c2d18bff02ae05e41cc41e189da076e4ad81d9822622cc4ab41798cae19a4255817909ce256a0dfc1dd008e3c240058b3d02ae1a4c1a181a5068e305c49e413d8536006e198832f027a006a013c027091d06b6198832f0b2247520c6c3cb094905e632b877b195a1d1c1ec8958808f0014023818d028708ec1d04047808e0e8a067c14318a604bc6944047831a011c0058179019d001e0d682eb1d5e001a0bcc5ab035a23543fd85df125a02d410c83a1000f001c0bc40cf89da002c2d5818d09ce011c85881f9074247c406741bb91aa06b40a240cf83b6144c19387fb019e177a0c6c00b022b0e8408a83a2830f1a042ca8194822b36a47088eb104aa24bc19883350b460a32023c1150ba61fec02341758452200a023c1150ba6168c08c8187008e0b543148c5703b2047420c8782823b047419a4047808e0e9a066cc53046e35c2058cd93046e31b2023c187022a168c2e981190162011c0ba8eb0808f002c80281f9008e04fc08a85d30b46046405881871b5238440c6800b200a139c03381f9116e129c3d2926900960f5413680cd03c1063612683e4808f002c0c381150b46129c0234187822a174c66c40479caa011a0a5c2a3032904fe098813e828b0e840ca82eb1d5d04560058115015a15b40a5814507420e8c0bcc1ad066a3bf47534145822a23540058145015a08640a58115074e06b4229414b822a23540ca811511aa002c1d0814585d63abc0d683a2828704b409b8c40827f35d40dd8c66826308c4114823518e504ae4d5888b134504561d0800b05a1033646c8135183902ee0c082ba815b002c2d540479bae0872005c00b0046007c0078021000616a40238f77015a13a42d38d6509d6024405d8f0d122a1e9c66383e6815b002c02380031eee1fb47a5910d16a5011e00580ad1f66002c00780ad0b52011c00180210b4e008c00f8d6509d6024427481148123003c01183db003e043c04c80a50146029c2748cbb00b601cc6668421012204a462540ad8b4e002c00f8003001e028c04c8047037a33e408480ad0b52029c05280230c2a033402385a90016007c001800f014602640de8cf9021202b4053807500de008c24a812b07b613b43d38443098a10940a58886819b19fc7198245027e016c066412b9c66002a056c00b00ea01cc05685d70b9e194419780d9847e090418240ad8b4e002c02380031eee4434001800b003e003c08485a9014e026401180211aca016c24a80ad019b0f6c3d381e8815b16a400580a701321254007805b0042008c00f8d65000607fc0238ca1014a028c037807309ce4a3c65d81450965024604c800f00b6029400f8073199a10840f44047801601c403a801f0742090419a91c51d4a1402005c5a90122002c02384e90b4e13ac05688a30177000c4ec80bb10b21db40668369072a24446d1808c819b11542a68cc70622299a056c4e90006228c296925316a5011e048800b0286061c06c8303008e228c862868309b20cda023c00b0122050c0c380d90606000c023857d019a169c538838b011a0b3c14e84390cba02b482e40cd8006024400580470afa050c0c380d9061e0da45cc80cd0b4e0a72066c3030bde0bc40954047801602440a1818701b205e42d38003011a0364181804720b6158453985e3072a18843b68759223202b6127814706b9011e0018439008e15c4534838b072a0632023c00301b208941908439011a04c41cb838b072a06345d180cd008e02b20c6ce591f2104c60988a6c82f3002c2d38369061e0c0c0018179171207342b8417986d20c3c00181791736158450287b30b6905e600181cd00c6080a06cc00316a627640c685a71bd206fc046909302f2159c24085e302fa03649198a7709ce10aa0dfc36306d23a845958b210ace178c919418d800627643af818d011a424c0df85a702f106fe112832102610636187836306d23a840318b26826304c4240870906a21b5c1c58348830f050c94a81430bae024400580030ff6))) (q (q (ReplayFast.packedGroup 6 0x39240178029039a0bec27385a3003507360319135001a0bec0178e49001616742d541a187ba08c48aa4191868e0352065c0cb12b5018e006800b00c6139c19382131146064430385a30446139c2d182130342256c0ec89608343170c95884e70b4633740dc821301960d0c4cc88c707c6044c079898f1a1e0a8443284890399064632b869303420d14282834700aa294465582111bd23cfc5318191011906860e3839d0cda25fc1a1895280c700341168062831b0d1c53340cb8686264a031c00d0016032c031816b82d60d141a38a7282d746fc4cf4063801a032c056800b04261a4c03184e700161a4c1098347068a1204533865f0a3246a42a4853d19ea023439b85e1046215b43a182090b020f2453140638016063418184e70cae05ac031895512b612041c581a080c70da418780630cde266a0b5c6690f1a1e140b5873d1bb62554256895a831b002c32b84e70319071e4d0836106d2254a0c6c18d12aa256c4a98361095506360b58369134105ae334878d0e7a0d0c4c9848121ed032e056800b09ce228c065816b035a06341a28aba835b0d14552418d82d6002c05684e71146032c32b8345153601540ab862b0a263cfc13a85670b8e37ec540416b801602b427388a3019605ac0c68345154d063632b818d068a29842408cab11ee144c79f808d1a0e1d243a1873d0eda40842a8418d83ca08c467a84810a2e188c2d6876d080a2a3438286d3150505ae00580ad09ce228c065866902d606b40c686130a263cfc1a2808d081a341a0c6d1631c0a0d1404683c9031906b632b81dd03ca08c411a81ad0c26144c79f808d0ace304c66587430eb229e42db887e835b19a43448f7f182611f4046818da51e29e20b5c4e71146002c05680cb02d60d140318e0b011905ae0f2823121b2175c04684810ace17942d888911985032e2738657019627544e389bd1316055a065c657019605ac4b389c9131a120433683630f0e04cc228416b8cd205ac4ae898506c6458c70289c507924a3c4d2416b8cae43642eb813d00c6098a0abc6691d3a427a065c38904d6195c065896713921fac3f4898d09020c3c336840f1f563dfc3c3873724920efa065c657019625744c29029081e1c4c3458c13138a175c947856d134a0f2416d40cb89ce195c2828f3f027a0c3c131895b0902032a09ec669090241fc80f8f7e82570d0c4b040d5868a29b203ec3cb1321011e17d801d027a0c740ea832f13d20cc40578120803b0bec7848e4902023aec197400d82ae011c005800d00fa168c06a812b02d60d1c2768b69170600741e585b5167624820b5c0d500160d1c27385a317062dd402a85b507c61d2438183ff078a06b2095c00d001604ac27682fb1546007617d8f091c92237c080801d1d76073c0b5412b808e055c006807d01aa0d1c03e84e7001a44d4023815701aa168c0058055031a0d3c155812b033a242c14a8924825744d41a782ab0b4622cc67e8737239604ac5b0418d8cae063446e8b97124a43d45bc418d838e0f241e285b50e821d24393873d03c2080c49b924b249a04b432e818c840706e47a481cc83c3246c5b28e5316b507362ec85112322110476b924f0221071e2c087490e061cf41ff81c707c62e5c7298924838f2dfc596929a831b0f8c268412b8b46139c66e9135037222cc5ad83e31ae63a6462f40d58b46002c06a89c30aca16d43a087490e9a1c8c09589ad0796453425c412b8b46270c17d84e71372198c1f1922f0b1503562d1800b025603540e681a519fa1cdc2a5851722c6195c0e3867f0bfa06344d941cd8b46292c1b58e492206251c4a580ef195225120e3c65719fa458c39b855108ee071c2528e050cd226da0e3c3c5079609b471089b2834f195c252853f1c0903564c88999079603542da412b801644d40dc8a4b256204ac67e873709c2152a095c4e70b46186c005812b034d06b60f0871482570f241e2865719fa04ac39b85d90a22154423b83f507f646442208ed7249e317a0d3c5810e8e195c3bd91630cd21fa43f589bf038e274206ac7492156392203ec07d001a0bec00584ed035a16aa066c991133a02d61e588590dfa1cdc209407d801a0bec0ab8047001644d403e80b5069e16ac0668347142a2e1c593913704f62e140d38de1065d03361a3834f0372002c17482fb0cae015406a81cd1252067422f8f671d2a033206aca1d11ae32ac4fe40b58016011c0ab800d00fa44d405a834705f628545c38b89124244dc02a86690cae035424840b5801601f41a3913505f6195c02a80b5039a1d144948b9d033a19a484f84e716f9073624082bf0c461dbc06ac6b7245e08e205ac2fb143a287c0e680631432286c2b688ac80fb0bec03e85ab10921a0203ed1352562292c0dc82e90cae01f405a89c7119a25244e482c121e619a474c8c591efe0fec70240b5a26a139c525865700fa4ac432b8cfd22c61cdc8b282030a9604ac24085170326274a03ed2b1132a267c4ce866920fd00360ab8047001607e4109800d0b460354276821902f20d1c11d86070a82181405a834500aa299453683cb0b6a38c43a4847708f61c8c53184b92196176407a84990422448c91d8e5100fa49a43148d9f183908ee0bc834514ca29cc1e58669195a38c4355847b2206298a10ccbff04322ffc4aa8991133203dc1e5864b0b6903562d1800b0426) (ReplayFast.packedGroup 6 0x269c02589ca812301642d3811480e3257c4c389cd119e196c655405980b2050c038408982e208c411b8d6a80e301642d4811480c7196c4af40598b560e8402c8241023a0b4c17083a31d62114c0c54059874209040a583a280af2a7c1a289c0808f196432d8a8880771f94223401d9e12392407d8101003a07bc0f84025825a311200bc36f015100360cb815e80170034051801f00160bec00b84e91a09005e7248005014602640de801680170034005800f0146008c00f8025007613a409084eb07b6015c02383cb00b2333c9048ee3011101660fe8099001e016405281ed05de05e47da80b0808f003401d84e90146007c09080a500ea008400581191e1a011c2d1821d1c26285a023c00d007613ac0058f0d023213a4053802307d6009404885ab030e011a01dc025001600340fe8099001e0164051806f003e01c401d810f00c606f40f9821102aa08d460a4063801a003c01d8025001607f404c8059014e029403a802300e6008408c83db00c63c043d185a30fda08741f6813f0c5e18a431985cd02ea01d4007802307b601bc22181b480c7018c00680990016028c76085090ce206dc20b8d41073d018e01d84ec80af0d14402403b9c660032012c00d0132002c0078059014e028c0378023003e01c43e283430fa2009427481211e1a13ac3ec87a100ce1e9c1f583db0faa054c1e585570ecd0096006800b0f8a0d0c3e881190f9a1f7471987d501ee0f2c22483ab0dfa1cdc7da84130f7e3c043f3400d8016003427484eb004a0bec05b801a804b0034281803b1f42009400684eb00ae018c1e5803b0b4613a40bc87af0e921c0c1a3834500aa03540c683e307fd015e006803b0b46009428184eb09d23e8402b80cd0016140c7d081f903820f541a280670796015442c86fd07fe100c1f08477015a099407a83e311d502b668987d304623c6468b40578a0607640748345151627745428cfb00aa0f8c33180570e92178438182e5233e0ffa01dc025001a13ac274800b0b5600ec03183cb019602b46f4925301130d1c1a2818d011a022453140ad801a009400585ab007613ac03183cb0196140c2748211015a06b438b816a815b0dc41b68f3f0159032e005869303f205e417481e3057e1ebc6c987431b3e1db409f8c6b0b2e36541fc86228077003400585ab004a140c27584e90232061c01d8f3f1eca011e0238345011a33242a688ea815b1534046404783c2195c1a28a910466304c046403b801a002c2d581870232009427584e91eca011c005803b20020d1465b88ea8077011c1a280f5052602b401d8cc7011902b607a80e0808f07841a2853f03b20a4c32b89dd152211843bd8e05011a1d1c01d832c804b003428180251f42002c00684e909d600942d1801b008e02b409583cb112a1d2438187230196126c1f1828f096d011e27484eb0b46006c08c8047019b444c3178e82808f033402383cb019a03d410184b880770f0401d40cd92b226c44c18947119215940f38860804b0034275800b0b56009417d80b7834239240e681011e120a0c0f784ae808f22fc46088cb079603dc24d908d1a7900ee0c9855500750096006800b0b56140c27584e9008e009434980ad079621643b680b702d648944518609038e280c2cc40b79e7e37ec0668c9f03210096023800d001616ac28184eb09d204640c38f3f1bf609b41ea80b711aa06c474180251e32048438340b784da02dc7ba876d01f2280c6568261071a0d9a07cc9bd0a9a274a05bc959130626cc1b1913c808f003400584eb008e02b438b8bff016e05aa023c00b0b5613ac08c8187008e3d9445881a703f2019c07c8cac834f02dc1cc4047916225644a3853f03ce115c8b181a701e626cc13683851191006e17d80471c92006c0f78f0884071c843a3889512c234f44a541f5868a02320d0c2fb0341018e1a2806283c30d1454741d983ca4a5a0e6c4eb1a39068600e8aa2832302341a1899a830f13a42998186819b263c1a18956815b03344ac402f8796138a014c519219a33d2006c00d005200bc276819f001a00bc01484ed015a3c240f781f51c9208f40c8419f8bb61fec08d41919a3a0a0c6dd412b82562662021c65d0bd2068491b402f808600bc2d1800d0052002c109819f0bb60d140c8856500c60d1c02a85c714c6073466487fb0421067e005819f12b225540ec85ed12ad0766863873722c9067e2d1800b019a076416c81c7197e0d0c0cf899a83b303340b583cb016e0c4418790a70b0106b63348598819b0d0c4c84043801a412c017c029001a09ac005802f04261a4c021834522da018e1a38a6480871a4c10980cd068625643e183cb008612742cc402f8052003400583270232018c01781ad068a2a1c55383cb10b219a402a86fd195a100c309847708fa29e42ee8385010a1454952808c805f002c08c8063068a00bc548916d157500be08c8669005e2a3c656862b10b21bf41bc8de9150100be0178119001616ac240916d07ce01540ec83c91bd229d20ecc4230806023437e87030bae15b41c287050eea0b6c53a41cd80960232031c06312ba26b44e4898501ee0f2c33483630549018e135806312b2259c4b287c30cd2010c656406380c626dc4c683cb0cda0d8c24640638cd2018c4da840713161232031c26b005e0d8c4c187cb008500be32b813c80530034005806305f6)) (q (ReplayFast.packedGroup 6 0x13a42738495111e043c1ed844301ee1094440401b800e003c04c800b068a1f8402d80a7014a028c65d819500de01cc06c823f048220f43fb4007803a001c17d807f04e6009c00d803d010207bc01584a90b22082a040c007003a006c013803d03d501fe03f801d000e006c2738081033e007400382fb066613541058003004e237c1064081800e007403f80030036139c7d480810bb63e8408d8f0902d23e941484081800e000c8bf802680ff001c02bc0030b55007602b800700060074003801b1a3a015c00382fb065e085c2ce887a80af002400340279e12001a00dce49000d002617d8003003606fc7244007804e13a404280270012001c00584eb0b46024406d807f01520c9c08c849b0276300402b8e830362235415c82890fde14a4778902701de11dc25a90f90c45015e3d8837d0e15009e004800b0d0a02ac0138009000e0c9c00580570102046405685a3015217e407580b10b1a145c28484a709f63cfc09c8e9d1f6e006439b86770bca1b745a68839011902c64d3834514f502b62cd85aa81570024005868509da009c2898007064e0214004800b0b463cfc02b807f0102197c28c85f9015203ac8d481f5139502a64e6834515590216004800b0d0a002440d80068003000460f83f502a235bc0a88cd51a0501660ba8ddc804f00240058685004e412c00340278012002c34280270012002c193805709ce002c023811901020df402c813d155901661a280588103273c1a28aae80ff26ec1a28a94804f0024005868500120c9c00588a302760df402b80a9068a2ab454a8029155d00262d480ad09d2040400480ad091e002c36680b1019603ac01384e7008e0f5407c85a7256e01fc06a83c718220e7448c83030d0609e426c920880ff020428b8f5b12320322013c00b016206e40cd80cd1812301c8be40098202001c05684e70bba002c05580850a2a009c6759087089600241d9807f094e105483482ac80ff0c0c1408f6a804f145404285dd02de3d1c615807f004d02ae0588047033602ac07480cd90e6102c49140ad8b5202b205bc519019902b6056800b02021b3407084eb0b4e03e495b80b71926032a05bc0071bbe02b600380b70016071405886cd01c213b42d38513256e3cfc0be80ac816f02dc08081b900161b34070819b022a169c24792b719ba03ac1f18d8a815b02b404641158016038406a80b10a321b342a587351bb645242d392b682033d2c00340b789da2a34003c00709d2040405b8091000e168c1d181ab03660512080c0b7012202dc2d58de5000e335c1d140db935e0d1454440d190ea493c81983ee816f001c27480d101b6002c02385a90b4e1b3407080f902020354451800b1652045453589e1155202dc52c41158686045205bc66d016d04560058b8b01ee142c38d872709c22112080c00b0d9a2ca43348689022a29ac0818aa881f345ec5b540d1800e13a42d48007001603e406886f681f3001c06d8327001603e454a8aaf1512034433487b10e1503e606d810101f1045633490b481f3001c193800b0b4e046409d80f9023a034402387b1022904765ec8beb178a2ec46498be4822b0ea408a877b0d16047438582a5078e2ea208ecbbf06ea2e8208acbd7178624e45f187ad175e126c7e283e30d4a1c6c0968727099d04060038f650016036c02380070f620c9c00585a702321f8c09d80f902022f645e2893b16a22f945f4849b20ca1fd2080c3a902021dec3a9875d022a1c2c5e98b4304b22f5208acbb3177e20045e0410197ae2f0c5f18b4f17ce3f1424d856b049103e651890b5144d036e2758006819b197c864922d2179032624084d6816f196406d878d0bc21cbc10f40818a92056c83c40078102001c048c00b0d0902060488383010102ae0dc819b00ce1ec45f940818016001c05b86cd0162169c0708081015a2aa40be808c81030244276800700162ca405b80c90a26169c66e820f0d9a02c424088650156107c150848f24b204840bb8243010103262d38cdd001602dc36680b1090206e40cd80cd20fe3024064848e8123002c00386850b4e0242074d07f0d9902460058007016e1b3406a80b116520244023810101d203e41a1854709ae2e2a080c0470cd21e3439e86cd212e02c2048c4e7012103e632d86690d121e5c1a190791715038654a834316ed02460058007016e1b3406a80b11652024407080e9834a29aa070c65b034a2e2c2438b76815b0d0c5c58b7702fa2e32048c00b000e035405b8b29015a024206ad0fb155d032e5af8a7a815b002c33480b11db602b432d80ca816f002c2d486848123001c00580b10122002c2d3868481632a7c1a18b808123002c003819b0d5606e4058809109ce011c03387b117e602dc06588ef0d3a2ab2048c3030016066c0dc8215019a0354005809081ab19a4602856107c62f62066c65b18062aa41f18a948163002c003819b0d5602c42738047027602b4065c343016f41fc5c740b18016001c355819b027602b432d8090815b2abc5358aad15522964240837706a10246723907f0d9d01c674a8ed7200a3bc2003c007074501664e7813d1399001e02c85a300e2235404884ed0b4e001c1d040718016016404880470b4604642d3805700e20d144778aad19562962048c09109ce01642d185a703760e8a054c9cf12be27344dd865b0902146432f8fdb2352) (ReplayFast.packedGroup 6 0x109c13481b882eb000c2d1805308ee001c00d84b1000a044400384e90dd20a5c56c8adb08762b52088c0030b46014c23b8007003600140dc84ed02224ac42498629247505360618c81045e3682061c22b0e65014e02986270d01030605c869e80a7168c002800301821a0c441800700360cac061852f09ce0eec14b8053084e042c64b81b9078e440c57040c3877603042d186831106001c1958005018605262ab8426818713b409381b9084d0306060868281370bf47048d11076a026a060c0070006367c19580c107aa3afc2ec803f02ed03060018d9f098205da05ec135199502662d38b070b522c2441d9237064e2c2a03bc30d13e607947a5897280db01a481587351bb61cdc382874308fe204c31b86431c9a126c32384990c362a2c282806d156a0264301843914b63cfc1028bee80db01b419f8a6c80db2194282881700da278c79f8aa90d0614ec3f780bd01860f2421780770afd02f63ab83a50d02027c0a681b680db09ac4a0836517de081452d402580da009427480bd026e04d40978d791a3240d46a640bd89d2157c0038137026a04bc68492431a55009603684e900063214635855f18b2001c0ea8123004901b6274800500060524060800700da31ac64480bd0b2e163c46f81d518e6418476f81230592321c6228c7f065219dc07a40bd800e085418b83011866048c0948c4480db000c1fd80bd1b2601b446f83ee80db03046dc8e011b66116c03680070006160c2cb88df03aa368476f8123055208bc6db8d4b1e664b120b9c56509e105c61e4854282df055482c416b8b4600220b4c00712f6001419f899c82c7195c64c415b800e0d320a9c0072369052e0039104828f001c884405380a630820a0c12f1a5d036606c899d067e050206cc0d90283001c4bd40d9867600144b2408382823d6c29a814701b22062034c06902b62a92035c4bd07a901a60348163011a054c5508083029601a40b1808d02a62a8479f856d04ba01ac279835a82972a9c0b78a450cc2054c5508163011a15b40b4879b0dbe01a42eb814b06fe19ec2f08789049e05ac93f416f954e19a40348163011a05a42eb9295153e195c3bd816b8ff6184a0a9c5830c36054c0348f4b0b5505a603485f9153e29e40348163011a175c34587130e8e40741e4856305b5058e0038a9f148a186c2b38163152605a40b58a7902de2a9c374811708fa123c1e485691ab6014c150817682df05ac1e78a7882d72a3403441699526153402141638ace058c53c847d079240743a4870309ce010c66381350805058e2fc806882ab15942f487970f321e6c3a1873f2251054e5348007230d01a6003815b154a054c5508163153e159403484e700860f2c2bd87490e4612e40bd838514f211f41c183f3154d01a654f8153154215945228a9309da0f8c08b806919ba1ba40aa83c5054215ec1a98cf282ab058c6ab83c9006e29e2034c15315422a4c54f856502b62a940b1880f154e17a40ac813d24660f1423b8a7900d205520a9c5a702a5058e0b489df02b62a940b1895d057e0234310876d0e864a2454f416982b62a9404685e10bca1a0455341638b4e2a7c0ad8aa513be02341378aa082bf32b4021415b8b52054e003815282ab128438a8853059a058c922415392ba0d04522414b8296051452b415180860f2c44e414b800626140028007164e0cf45624145800e0cec56241439e86188208ed109236a04741a08a3c827b17a41de913b0c3d04ee831908b0d4504e6947808c806f214c2508715006e4912095cc3d099230a2090c9f512a224fc0f38974823b0d1c8da411b8cd2197c24d8fc88157179405540e7a48645640734119a0b248b4400411592f6000c526410f871648a2085c00715a60d1c4b741098cda0d8c1ce4101800a03d207cc47b07f903d60038adf06860d1c527800312f903b60038ad106860d1c51f800312d903ae521800312e103a6334870a80f3275c51f90af00f1038e003893f068a275a070c0f501e6290206dc1291871036612d835a806f00dc06f81630211035648385e91209026e13890688087001c75a8af1013626b406a8b690b52169c5da8043111a0c9a06ac9ad0006462204dc00506722a1a021cbb7177a2eec04d80431449026e32b866903a226b40018a8706de079c04d4043976e3d2c02189ac81a747ac92e915909f50336033810b007a3822065c2010ce500fe01f8cd28163134c43440ad857e078c13d40ab82ba1e6c345905d2306038c20440a98cb6103a053c00712ce0cec4be40198902070c00c876f026e1bfc20140918b8e04d43584085810a024419f8341000a264a051cf870d85026628c8d3f0bfd02461a0833b12b502160038971000e0d141a38a43000a2b52028c50700a23e52023c657008d004e009926a81031774076407f8bd219846ed874d20b20c940b2407d8bae4a4492881728023001c0cb80111d2a022a008c06100be0274008811e80eb0b2c34040739b4a08bc645407189ba1e42037c49b227d00e601c828b03f5016e0c7868280573aac8e6401d803a284c5be401f875e02bc00f4027800601c2011c07d132d007e06982ee803b0b0c15e401ba4821a02007c96b022e264a005c6770569001e003800b0036003c438401b86860d1c40880030fc1003e002800b000e029c04c807500de008c00f800f10220d143f085a90036)))) (q (q (q (ReplayFast.packedGroup 6 0x10ec57b40318b5213a41a1865b000e01342b2803105ea2c042758af701ee0f2c08d404d800e2b647b28902806317a432e84e9000e05bc0aa86790312013455e882710562b541c083bd006204f482185e6809b13a40038f4b1eca234c01888fe806b004c1a18007009a00d456b8b05013201e67a589f2806b01342d4803500260d0c0038079157a2b7456c8adf06c6137a03cc5a9000e3d2c55c865b000e01e433480c9015b27e40a48b1080af001c23a8057017501e65898acf13f619b40a4404d806a004c0068007118607a402689750292166c071404d8026047400680a7000e25a41b1865b0046036201ac00d000e00d408e87c9064d00d62d480130686196c003803502962af40848adc806b3d2c00383d7064d008e2f48062803f114432281848027003400389510b4e2924003801300d213a452384eb148605b45204013800e004c470800d12a216a408a8a4706ae12042b287370e761d0c42c868b203a290405f8139147d004e006800712a2007c51e85a90b4e04545248a470026008c03484e909d6290c21d8a408047007c0038a3d001a25442d481150b4e292452381a50902008c51f8de9009a275a011d16506121a8a00fc00d000e25441c485a90b4e04545248a47003e293c0b7865d0bd248dc36c8f650742059403482b90e7e12043b78622803f001c3fe83268027001c527866902de043c081400d844a04740069005006a0e9a006c345044a0474006801f036201a41a0800700aa008c2768513002601e451f8a470ad20f242b38e31011a3cfc0714079844a0474006801f03620d041a280070a6228ec5238345044a0e140468341000e440c6f48a4d015a038a011c055068a089408e800d003e06c40348341000e139c5208a47002603fa00fc3a30239004e240847b149a440c51f400d823a0e8c0098341068a001c02a80791c2201a400f84e701c200348438a4d090230ea006c00706820474009834500aa01e4708801f09ce03846d485a30442003461882df045630ca00fc05506820d1408e80071086290c067801f0b460b7c0118a4907e201d41f180da80f3238427484eb0aae210c5218a4101c21fd409587210e021ffc1ff400d80aa0d04003834511c2038c1b9801302a613a427585570abe210c5218a4101c21fd4618812b0e4a08a461c86a9185e3804006807919e2110a0a9c0550026001c1a08e11019e139c0708c31045207e461740cf80aa0d041a280071086290c00f85a3149204840fc83e307e231ba00fc34500d20d040039087086e2932009c0070026019c26084bf019e139c27581531b5238440fb821b003e04fc02c863305090476003811c82a7019c25f84eb000e36a4708801304361ddc7d08dfb091e139c00f84c11cee016403384eb02c2055a067c0cf1d2a139c003924309d612ec25f84c1030237ec7d0848f084e3b7c70084f8819f139c00392431d2a004c0fb80cf02a6001c1a0812082a7139c00392431d2a13ac25f84c10302054c33983a702d618c42d183ef084d05ae14282eb003e109a0b0ceb1251a063c44c41578742054a027c565009d05261b781728263198c333897681c3038447e80f711c104a62738a748223160c2f19046821b001455d41078b52412c49f801712f9041657e8b13160a02dc58740df91fe11d448040cd8bd202ec91a889481772bf423a8b0480db05b457c40638cd21a243dc40578a4e27c2029c65700d21464289806d1566055c7c28fa1128100fe5f781568047406c1d0401f81760faa00ec65700c5002638b80088037007415f811713d90026003805307760014374803f0012000c04d84810036007c65780230fa2265c4bf86571be2231c08285bb091e05da011c48100060cfc3e4897512d2195c3368df106c2230c8a085bb01d9007e240801f0046104c2018737026a1c7425c896f067e2642011c4810dfa1c0439d8f55132221644cb401f80460cfc4b783cb12e9006e01f80030012001c002809b0902006c15c84e11985006e0048007000a1ba41dd8057007e000c04d8481003e04c400d805506820d1c0968129157a2b6432b8df111f6037c08280cd045630c206fcff30215033601f8481194645da00dc00700a61ba417e8caf09da006c3ed401f80ea000c78c86e3003e313409b8d328137036403dc341068e2b7203ac075045608bc6224075988608dc69d407181be3c7c0b080cc807f001c01f4057800601d201fc03f000600148c5403f868e00fa029c00900ad00fe001833f000e25ca00dc273106a164c038867e80130eec1c1801b024e13b400d9103024e0f5402984770b4613a4287800919ba38ac07381490cfd006e2d18003022200fc0b5801b00f604440028175013613040bd409b80a611dc086811101360f14083800500061a9c0c6813f135e44f44d9403f8222001427484e707aa176401f411180a611dc0028111000e05e2088c5a3000a337431284db07da13a42738110820f168c00284b1020e337431284db07da13a4088cdc9070d041e25881110316061c03dc6e900f6041a0c6c05308ee026c0ba810d07aa000c6788f831f42075c21e418b85f60a047c18f66807f3afc01f83d4830f12c408883d50bb23afc002803f800e00fc0bdc6e9070d05d63148680822305d400185a300a611dc003801b0962044427486e9052e0d1c001897512ee10ec4b841798dd2) (ReplayFast.packedGroup 6 0xa6009833b00d213ac00b85a909d200a45568a951512324c53d402980260cec03484eb002e16a42748565005200bc5428a77017a32a2017c16d017e29d2014ca8f153604ec540402380260cec03484eb002e16a42d384e90e2e02342b5866b008e19940888023155e2ab454a8a8902320f8c24d83231e69008e011810d151e156c54d4023803e2a741588a90803f01fc3b583a10572050a00bc013067616a42d3806909d20cfc0068a6d152e2acc554866709d62a2c1e5849b002e0d2c3798ab50cd2007c04680ab0646058a00fc4eb151613a454b80930fc6278c53e847d218e01bc65b876d2339005e009833b0b4e296c19f8a6d00d213a454b8667155213ac54583cb09360be40b1808d0126278c1b28817035a0c9c55a401380260d0c00f802f00460034003801712e625dc2d180d912ea02d44b784e712e200c44b486f30052029a018c007001a005c009801f12ee168c06c802312e625d405a896f09ce25c4240865b0cda0d8c1ce852b014d005e009801f0046196c00385a90b4e2c5c5868b07090202d457a84e715fe005c564866d06c60e742958b18802f169c00f80070b522c5c5868023160e02d457a8013068600bc01883c915d21444240884100ca00343798dfb251e2c644a08016806300c437e86ff0e861604187825680631204003841308061cdc09a874306be02a42c0887f13ee2b240ee8fff1629008e00f8013068600bc006800709d213ac01180310b4e2bfc586854d196e2c540f3809313ed00c6006801f0026001c275802301ee13a432d897712e2126c285897521a61c7c65b8979061e048403e83df0c1225f2017c007028e169c56d402392de169c57a40178cd20d0c32d87871c9a3eac7bf81a3033204cc28e829f002e398200fc013068600bc27580230062196c00380350b52007c0a58abd19562b7200fc033002600bc275802300620dc4079800709ce010c0a28ac30226007c55f81e70bf227aa021c013005e139c01a85a9006613ac018837101e6196c003866d05ee010c06d80cd030a0e7403c4043806a00cc01784eb0b06001c021809903ba27cc16b8080808700bc2888013006a16a4019803106e203cc003819d1bf61594336865b20fe469c22c403580661594009802f09d6008c01880f3001a001c4b4897309ce25c4089896d0bf2048422c4033802600bc27580230062196c006800712ea16a45888b0519562b1a017c0230062160c009800d000e00bc274803312d225bc4b881310fea126c38d86b30aca25d2019c4e901e6196c00385a900660bd4580804d15ee2c441e58565023500ce1a1814f00ae13a40038035158e2bf4579866307c61fd424d87210e361c0439386b3099e158c7b6812f01260ffc40583c500662b9a01ac34300ae03cc0038565006a2b0422c81e71e9627ba01ac3cb09c642ca017c031029e019c0118013000e00bc2d4803500862c142b283cb09c6054201ac4ed06e203cc32d819d006a03e42478bf90f0d00d62c185f90706014428b804b006a14fc0a489ee80972c440788b12806b0f2c6d38acd13f2079c1d5402f80620034003896f12e625d42b28cc9012225e4025896c8047004c1a1803509d613a40188583001a001c02b86f30046029c4b8896f0fea1c843a98cc512f21bec2d540238686015c27584e906e203cc00385a900462c4c57e80e915e5008e07980070aca008c5808af7005e1fd2011c371000e008c0ff8aee80470dc432d800702da008c57c405789d613a40038ad515a605b456c4035802600c41b880f3029e0d0c32d8007006a051c0a581b90b52067456e8ad909020d5c00f87370f0e079c42c8c0913da2b4c546848e806b004c01880f3001a001c379803509ce015c4b980a712e211d406c810712e9015e27386f3000e16a4031928f151a2534082806d00ae01dc04c4057800e015c056406d963e2c0c585817d163900d600986f300620dc4079865b000e00d42d4806300da2c4c07e8af880db19a4036815f160901b6064804b0a7100d600986f309da00c41b8865b001a001c4b980a7033a19a401a80d90bda25d427b896c806b19a42c180f122fa145c028896c8063004c018803500da001c006811d118614c44b687c9064e029c4b9808309da25c43ce847501b1020e006811d000e1f2419380a70cd2004c32d84e712de03dc1e384b90e3e020c87380e280db160c00385a900da1bcc031853112062404483890901aa037c8ba84e711f9018e2d4800700c6139c0668b1101762c4a066c00701b603345858ae515f60f240ac40cd800e036c07c80cd15da04f457140cd800e0f2408980cd1605036e5848b0102262baa031c00700c62c245888af715d615940484063800e018c5828b1315e62b9c2f480cf878e0062031c65b0aca033c2f49237061e018a067c00716162be40488aec80db16a41a18007029623ec56e8ad9090201b456a80cf15be14c42738ad10e622b4a067c65d2262125a036c1130a6203b201ac03100260d0c00384e9006a16a403688fb15ba2b6456a830b15a202fe1e486a31c4e4702036c0350b5213a4018800709d61bcc7b28903120e242447f851f11f900d62c1800d000e01b2018c583002600340038035006201b608e88c31d06143c339862f0b5500c6003803100da1c5c589406d89d2001c275871700da2c0a026c4e9000e2c4458f8b0109d6)) (q (ReplayFast.packedGroup 6 0x18cc317812507e2016488990b90181005e002801309d2007c11284eb0216001c0ee8dd1002e00a428180d101a6008c00d402983ba13a411280070b46006c0ea8122802f005c0028007005201ec0ee801f044a004c275810b0cea37446ef802500e6030c3248171005900a66138012804b0f1c5704023804618bc60040238026001c0a6849307960f1c2458ae680370014003807b09d20894174802500ea0b0c00d401f8026089400380230b2200a400f8653063222ac0e4803d014a12ba00fc2250026001c01180290b22165c0bf82af0caa02bc18b801f1e4602e410385550111007e00b801309d200140178225000e0abc0bf80b30cea13ac01185a30052164432a83170062027c077859724a2007c085849b0cbe444c01985170aaa02241e283d5087e12dc2fc871b1bb6021c71f403390be36148d740318aae01c4103402989d213ac0118597000e007c00291e106360bfc0bf831f1ba200a428780391e5a157c419402985321a7a011c0070091005e00b800c80270034009801780120402009c00d002619a40148225000e026c0118347044a005c08585a3000e2b6c56c8565012217b456840178b46001c28281271f420d1c56d8ad911f6005c4f6402f800e0d1c56a40298026186c1128007004616ac240800d068e015456c865722da042c6578abd195623ec04a846b0e19008e003834715ad007e09280af058d007618e8aab1e45006623280b11acd005e1b9804e80270014006c0130b520032009c01d002e004c19d833f003229c40068a6b016a299427385a714ce29b40be8138803b004c19d833f00320074533801306760cfc00c8a71002e139c53280b514d50076009833b00320cfc531800d002e169c535811314d90066009833b001a169c00b8019155a2acc2b2801d1502044c0488a9b09ce2a3a00ec00d00260cec00e80190de6297c2d38ab3002e1514003801f011a0e0c54d8cdd0dd213b408b83e30a2237ec4f38267005d007e009833b0032007400f83831535007e00b8013067600641c288f5033a175400e800d0b4e2acc2a28007098a045c1f18cdd0dd213b469885111c2236a402d90870f4a393a00ec01700260cec00685a700322acc086801d1536146408b8665155a044c1f180b715021344046872b070a1ce472988f4803b004c19d800d0b4e00645598007021a005c55685650cca139c54780911502141c00e8ecf0871007602885170cf221643cb401980260cec00685a7002e001c00c8aa9003a2abc2f4801f152a139c54480f10a2e01440678a7a803f11d400b401d80260cec00685a700322aa400b80070de629641c18cdd0dd22a5408b83e3003e2fec65588ee803300641c1800d00260cec00c85a7000e3374374801d00462024193402380260cec00b8117003e0034009833b0b4e205c193401f890215141f1817d1aba02341c2848e803b004c19d8019000e1ba400685a719ba005c2a284ed09021bcc32b801d022e007c478811307c605f44738d5d011a011401b86831cc63ae46fc869e803f004c08b80170902151419d819d1956296c1f18d5d196634c200ec01700260cec4758cab14a9006600c801700260cec00685a7090202d401184e7003e2ad454e801d022602349478a82803f195c2d3801f152e3d2c01f402395162a4400fc5e900fe453a00cc013067600342d380170032023405a802309ce2a2c00f8a9080470074330801f2332146454b401d956a05f454e401980260cec1c2800d0b4e005c2a2801d0a2613b405a8018803b004c19d8385001a169c00b85450902123c05a801d0046139c00cc12915162a441e485e90031008e54b8a9d01ca29da00ec01306760e1400685a7002e151400384c5022e13b407380d11aba0f8c55a805314f9003600b854500260cec0068007004600a406c8481006213b44ad8513022e199c073801d0066259c3348519235202347678f3f12ae123c49e81f91fb634e413b8cf48067004c19d800d0052047401989610f8a0b1441140338b0616aa018c00d002e00a406c80130676139c4ac80b512bd00a6006802300260cec00b85a312c2257c2b28031010a139c4ac8091005100c62d18961022600a688189568047004c19d800d004600a44af8013067600342d18961002e159428389570226024404284e712b100a600680130676230400b80d906ae1cec34584810aea0472011c00d00260cec460811d002e00a4046803101b212041ab873b0d1600748928cab004500c6009833b001a257c009833b001a168c4b08029011a230400b8cc912b2139c0ed402f84a2351a014c00d00260cec4608f3f127a3e1400680d9002e0d5c39b811d00260cec006801d253e32ac334802392a61bcc4b3401780260cec006806909d2005c08e895b022e199c27589590936008c4b085a312be0f2c0148729099a145c01787210e8e22242bd808d0c82140c79f803111822e440ef40319d06409c1c280d6805f004c19d8017001a01a4275895912be13a4831895a8053004c19d800d002e257c03484eb12b213a44ad87430e3a431c44487f512ae02341c288c08047004c19d806909d2003400b895b09d6256424d8667022e0f8c26787290e5a1c743a987f5226623044ab850f070a0234776880101b1005e009833b00d213a419f8017004629ac53384eb02da2992011c0230052004c19d87e300d1) (ReplayFast.packedGroup 4 0x6c0628f1f0aae157469a40138016001400380090006005a005ce4105fa0c640038ee90a360eec00c8707000a000c0038001002625ac1dd801900160e4415a401385fa0c647208ee9000e146c1dd80190e0e002c09b800707720eec0a082fd0a36004a00cc0050046445c27581b880271f7c621400b80020bf418c81dd000a001c1dc8009005630fc0a080f500320fd462f8f112012004c63284710016318a00cc0070772315417e800900060c34630801918be00944bb858507c631940758627014211a40e94025800e000c2d18975004a0f2c91c83c912de25e4947896c80570fec1fb812f1a620064699402998b60fe46be40278bca057473291a4804b000c0b440239c8201c4216401f87aa010475f850d0bba00ea00ec00112e60cfc4ca401b80560ad200bc0010055005619f800d000600044c8401381620faa000c341001a004c1128001002e382400a84eb1ba1005600080171c820bf4003851b000a004c112834709d6042c00d91fb0029006e2368e08802b2b641e587068003004c2748005044a001c76b8061200a3bfc6cf805f1d2a3a647fb9255013a0054013801d00020d1c47d4017800a001c009822509d6042c00f80170036377c1ea802500aa31b41148c748037007c00b813f000a004c2748007044a0b9c1748ea30b46))) (q (q (ReplayFast.packedGroup 3 0x440518d2c8033004c00b8005018a0ad48b481b8802f004c0028007002e13a400180190636089c00d40198032005c0f784e90006490c27583bb056a01746ef80c7003e00040104019802e13a400181d50246006400dc0c51f0e022a00cc001002e000c71c81cb007a237c40384e903aa048c00484eb1cc60a6c1dd850f0036065c78f8557035e06a400c81c1004309b4171401989d2005c00180d9039e072401085ab09fa101470085a10bc2182c00c833f030624fa00cc009000625ac0ad89971336198401340179c1200240018005000e005c27480070032048c9218301063900661dd80071c12002400280030002) (ReplayFast.packedGroup 2 0x145c2a5827d0e6e18f480b400980020024001899f067e03d200cc00123d63b4c08f809d0032440c065806b04da322c09b8d7a8033000406c8ebd0902023a00ac3bb00260c6c04b80c506023b32008c0150215003e3d480050002004c00b800900060074008812d001e0cfc4b8827f12f9004600980030032)) (q (ReplayFast.packedGroup 1 0x136c06e811f065600a404e84fb0a0210cc6c040098006005c002801d0012003c27380110016004c1dd801501de03ec00c82b5032e3c7c0b384a709f6) (ReplayFast.packedGroup 0 0x340038005001e000400980170006002495881b90776025c15a91eb09aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27188 : (runProg 6 (evenMask 217) (s27188,get4 s27188 0) p27188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h94 h95 h100 h109 h114 h123 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s27188 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4262,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u114 114),Z5225,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6271,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,Z2856⟩,⟨⟨Z291,(R Z4532 u114 114),Z291,Z291⟩,⟨Z1103,Z5370,Z1103,Z1103⟩,⟨(R u36 Z2047 36),Z6831,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128)⟩,⟨⟨Z483,Z4959,Z483,Z483⟩,⟨(R u121 Z1271 121),Z5478,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7061,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3656⟩,⟨⟨(R u7 Z719 7),Z5104,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1568,(R Z5632 u114 114),Z1568,Z1568⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7456 u95 95),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4304,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z968,Z5261,Z968,Z968⟩,⟨Z1925,(R Z6722 u95 95),Z1925,Z1925⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4612,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5398,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6885,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3443⟩,⟨⟨(R Z541 u76 76),Z4984,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1341,Z5510,Z1341,Z1341⟩,⟨(R Z2423 u45 45),Z7149,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3712⟩,⟨⟨Z774,Z5138,Z774,Z774⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z5711 u114 114),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R Z2665 u123 123),Z7580,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4349,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1003 116),Z5317,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1971,Z6750,Z1971,Z1971⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 Z343 7),Z4905,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,Z5421,Z1197,Z1197⟩,⟨(R u108 Z2177 108),Z6906,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3531⟩,⟨⟨(R u109 Z629 109),Z5059,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5552,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2446,Z7224,Z2446,Z2446⟩,Z3775⟩,⟨⟨Z811,(R Z5172 u114 114),Z811,Z811⟩,⟨(R u65 Z1704 65),(R Z5775 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2755,(R Z7775 u95 95),Z2755,Z2755⟩,Z4126⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4426,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1070,Z5339,Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z6788,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z421 65),Z4937,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1225,Z5454,Z1225,Z1225⟩,⟨Z2230,Z6941,Z2230,Z2230⟩,Z3596⟩,⟨⟨Z679,Z5083,Z679,Z679⟩,⟨(R u62 Z1504 62),Z5603,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2504 u128 128),Z7284,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3809⟩,⟨⟨Z875,(R Z5202 u114 114),Z875,Z875⟩,⟨Z1765,(R Z5853 u114 114),Z1765,Z1765⟩,Z2825,(R Z4168 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4280,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,Z5231,Z940,Z940⟩,⟨Z1894,Z6331,Z1894,Z1894⟩,Z2862⟩,⟨⟨Z295,Z4556,Z295,Z295⟩,⟨Z1118,(R Z5376 u114 114),Z1118,Z1118⟩,⟨Z2059,Z6838,Z2059,Z2059⟩,Z3331⟩,⟨⟨(R Z487 u76 76),Z4965,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1279 121),Z5491,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7071,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3665⟩,⟨⟨(R u7 Z725 7),Z5111,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z5637,Z1606,Z1606⟩,⟨(R Z2635 u52 52),Z7467,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z972 28),Z5272,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6731,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u71 Z327 71),Z4655,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5403 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z6889,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3458⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4988,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 Z1349 28),(R Z5515 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u109 Z2429 109),Z7188,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3718⟩,⟨⟨Z788,Z5145,Z788,Z788⟩,⟨Z1659,(R Z5719 u114 114),Z1659,Z1659⟩,⟨(R u124 (R u116 Z2710 116) 124),Z7605,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4370,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 Z1012 116),Z5322,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1975,Z6756,Z1975,Z1975⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z363 71),Z4911,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1205,Z5426,Z1205,Z1205⟩,⟨Z2207,Z6918,Z2207,Z2207⟩,Z3547⟩,⟨⟨(R u109 Z641 109),Z5066,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R u28 Z1416 28) u60 60),Z5567,(R (R u28 Z1416 28) u60 60),(R (R u28 Z1416 28) u60 60)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7239 u95 95),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3782⟩,⟨⟨(R u65 Z840 65),Z5177,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1724 36),Z5780,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2766 u125 125),Z7822,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4132⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4434,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,Z5345,Z1075,Z1075⟩,⟨(R u71 Z2013 71),Z6794,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u65 Z428 65),Z4942,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1230,Z5459,Z1230,Z1230⟩,⟨(R u124 (R u108 Z2274 108) 124),Z7011,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3613⟩,⟨⟨Z696,Z5088,Z696,Z696⟩,⟨(R u62 Z1513 62),Z5610,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u57 Z2515 57),(R Z7298 u95 95),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3825⟩,⟨⟨Z883,Z5207,Z883,Z883⟩,⟨Z1805,(R Z5859 u114 114),Z1805,Z1805⟩,Z2830,Z4185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4292 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,Z5237,Z950,Z950⟩,⟨(R u109 Z1902 109),Z6611,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2872⟩,⟨⟨(R u7 Z306 7),Z4570,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),Z5381,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2078 u100 100),(R Z6855 u95 95),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3382⟩,⟨⟨(R Z492 u76 76),Z4972,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1300 28),(R Z5496 u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u126 Z2391 126),Z7077,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3672⟩,⟨⟨(R u71 Z742 71),Z5117,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u28 Z1612 28),(R Z5642 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u116 Z2643 116),Z7505,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4330,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z981 28),(R Z5279 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,Z6735,Z1951,Z1951⟩,Z2920⟩,⟨⟨(R u71 Z331 71),(R Z4675 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z5408,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6894,Z2136,Z2136⟩,Z3503⟩,⟨⟨(R u12 Z557 12),Z5018,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z5520,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨Z2435,Z7195,Z2435,Z2435⟩,Z3754⟩,⟨⟨Z800,Z5152,Z800,Z800⟩,⟨(R u65 Z1689 65),(R Z5742 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2740 u54 54),Z7705,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4394,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z5327,Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z6764,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z367 71),Z4921,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1210,Z5432,Z1210,Z1210⟩,⟨(R Z2214 u44 44),Z6924,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3566⟩,⟨⟨Z653,Z5073,Z653,Z653⟩,⟨Z1469,(R Z5576 u114 114),Z1469,Z1469⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7259 u95 95),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3787⟩,⟨⟨(R u65 Z849 65),Z5186,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z5787,Z1743,Z1743⟩,(R Z2771 u125 125),Z4140⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4448 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,Z5349,Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z6801,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u12 Z444 12),Z4947,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1234,Z5466,Z1234,Z1234⟩,⟨(R u109 Z2325 109),Z7045,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3620⟩,⟨⟨(R Z703 u94 94),Z5093,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1519 62),Z5614,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u121 Z2548 121),Z7400,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3829⟩,⟨⟨Z901,Z5213,Z901,Z901⟩,⟨(R Z1816 u100 100),Z6031,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2839,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4297,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,Z5242,Z961,Z961⟩,⟨(R u109 Z1911 109),Z6717,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2876⟩,⟨⟨(R u71 Z318 71),Z4594,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z5386,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6864,Z2083,Z2083⟩,Z3388⟩,⟨⟨Z519,Z4978,Z519,Z519⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5502,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2407,Z7123,Z2407,Z2407⟩,Z3689⟩,⟨⟨(R u12 Z765 12),Z5122,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1620,Z5647,Z1620,Z1620⟩,⟨Z2651,(R Z7538 u95 95),Z2651,Z2651⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4342,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z993 u52 52),(R Z5300 u114 114),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1960,Z6741,Z1960,Z1960⟩,(R u57 Z2937 57)⟩,⟨⟨(R u7 Z338 7),Z4699,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,Z5414,Z1182,Z1182⟩,⟨(R (R Z2162 u44 44) u46 46),Z6900,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3517⟩,⟨⟨Z599,(R Z5044 u114 114),Z599,Z599⟩,⟨(R u28 Z1396 28),(R Z5545 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u109 Z2440 109),Z7210,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3760⟩,⟨⟨(R Z807 u76 76),Z5158,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1698 65),Z5770,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2746,Z7711,Z2746,Z2746⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4404,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1049,(R Z5334 u114 114),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z6782,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z387,Z4927,Z387,Z387⟩,⟨Z1220,(R Z5437 u114 114),Z1220,Z1220⟩,⟨(R u108 Z2222 108),Z6934,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3585⟩,⟨⟨(R Z674 u46 46),Z5078,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5598,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2489,Z7266,Z2489,Z2489⟩,Z3803⟩,⟨⟨(R u65 Z856 65),Z5194,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5806 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u126 Z2812 126),Z4156⟩⟩,⟨⟨⟨Z267,Z4458,Z267,Z267⟩,⟨Z1088,Z5366,Z1088,Z1088⟩,⟨(R u36 Z2036 36),Z6813,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R Z3232 u64 64)⟩,⟨⟨Z459,Z4952,Z459,Z459⟩,⟨(R u57 Z1248 57),Z5472,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7055,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3649⟩,⟨⟨(R u7 Z710 7),Z5098,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,Z5620,Z1560,Z1560⟩,⟨Z2570,Z7439,Z2570,Z2570⟩,Z3839⟩,⟨⟨(R Z912 u114 114),Z5219,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1825 36),Z6151,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2851,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4274,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5228,Z917,Z917⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6321,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,Z2858⟩,⟨⟨Z292,Z4535,Z292,Z292⟩,⟨Z1106,Z5372,Z1106,Z1106⟩,⟨(R u36 Z2048 36),Z6832,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128)⟩,⟨⟨Z484,(R Z4960 u114 114),Z484,Z484⟩,⟨(R u121 Z1274 121),Z5480,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7063,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3658⟩,⟨⟨(R u7 Z720 7),Z5105,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,Z5633,Z1574,Z1574⟩,⟨Z2613,(R Z7460 u95 95),Z2613,Z2613⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4310,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z5268,Z969,Z969⟩,⟨Z1928,Z6723,Z1928,Z1928⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z324 71),(R Z4650 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z5399,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6886,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3446⟩,⟨⟨(R Z543 u76 76),(R Z4985 u114 114),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1342 28),Z5511,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R Z2425 u45 45),Z7153,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3713⟩,⟨⟨(R u12 Z776 12),Z5139,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5712,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u124 (R u116 Z2697 116) 124),Z7583,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4350,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 Z1006 116),Z5318,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1972,Z6751,Z1972,Z1972⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z344 7),Z4906,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1200,Z5422,Z1200,Z1200⟩,⟨(R Z2187 u122 122),Z6909,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3534⟩,⟨⟨Z631,Z5060,Z631,Z631⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5553 u114 114),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2452,Z7227,Z2452,Z2452⟩,Z3776⟩,⟨⟨(R u1 Z814 1),Z5173,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R Z5776 u114 114),Z1706,Z1706⟩,⟨Z2757,(R Z7777 u95 95),Z2757,Z2757⟩,Z4127⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4429,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1072,Z5341,Z1072,Z1072⟩,⟨(R u71 Z2007 71),Z6790,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z422 65),Z4938,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1226,Z5455,Z1226,Z1226⟩,⟨Z2233,Z6963,Z2233,Z2233⟩,Z3609⟩,⟨⟨Z683,Z5084,Z683,Z683⟩,⟨(R u62 Z1507 62),Z5605,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2507,Z7293,Z2507,Z2507⟩,Z3822⟩,⟨⟨Z877,Z5203,Z877,Z877⟩,⟨(R u36 Z1773 36),(R Z5854 u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2826,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4286,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,Z5232,Z942,Z942⟩,⟨(R Z1897 u45 45),Z6359,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2863⟩,⟨⟨Z296,Z4562,Z296,Z296⟩,⟨Z1121,Z5377,Z1121,Z1121⟩,⟨Z2070,(R Z6848 u95 95),Z2070,Z2070⟩,Z3335⟩,⟨⟨(R Z488 u76 76),Z4966,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1280 121),Z5493,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2386 126),(R Z7073 u95 95),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3666⟩,⟨⟨(R u71 Z733 71),Z5112,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u28 Z1607 28),(R Z5638 u114 114),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R Z2637 u52 52),Z7469,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4319,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z975 28),Z5273,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6732,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2914⟩,⟨⟨(R u71 Z328 71),Z4662,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z5404 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z6890,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3491⟩,⟨⟨(R u12 Z551 12),Z4990,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1358,Z5516,Z1358,Z1358⟩,⟨(R u109 Z2430 109),Z7191,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3719⟩,⟨⟨Z794,Z5147,Z794,Z794⟩,⟨(R u1 Z1663 1),(R Z5732 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R (R Z2715 u100 100) u114 114) 116),Z7607,(R u116 (R (R Z2715 u100 100) u114 114) 116),(R u116 (R (R Z2715 u100 100) u114 114) 116)⟩,Z4068⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4380,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 Z1015 116),Z5323,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1976,Z6757,Z1976,Z1976⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z364 71),Z4912,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1206,Z5427,Z1206,Z1206⟩,⟨(R Z2210 u44 44),Z6919,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3548⟩,⟨⟨(R u109 Z644 109),Z5068,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1447,Z5569,Z1447,Z1447⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7240,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3783⟩,⟨⟨(R u65 Z843 65),(R Z5179 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1726 36),Z5782,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2767 u125 125),Z4135⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4441,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5346 u114 114),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6795,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u65 Z430 65),Z4943,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1231,Z5461,Z1231,Z1231⟩,⟨(R u124 (R u108 Z2280 108) 124),Z7037,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3614⟩,⟨⟨(R Z699 u94 94),Z5089,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1515 62),(R Z5611 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2518 57),Z7299,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3826⟩,⟨⟨Z885,Z5208,Z885,Z885⟩,⟨(R Z1813 u100 100),(R Z5861 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2832,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4294,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,Z5238,Z952,Z952⟩,⟨Z1903,Z6713,Z1903,Z1903⟩,Z2873⟩,⟨⟨(R u7 Z309 7),Z4571,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u94 94),Z5383,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2079 u100 100),Z6856,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3384⟩,⟨⟨(R u12 Z497 12),(R Z4973 u114 114),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u28 Z1302 28),(R Z5498 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2393 126),Z7087,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3675⟩,⟨⟨(R u71 Z746 71),Z5118,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,Z5643,Z1614,Z1614⟩,⟨(R u116 Z2645 116),Z7514,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4332,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,Z5282,Z982,Z982⟩,⟨Z1952,Z6737,Z1952,Z1952⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z332 71),(R Z4682 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z5409,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6895,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3505⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z5020,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R (R Z1391 u92 92) u123 123),Z5535,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2437,Z7197,Z2437,Z2437⟩,Z3756⟩,⟨⟨Z804,Z5153,Z804,Z804⟩,⟨(R u65 Z1692 65),(R Z5755 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2741 u54 54),Z7706,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z4084⟩⟩,⟨⟨⟨Z141,Z4396,Z141,Z141⟩,⟨Z1041,Z5330,Z1041,Z1041⟩,⟨(R u7 Z1986 7),Z6779,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z368 71),Z4922,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1213,Z5433,Z1213,Z1213⟩,⟨(R u108 Z2217 108),Z6925,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3568⟩,⟨⟨Z654,Z5074,Z654,Z654⟩,⟨Z1470,Z5580,Z1470,Z1470⟩,⟨Z2484,(R Z7260 u95 95),Z2484,Z2484⟩,Z3789⟩,⟨⟨(R u65 Z851 65),Z5187,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R Z5802 u114 114),Z1756,Z1756⟩,(R u126 Z2800 126),Z4150⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4450,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1081,Z5351,Z1081,Z1081⟩,⟨(R u71 Z2022 71),Z6807,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u12 Z452 12),Z4948,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1235,(R Z5467 u114 114),Z1235,Z1235⟩,⟨(R u109 Z2330 109),Z7046,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3644⟩,⟨⟨(R Z704 u94 94),Z5095,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 Z1520 62),Z5616,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2550 121),Z7404,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3830⟩,⟨⟨Z904,Z5215,Z904,Z904⟩,⟨Z1817,Z6111,Z1817,Z1817⟩,Z2848,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4298,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z964,Z5243,Z964,Z964⟩,⟨(R u109 Z1914 109),Z6718,(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2878⟩,⟨⟨(R u71 Z319 71),Z4596,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z5387,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6869,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3390⟩,⟨⟨Z535,Z4980,Z535,Z535⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5503,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2408,Z7145,Z2408,Z2408⟩,Z3707⟩,⟨⟨(R u12 Z770 12),Z5123,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u28 Z1623 28),Z5649,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2652,Z7539,Z2652,Z2652⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4344,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z997,Z5313,Z997,Z997⟩,⟨Z1962,Z6743,Z1962,Z1962⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z340 7),Z4700,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,Z5416,Z1191,Z1191⟩,⟨(R u108 Z2166 108),Z6901,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3519⟩,⟨⟨(R Z621 u45 45),(R Z5046 u114 114),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5546,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u109 Z2441 109),Z7216,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3761⟩,⟨⟨Z808,(R Z5159 u114 114),Z808,Z808⟩,⟨(R u65 Z1700 65),Z5771,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2748,Z7713,Z2748,Z2748⟩,Z4103⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4408,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1051,Z5335,Z1051,Z1051⟩,⟨(R u7 Z1993 7),(R Z6784 u95 95),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u1 Z398 1),(R Z4931 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1221,Z5438,Z1221,Z1221⟩,⟨(R u108 Z2224 108),(R Z6937 u95 95),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3589⟩,⟨⟨(R Z676 u46 46),Z5079,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5599,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u108 Z2491 108),Z7267,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3805⟩,⟨⟨Z859,Z5195,Z859,Z859⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5839 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u126 Z2813 126),Z4162⟩⟩,⟨⟨⟨Z269,Z4466,Z269,Z269⟩,⟨(R Z1098 u54 54),(R Z5367 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u36 Z2041 36),Z6815,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R Z3233 u64 64)⟩,⟨⟨Z472,Z4953,Z472,Z472⟩,⟨(R u121 Z1265 121),Z5474,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7056,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3651⟩,⟨⟨(R u7 Z713 7),Z5099,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1563,Z5621,Z1563,Z1563⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7453 u95 95),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3840⟩,⟨⟨(R Z913 u114 114),Z5221,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1831 36),Z6205,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2852,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4276,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,(R Z5229 u114 114),Z926,Z926⟩,⟨Z1871,Z6323,Z1871,Z1871⟩,Z2859⟩,⟨⟨Z293,Z4540,Z293,Z293⟩,⟨Z1114,Z5373,Z1114,Z1114⟩,⟨(R u36 Z2049 36),Z6834,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3319⟩,⟨⟨Z485,Z4961,Z485,Z485⟩,⟨(R u121 Z1276 121),(R Z5488 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7068,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3661⟩,⟨⟨(R u7 Z722 7),Z5108,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1578,Z5634,Z1578,Z1578⟩,⟨Z2632,Z7461,Z2632,Z2632⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4316,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z5270,Z970,Z970⟩,⟨Z1931,Z6725,Z1931,Z1931⟩,(R u116 Z2905 116)⟩,⟨⟨(R u71 Z325 71),(R Z4652 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5400,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z6887,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3454⟩,⟨⟨(R Z544 u76 76),Z4986,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1346 28),Z5512,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2426,Z7158,Z2426,Z2426⟩,Z3715⟩,⟨⟨(R u12 Z777 12),Z5141,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5713,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2699 116),(R Z7597 u95 95),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4358,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1008,Z5320,Z1008,Z1008⟩,⟨Z1973,Z6753,Z1973,Z1973⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z361 71),Z4907,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1203,Z5424,Z1203,Z1203⟩,⟨Z2189,Z6911,Z2189,Z2189⟩,Z3545⟩,⟨⟨(R u109 Z632 109),Z5062,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5558,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2454,(R Z7229 u95 95),Z2454,Z2454⟩,Z3778⟩,⟨⟨(R u1 Z817 1),Z5174,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z5778 u114 114),Z1712,Z1712⟩,⟨Z2758,(R Z7781 u95 95),Z2758,Z2758⟩,Z4128⟩⟩,⟨⟨⟨Z194,Z4430,Z194,Z194⟩,⟨Z1073,Z5342,Z1073,Z1073⟩,⟨(R u71 Z2010 71),Z6792,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z424 65),Z4939,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1228,Z5457,Z1228,Z1228⟩,⟨(R Z2241 u123 123),Z6966,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3610⟩,⟨⟨Z689,Z5085,Z689,Z689⟩,⟨(R u62 Z1509 62),Z5607,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2509 57),Z7294,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨Z879,Z5204,Z879,Z879⟩,⟨Z1791,(R Z5856 u114 114),Z1791,Z1791⟩,Z2827,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4287,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,Z5234,Z943,Z943⟩,⟨Z1898,(R Z6457 u95 95),Z1898,Z1898⟩,Z2864⟩,⟨⟨Z297,Z4564,Z297,Z297⟩,⟨(R Z1123 u94 94),Z5378,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2072,(R Z6849 u95 95),Z2072,Z2072⟩,Z3341⟩,⟨⟨(R Z489 u76 76),Z4968,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1288,(R Z5494 u114 114),Z1288,Z1288⟩,⟨(R u126 Z2388 126),Z7074,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3670⟩,⟨⟨(R u71 Z736 71),Z5114,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1608,(R Z5639 u114 114),Z1608,Z1608⟩,⟨(R u116 Z2640 116),Z7490,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,Z5274,Z976,Z976⟩,⟨(R (R Z1949 u46 46) u54 54),Z6733,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u71 Z329 71),Z4670,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z5405 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6892 u95 95),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3500⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z5015 u114 114),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1381,Z5517,Z1381,Z1381⟩,⟨(R u109 Z2431 109),(R Z7193 u95 95),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3721⟩,⟨⟨Z798,Z5150,Z798,Z798⟩,⟨(R u1 Z1666 1),(R Z5738 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2719,Z7613,Z2719,Z2719⟩,Z4070⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4384,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1017 u92 92),Z5324,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1977,Z6759,Z1977,Z1977⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z365 71),Z4914,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1207,Z5428,Z1207,Z1207⟩,⟨(R Z2212 u44 44),Z6920,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3550⟩,⟨⟨Z646,Z5069,Z646,Z646⟩,⟨Z1449,(R Z5573 u114 114),Z1449,Z1449⟩,⟨(R (R Z2478 u46 46) u64 64),Z7243,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3784⟩,⟨⟨(R u65 Z845 65),(R Z5180 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1728 36),Z5783,(R u36 Z1728 36),(R u36 Z1728 36)⟩,(R Z2769 u125 125),Z4136⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4443,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5347,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6798,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z436,Z4945,Z436,Z436⟩,⟨Z1232,Z5463,Z1232,Z1232⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7038,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3615⟩,⟨⟨(R Z701 u94 94),Z5091,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 Z1516 62),Z5612,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2544 121),Z7300,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3827⟩,⟨⟨Z892,Z5209,Z892,Z892⟩,⟨(R Z1814 u100 100),Z5870,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2834,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4295,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,Z5240,Z956,Z956⟩,⟨(R u109 Z1905 109),Z6715,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2874⟩,⟨⟨(R u7 Z315 7),Z4578,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1128 u94 94),(R Z5384 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2081 u100 100),Z6857,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3385⟩,⟨⟨(R u12 Z500 12),Z4975,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1313,Z5499,Z1313,Z1313⟩,⟨(R u126 Z2394 126),Z7110,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3677⟩,⟨⟨(R u71 Z749 71),Z5120,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u28 Z1617 28),Z5644,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u116 Z2646 116),Z7515,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4334,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z984 28),(R Z5292 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1953,(R Z6739 u95 95),Z1953,Z1953⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z333 71),(R Z4684 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z5411,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6896,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3506⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5036 u114 114),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z5541,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R u109 Z2438 109),Z7203,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3758⟩,⟨⟨(R Z805 u76 76),Z5154,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5768 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2743 u54 54),Z7707,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z4088⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z4400 u114 114),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1044,Z5331,Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z6780,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z369 71),Z4923,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1217,Z5434,Z1217,Z1217⟩,⟨(R u108 Z2219 108),Z6927,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3570⟩,⟨⟨Z657,Z5075,Z657,Z657⟩,⟨Z1472,Z5581,Z1472,Z1472⟩,⟨(R u108 Z2485 108),(R Z7264 u95 95),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3791⟩,⟨⟨(R u65 Z853 65),Z5191,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5803 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u126 Z2806 126),Z4152⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4451,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z5363,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z6810,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3211⟩,⟨⟨(R u12 Z453 12),Z4949,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u57 Z1239 57),Z5468,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u109 Z2332 109),Z7048,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3645⟩,⟨⟨Z705,(R Z5096 u114 114),Z705,Z705⟩,⟨Z1554,Z5618,Z1554,Z1554⟩,⟨(R u121 Z2551 121),Z7415,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3831⟩,⟨⟨Z907,(R Z5216 u114 114),Z907,Z907⟩,⟨(R u36 Z1819 36),Z6115,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2849,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4299,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,Z5244,Z966,Z966⟩,⟨Z1920,Z6719,Z1920,Z1920⟩,Z2888⟩,⟨⟨(R u71 Z320 71),Z4602,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z5389,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),Z6875,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3425⟩,⟨⟨Z538,Z4981,Z538,Z538⟩,⟨(R (R Z1339 u94 94) u122 122),Z5505,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2409,Z7146,Z2409,Z2409⟩,Z3708⟩,⟨⟨(R u12 Z771 12),Z5124,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1630 u64 64),Z5651,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2655,Z7541,Z2655,Z2655⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4346 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,Z5314,Z999,Z999⟩,⟨Z1968,Z6745,Z1968,Z1968⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z341 7),Z4707,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1193,Z5418,Z1193,Z1193⟩,⟨(R u108 Z2173 108),Z6903,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3524⟩,⟨⟨(R Z625 u45 45),Z5057,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1399 28),Z5548,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u109 Z2443 109),Z7219,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3762⟩,⟨⟨(R Z809 u76 76),Z5162,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1701 65),Z5773,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2749,(R Z7769 u95 95),Z2749,Z2749⟩,Z4112⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4412,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1058,Z5336,Z1058,Z1058⟩,⟨(R u7 Z1995 7),Z6785,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z415 65),Z4932,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,Z5440,Z1222,Z1222⟩,⟨Z2226,Z6938,Z2226,Z2226⟩,Z3591⟩,⟨⟨(R Z677 u46 46),Z5081,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5601,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2493 108),Z7273,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3806⟩,⟨⟨Z864,Z5198,Z864,Z864⟩,⟨(R Z1763 u114 114),(R Z5840 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u126 Z2818 126),Z4164⟩⟩,⟨⟨⟨Z288,Z4516,Z288,Z288⟩,⟨(R Z1100 u54 54),Z5368,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u36 Z2042 36),Z6818,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R Z3234 u64 64)⟩,⟨⟨Z473,Z4956,Z473,Z473⟩,⟨(R u121 Z1268 121),(R Z5475 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7059 u95 95),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3653⟩,⟨⟨(R u7 Z714 7),Z5101,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1565,Z5622,Z1565,Z1565⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7454 u95 95),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3854⟩,⟨⟨(R Z914 u114 114),Z5222,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z6215,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,Z2853,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4278,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,Z5230,Z938,Z938⟩,⟨(R Z1893 u45 45),Z6329,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2860⟩,⟨⟨Z294,Z4544,Z294,Z294⟩,⟨Z1115,Z5375,Z1115,Z1115⟩,⟨Z2054,Z6836,Z2054,Z2054⟩,Z3326⟩,⟨⟨Z486,Z4963,Z486,Z486⟩,⟨(R u121 Z1277 121),Z5489,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7070,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),(R Z5109 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1579,Z5635,Z1579,Z1579⟩,⟨(R Z2634 u52 52),Z7463,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,(R Z5271 u114 114),Z971,Z971⟩,⟨Z1937,Z6726,Z1937,Z1937⟩,(R u116 Z2910 116)⟩,⟨⟨(R u71 Z326 71),Z4654,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),Z5402,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6888,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3456⟩,⟨⟨Z545,Z4987,Z545,Z545⟩,⟨(R u28 Z1347 28),Z5514,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u109 Z2428 109),Z7173,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3716⟩,⟨⟨Z787,(R Z5142 u114 114),Z787,Z787⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5714,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u124 (R u116 Z2701 116) 124),(R Z7600 u95 95),(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z4060⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4366,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 Z1009 116),(R Z5321 u114 114),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1974,(R Z6755 u95 95),Z1974,Z1974⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z362 71),Z4908,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1204,(R Z5425 u114 114),Z1204,Z1204⟩,⟨Z2202,Z6912,Z2202,Z2202⟩,Z3546⟩,⟨⟨(R u109 Z635 109),Z5063,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5566 u114 114),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2463,Z7231,Z2463,Z2463⟩,Z3780⟩,⟨⟨(R u1 Z823 1),Z5175,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1723 36),Z5779,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2761,(R Z7790 u95 95),Z2761,Z2761⟩,Z4130⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4431,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,Z5343,Z1074,Z1074⟩,⟨(R u71 Z2012 71),Z6793,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z427 65),Z4941,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1229,(R Z5458 u114 114),Z1229,Z1229⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z7008 u95 95),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3611⟩,⟨⟨Z691,Z5087,Z691,Z691⟩,⟨(R u62 Z1510 62),Z5608,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2512 57),Z7295,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3824⟩,⟨⟨Z882,Z5205,Z882,Z882⟩,⟨Z1802,(R Z5857 u114 114),Z1802,Z1802⟩,Z2828,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4288,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z945,Z5236,Z945,Z945⟩,⟨(R u109 Z1899 109),Z6603,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2868⟩,⟨⟨Z298,(R Z4568 u114 114),Z298,Z298⟩,⟨(R Z1124 u94 94),Z5379,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2077 u100 100),(R Z6851 u95 95),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3375⟩,⟨⟨(R Z490 u76 76),Z4969,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1299 28),(R Z5495 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u126 Z2390 126),Z7075,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3671⟩,⟨⟨(R u71 Z740 71),Z5116,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u28 Z1611 28),(R Z5640 u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u116 Z2642 116),Z7496,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4328,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z978 28),Z5276,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6734,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u116 Z2917 116)⟩,⟨⟨(R u71 Z330 71),(R Z4674 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z5407 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6893,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3501⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5016,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z5518,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨Z2433,Z7194,Z2433,Z2433⟩,Z3722⟩,⟨⟨Z799,(R Z5151 u114 114),Z799,Z799⟩,⟨(R u1 Z1672 1),(R Z5740 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,(R Z7659 u95 95),Z2735,Z2735⟩,Z4080⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4388,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z5326,Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z6761,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z366 71),(R Z4915 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1209,Z5430,Z1209,Z1209⟩,⟨(R Z2213 u44 44),(R Z6923 u95 95),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3564⟩,⟨⟨Z652,Z5072,Z652,Z652⟩,⟨Z1461,(R Z5574 u114 114),Z1461,Z1461⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7257 u95 95),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3786⟩,⟨⟨(R u65 Z847 65),(R Z5182 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z5785,Z1729,Z1729⟩,(R Z2770 u125 125),Z4138⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4446 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1078,Z5348,Z1078,Z1078⟩,⟨(R u71 Z2019 71),Z6799,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z440,(R Z4946 u114 114),Z440,Z440⟩,⟨Z1233,Z5464,Z1233,Z1233⟩,⟨(R u109 Z2323 109),(R Z7044 u95 95),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3617⟩,⟨⟨(R Z702 u94 94),Z5092,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1518 62),Z5613,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 Z2547 121),Z7302,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3828⟩,⟨⟨Z895,Z5212,Z895,Z895⟩,⟨(R Z1815 u100 100),Z6029,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2836,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4296,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z958,(R Z5241 u114 114),Z958,Z958⟩,⟨(R u109 Z1908 109),Z6716,(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z2875⟩,⟨⟨(R u7 Z317 7),Z4580,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5385,Z1129,Z1129⟩,⟨(R Z2082 u100 100),Z6858,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3386⟩,⟨⟨(R u12 Z503 12),Z4976,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1322,Z5500,Z1322,Z1322⟩,⟨Z2401,Z7120,Z2401,Z2401⟩,Z3679⟩,⟨⟨Z758,(R Z5121 u114 114),Z758,Z758⟩,⟨(R u28 Z1618 28),Z5646,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u116 Z2649 116),Z7517,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4336,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z987 28),Z5297,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1956,Z6740,Z1956,Z1956⟩,(R u57 Z2936 57)⟩,⟨⟨Z334,Z4695,Z334,Z334⟩,⟨(R u71 Z1174 71),Z5412,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2161 u46 46),Z6898,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3510⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5041,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R Z1393 u95 95) u123 123),Z5544,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u109 Z2439 109),Z7204,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3759⟩,⟨⟨(R Z806 u76 76),Z5156,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1695 65),Z5769,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2744 u54 54),Z7709,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z4096⟩⟩,⟨⟨⟨Z179,Z4403,Z179,Z179⟩,⟨Z1046,Z5333,Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z6781,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z370 71),Z4924,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1219,Z5436,Z1219,Z1219⟩,⟨(R u108 Z2220 108),Z6932,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3583⟩,⟨⟨Z663,Z5077,Z663,Z663⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5583,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u108 Z2487 108),Z7265,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3801⟩,⟨⟨(R u65 Z854 65),Z5193,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u100 100),(R Z5804 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 Z2807 126),Z4154⟩⟩,⟨⟨⟨Z247,Z4454,Z247,Z247⟩,⟨Z1087,Z5364,Z1087,Z1087⟩,⟨Z2030,Z6811,Z2030,Z2030⟩,Z3231⟩,⟨⟨(R u12 Z456 12),Z4951,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u57 Z1242 57),Z5470,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u109 Z2336 109),Z7054,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3647⟩,⟨⟨(R u7 Z707 7),Z5097,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,(R Z5619 u114 114),Z1557,Z1557⟩,⟨(R Z2556 u114 114),(R Z7435 u95 95),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3833⟩,⟨⟨Z911,Z5217,Z911,Z911⟩,⟨(R u36 Z1822 36),Z6143,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2850,(R Z4232 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4300,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,Z5246,Z967,Z967⟩,⟨Z1924,Z6720,Z1924,Z1924⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4610,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5397 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z6884,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3427⟩,⟨⟨(R Z540 u76 76),Z4982,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5507,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2420,Z7147,Z2420,Z2420⟩,Z3710⟩,⟨⟨Z773,Z5126,Z773,Z773⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z5710,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨Z2658,Z7573,Z2658,Z2658⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4348 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1000 116),Z5316,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1969,Z6749,Z1969,Z1969⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z342 7),Z4904,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1195,Z5420,Z1195,Z1195⟩,⟨(R u108 Z2175 108),Z6905,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3525⟩,⟨⟨Z626,Z5058,Z626,Z626⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5550,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2444,Z7222,Z2444,Z2444⟩,Z3763⟩,⟨⟨(R Z810 u76 76),Z5164,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5774 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2751,(R Z7771 u95 95),Z2751,Z2751⟩,Z4124⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4420,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1067,Z5337,Z1067,Z1067⟩,⟨(R u7 Z1996 7),Z6786,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z418 65),Z4934,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,Z5442,Z1223,Z1223⟩,⟨Z2228,Z6939,Z2228,Z2228⟩,Z3594⟩,⟨⟨(R Z678 u46 46),(R Z5082 u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5602 u114 114),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u108 Z2498 108),Z7278,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3808⟩,⟨⟨Z871,Z5201,Z871,Z871⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5842 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R Z2821 u114 114),(R Z4166 u114 114)⟩⟩,⟨⟨⟨Z289,Z4520,Z289,Z289⟩,⟨(R Z1101 u54 54),Z5369,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2044,(R Z6830 u95 95),Z2044,Z2044⟩,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z476,Z4957,Z476,Z476⟩,⟨(R u121 Z1270 121),Z5476,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7060,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3654⟩,⟨⟨(R u7 Z716 7),Z5102,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1566,Z5624,Z1566,Z1566⟩,⟨(R Z2585 u54 54),(R Z7455 u95 95),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3861⟩,⟨⟨(R Z915 u114 114),Z5224,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6269,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,Z2855,Z4260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27188 ok27188)
