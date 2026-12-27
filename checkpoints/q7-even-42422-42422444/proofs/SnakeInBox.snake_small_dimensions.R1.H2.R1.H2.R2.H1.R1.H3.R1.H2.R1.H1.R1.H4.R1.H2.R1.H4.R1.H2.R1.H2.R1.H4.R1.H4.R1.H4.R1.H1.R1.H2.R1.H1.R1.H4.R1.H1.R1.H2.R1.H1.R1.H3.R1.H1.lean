import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37986 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080734260) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 8855355984270085161004) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 8634112179761805312100) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857655943338) (lf 7674701303260138422298) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 385041) (lf 1008926172627337306) (lf 385041) (lf 385041)) (node (lf 8633859947400709554314) (lf 8412724202890844700724) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353741) (lf 972881982243979272) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577650871) (lf 999890383049900068) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339658901) (lf 6715425576528734748700) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550856883) (lf 123158993305676) (lf 12550856883) (lf 12550856883)) (node (lf 6107521051) (lf 1044928581433901068) (lf 6107521051) (lf 6107521051)) (node (lf 3260711) (lf 7010555475006696325162) (lf 3260711) (lf 3260711))) (node (node (lf 981870491076804746) (lf 8634112140179386712092) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015911309487) (lf 8634103159368411021388) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007331) (lf 6272586621870053474326) (lf 15504007331) (lf 15504007331)) (node (lf 3441003) (lf 8191291221909447508030) (lf 3441003) (lf 3441003)))) (node (node (node (lf 872488965) (lf 12483387450) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 8634085127377715462188) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 5903633718300100444168) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090831) (lf 1071975468905644058) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1140957193) (lf 9150359763266782461976) (lf 1140957193) (lf 1140957193)) (node (lf 11812577420) (lf 117659958689846) (lf 11812577420) (lf 11812577420)) (node (lf 5704933445) (lf 8781559980984648679432) (lf 5704933445) (lf 5704933445)) (node (lf 16644964576) (lf 127555160375332) (lf 16644964576) (lf 16644964576))) (node (node (lf 100615582834835) (lf 9150404801462079504412) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691405351) (lf 125358687682646) (lf 3691405351) (lf 3691405351)) (node (lf 630813) (lf 1044942875085275148) (lf 630813) (lf 630813)) (node (lf 3522869) (lf 7674755355251759988778) (lf 3522869) (lf 3522869))) (node (node (lf 86321998758028) (lf 100066832859176) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 8486484175180238897236) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 7453232285785140805654) (lf 61029808136231) (lf 61029808136231)) (node (lf 3252619) (lf 999917877686157380) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 15033171975) (lf 1122313) (lf 1122313)) (node (lf 2751766537) (lf 112162266251316) (lf 2751766537) (lf 2751766537)) (node (lf 5436465223) (lf 7453205256490795139080) (lf 5436465223) (lf 5436465223)) (node (lf 16175194345) (lf 972874287273082912) (lf 16175194345) (lf 16175194345))) (node (node (lf 11879587985) (lf 123155503644696) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 8412670160794827784246) (lf 12819226795) (lf 12819226795)) (node (lf 122610110881991) (lf 7231799293808627335180) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293453) (lf 118761215098916) (lf 3293453) (lf 3293453))) (node (node (lf 18143619751945) (lf 7822338307344378200092) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691421737) (lf 126459138850916) (lf 3691421737) (lf 3691421737)) (node (lf 123160269373654) (lf 7010438369321756573716) (lf 123160269373654) (lf 123160269373654)) (node (lf 3457347) (lf 7453367408067613327408) (lf 3457347) (lf 3457347))) (node (node (lf 87046200935750735069642768) (lf 8855355982071061905448) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125358017388738) (lf 8855491114249139077204) (lf 125358017388738) (lf 125358017388738)) (node (lf 9076870068535266394310) (lf 7305793441184017317910) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539327) (lf 1071984267951456326) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1400971) (lf 16644104312) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 9150503893848021368884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 7674593206973476683784) (lf 16040714439) (lf 16040714439)) (node (lf 16510632114) (lf 7674755349754201849888) (lf 16510632114) (lf 16510632114))) (node (node (lf 46732801122323) (lf 8265123213309972791320) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030833297) (lf 136351925076026) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509721) (lf 7453205258689818394636) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195163) (lf 1044939578295173158) (lf 3195163) (lf 3195163))) (node (node (lf 972861642219094152) (lf 8412679153700431380508) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1414164371814629418) (lf 9150539935839179931724) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101272225) (lf 7010528441314304147476) (lf 15101272225) (lf 15101272225)) (node (lf 3277151) (lf 7674728344649111994430) (lf 3277151) (lf 3277151))) (node (node (lf 2885984291) (lf 6715425585324827770924) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575395639430) (lf 9150593986731289870426) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465828) (lf 765696601867190298) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 981870490002604060)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008905281906409524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 8412670155297269645356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314784459) (lf 9150666050922397696102) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 7453367395972985421850) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81605370723245044590002182) (lf 1117019160754192486) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 9150611980239078457396) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 7453367386077380771848) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130777) (lf 909820588183601188) (lf 16712130777) (lf 16712130777))) (node (node (lf 810733705035423890) (lf 8264952078723155656732) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12550824083) (lf 131955086458956) (lf 12550824083) (lf 12550824083)) (node (lf 14899962010) (lf 972874285930905612) (lf 14899962010) (lf 14899962010)) (node (lf 3195179) (lf 1044931881982099498) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 9150666010240467468316) (lf 1286173) (lf 1286173)) (node (lf 12819284142) (lf 9150621000632472748108) (lf 12819284142) (lf 12819284142)) (node (lf 1876069) (lf 7231844335302459260950) (lf 1876069) (lf 1876069)) (node (lf 3342703) (lf 127557845893182) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409392645) (lf 13691314252) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 9150620983040286703660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 7231799291609604079624) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994799) (lf 118757993512992) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473609) (lf 100065759117336) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (node (lf 14497259716) (lf 999917873659625480) (lf 14497259716) (lf 14497259716)) (node (lf 3293443) (lf 118760006991908) (lf 3293443) (lf 3293443))) (node (node (lf 819738705199775878) (lf 8633913981795782049820) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3691307031) (lf 136353804124246) (lf 3691307031) (lf 3691307031)) (node (lf 53332690034767) (lf 8781541968785162420236) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309881) (lf 8781559999676346351658) (lf 3309881) (lf 3309881))) (node (node (lf 4228128799) (lf 112161460944936) (lf 4228128799) (lf 4228128799)) (node (lf 46734412128323) (lf 8412724220483030745172) (lf 46734412128323) (lf 46734412128323)) (node (lf 13208400242012120989734) (lf 6494019608349008805910) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3449251) (lf 7674755370644922777670) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001391241) (lf 15301927012) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402121) (lf 123157382692916) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449731147) (lf 1044923083607244808) (lf 7449731147) (lf 7449731147)) (node (lf 132507191877809) (lf 7305766425083811184672) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 131951596797976) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 9150548930943806783542) (lf 16040583343) (lf 16040583343)) (node (lf 119311441649815) (lf 8781325796003048243212) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 127558247759908) (lf 3260687) (lf 3260687))) (node (node (lf 88520954929301) (lf 8412634117704157593628) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120623145) (lf 128658296356966) (lf 8120623145) (lf 8120623145)) (node (lf 1843297) (lf 7453178241490100633620) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 7674755358550294872112) (lf 3162443) (lf 3162443))) (node (node (lf 10625756950164750401552) (lf 8265096200508301541416) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6912794691) (lf 8634058128869695373398) (lf 6912794691) (lf 6912794691)) (node (lf 9076870068535266164902) (lf 7674737329858134196246) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 10200743947) (lf 1044957172897398858) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 81000833945388945089052676) (lf 981896878281670732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 8855392017465150701620) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465229) (lf 7453250292487068925960) (lf 5436465229) (lf 5436465229)) (node (lf 8121147479) (lf 972891879459389472) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 8634112137980363456536) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855234388183685070992) (lf 8412670162993851039802) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136903762026649) (lf 891789696731217932) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178785) (lf 8191246172719034187814) (lf 3178785) (lf 3178785))) (node (node (lf 32437673631771) (lf 8486484144393913319452) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 8855401037858544992332) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 7453340371076686266388) (lf 6913040483) (lf 6913040483)) (node (lf 3375461) (lf 8781532989073698357310) (lf 3375461) (lf 3375461))) (node (node (lf 15235080355) (lf 8855247897879028072492) (lf 15235080355) (lf 15235080355)) (node (lf 4765294601) (lf 9150639022727563657306) (lf 4765294601) (lf 4765294601)) (node (lf 1117024664621449384) (lf 972868789312208922) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 1116978478823964700)))) (node (node (node (node (lf 1597575) (lf 12214919222) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 8043744281021662281772) (lf 96218610196643) (lf 96218610196643)) (node (lf 129207314768067) (lf 7453115184498247565320) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584211023) (lf 972888580521803802) (lf 7584211023) (lf 7584211023))) (node (node (lf 1695889) (lf 8043483061248158040088) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 8855491096656953032756) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898653840) (lf 7453376393276635529224) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7449862207) (lf 1071950177184858148) (lf 7449862207) (lf 7449862207))) (node (node (lf 954862087519273109) (lf 7527091322972686172188) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3557187605) (lf 123159530176596) (lf 3557187605) (lf 3557187605)) (node (lf 745557) (lf 7305766414088694906892) (lf 745557) (lf 745557)) (node (lf 3457325) (lf 8191210146121038413866) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 8264916056523206393896) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 8043744303011894837332) (lf 5570617411) (lf 5570617411)) (node (lf 195719848296484) (lf 8191075027137100775446) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457393) (lf 972886384317087812) (lf 3457393) (lf 3457393)))) (node (node (node (lf 73735) (lf 14228185172) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 100067638165556) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 972859992011096072) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317913600174) (lf 7453232291282698944544) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5436219409) (lf 8412535036313332006936) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 7822338321638029361206) (lf 4228243495) (lf 4228243495)) (node (lf 118761551593620) (lf 1071984263790706696) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211529) (lf 909834881834975268) (lf 3211529) (lf 3211529))) (node (node (lf 963870385950048390) (lf 117658213859356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642742935) (lf 128657491050586) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087639) (lf 8781559983183671934988) (lf 6376087639) (lf 6376087639)) (node (lf 3522875) (lf 1044957170749915178) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 123156577386536) (lf 6375596059) (lf 6375596059)) (node (lf 6778691653) (lf 9150593983432754987092) (lf 6778691653) (lf 6778691653)) (node (lf 135805726957799) (lf 972874286601994262) (lf 135805726957799) (lf 135805726957799)) (node (lf 3219847) (lf 972891882009526342) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92369178402950) (lf 15436177510) (lf 92369178402950) (lf 92369178402950)) (node (lf 1044931881915957384) (lf 131953475846196) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14027448523) (lf 909801896485879816) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367650955440) (lf 8191210140623480274976) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10134659219) (lf 8412634115505134338072) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 112162668904506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568621101254) (lf 6272586616372495335436) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3227925) (lf 7453277330577507614758) (lf 3227925) (lf 3227925))) (node (node (lf 119307817394327) (lf 9150503880653881835548) (lf 119307817394327) (lf 119307817394327)) (node (lf 8120606745) (lf 136355146301546) (lf 8120606745) (lf 8120606745)) (node (lf 123710025179345) (lf 972865490374623252) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375445) (lf 972891880533131312) (lf 3375445) (lf 3375445))) (node (node (lf 123705863905425) (lf 8265123222106065813544) (lf 123705863905425) (lf 123705863905425)) (node (lf 56630151012419) (lf 9150593984532266614870) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108608659625) (lf 7674755344256643710998) (lf 128108608659625) (lf 128108608659625)) (node (lf 1008889888743620632) (lf 1071975472529522768) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 112711552868493) (lf 981901276328181844) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 8634040095779488186420) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192783) (lf 7453277314084833198088) (lf 62128917192783) (lf 62128917192783)) (node (lf 974903) (lf 1071975469308297248) (lf 974903) (lf 974903))) (node (node (lf 83418980840614172431630340) (lf 6346436651858344083484) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 8265123232001670463546) (lf 1466419) (lf 1466419)) (node (lf 9150593986187843240088) (lf 7010510422517748121612) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3293473) (lf 1044946175365038118) (lf 3293473) (lf 3293473))) (node (node (lf 85232590831888008332066826) (lf 8412724189696705167388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454618) (lf 8634058123372137234508) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181492323) (lf 8781559987581718446100) (lf 7181492323) (lf 7181492323)) (node (lf 3506533) (lf 1044943977952362558) (lf 3506533) (lf 3506533))) (node (node (lf 29140078370853) (lf 116559775957036) (lf 29140078370853) (lf 29140078370853)) (node (lf 180324605132808) (lf 8855464099248444571744) (lf 180324605132808) (lf 180324605132808)) (node (lf 1630363545428901930) (lf 1044928582373425178) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 11274616843)))) (node (node (node (node (lf 1335443) (lf 1008906381149601846) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 8265123224305089069100) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058123378647646346) (lf 5903624711100845686792) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960527) (lf 972891879056736282) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695879) (lf 8633832914803465977880) (lf 1695879) (lf 1695879)) (node (lf 96768634470540) (lf 8633913996089433210934) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107619411) (lf 7674755336560062316552) (lf 6107619411) (lf 6107619411)) (node (lf 210014103650366) (lf 909823886718533668) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 84023517438318590189256710) (lf 8264961085922410414108) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148162708) (lf 131955623329876) (lf 12148162708) (lf 12148162708)) (node (lf 794701) (lf 8191210129628363997196) (lf 794701) (lf 794701)) (node (lf 3244337) (lf 1044942877098541098) (lf 3244337) (lf 3244337))) (node (node (lf 88521223348365) (lf 6715425583125804515368) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 8855401042256591503444) (lf 13624713411) (lf 13624713411)) (node (lf 127558718603460) (lf 909809593067274262) (lf 127558718603460) (lf 127558718603460)) (node (lf 3424627) (lf 1044946177378304068) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122439) (lf 14362001419) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 102266661453876) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713499443340) (lf 972862191034384392) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856716849) (lf 7453250305681208459296) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940557) (lf 112160387203096) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 8412634131997808754742) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672326) (lf 675616912335618060) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178765) (lf 127556636950564) (lf 3178765) (lf 3178765))) (node (node (lf 1677910037) (lf 126454307012636) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974220161190) (lf 126458870415456) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123710025195727) (lf 127557845483532) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277119) (lf 7674701315354766327856) (lf 3277119) (lf 3277119))) (node (node (lf 1318945) (lf 131952670539816) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 9150611997831264501844) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 972881983183503382) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408255) (lf 127557845958726) (lf 3408255) (lf 3408255)))) (node (node (node (lf 352267) (lf 16107233392) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 8265060178308352278580) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 127552475922440) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 7453376406470775062560) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013723795) (lf 8412670144302153367576) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 125356808634426) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553853078) (lf 972862191302819852) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227927) (lf 7305766428382346068006) (lf 3227927) (lf 3227927))) (node (node (lf 119307280490633) (lf 8412670146501176623132) (lf 119307280490633) (lf 119307280490633)) (node (lf 1405189058061467672) (lf 8412670172889455689804) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 123710025113761) (lf 127553281228820) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408215) (lf 1071975470382039088) (lf 3408215) (lf 3408215))) (node (node (lf 123156108116112) (lf 9150593959243499175976) (lf 123156108116112) (lf 123156108116112)) (node (lf 127008023044291) (lf 9150666042126304673878) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803301) (lf 1071984264730230806) (lf 136905372803301) (lf 136905372803301)) (node (lf 10470088732) (lf 127558248759390) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 918828891648401546) (lf 1008923973335646294) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 129204361715875) (lf 8486484157588052852788) (lf 129204361715875) (lf 129204361715875)) (node (lf 7584096337) (lf 7231979435594699227144) (lf 7584096337) (lf 7584096337)) (node (lf 16712130775) (lf 792724797103849508) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108257235091) (lf 8264898035527627112476) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 9150666026733141884986) (lf 12282405043) (lf 12282405043)) (node (lf 1794139) (lf 7010528436916257636364) (lf 1794139) (lf 1794139)) (node (lf 3309861) (lf 999917875672891430) (lf 3309861) (lf 3309861))) (node (node (lf 120407060603027) (lf 8486529180390187106332) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148511) (lf 8486511192379956658252) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789635) (lf 1071975468502990868) (lf 15369789635) (lf 15369789635)) (node (lf 3424615) (lf 8191264200311683235902) (lf 3424615) (lf 3424615))) (node (node (lf 55528357404677) (lf 126455380754476) (lf 55528357404677) (lf 55528357404677)) (node (lf 99739700883462732043010058) (lf 9150621011627589025888) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 8191147086930162090010) (lf 131407411765419) (lf 131407411765419)) (lf 11543863340))))) (node (node (node (node (node (lf 155653) (lf 918833289090400308) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 9150503889449974857772) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 8855473108646722584676) (lf 129206509478091) (lf 129206509478091)) (node (lf 129207784521898) (lf 972881983451938842) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647185) (lf 1080983766396960858) (lf 647185) (lf 647185)) (node (lf 8633913991695816810634) (lf 8486511179185817124916) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085556881) (lf 8191210127429340741640) (lf 123709085556881) (lf 123709085556881)) (node (lf 2039929) (lf 127554489204772) (lf 2039929) (lf 2039929))) (node (node (lf 117108525703317) (lf 98966515908636) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388643) (lf 125358016593996) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 7010555458514021908492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 7305703380186586021930) (lf 3309863) (lf 3309863))) (node (node (lf 981886983818403978) (lf 8855473069064303984668) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105015844192430) (lf 9150611993433217990732) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772442819) (lf 7010456384819777716246) (lf 15772442819) (lf 15772442819)) (node (lf 3457387) (lf 1044949475510583358) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409359877) (lf 981886982677020730) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 8855446056262632734764) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167996997) (lf 6124994647185017716744) (lf 5167996997) (lf 5167996997)) (node (lf 132507192090799) (lf 8781650062872800903194) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731789) (lf 98966247473176) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 119858981978166) (lf 3288719403) (lf 3288719403)) (node (lf 5704818709) (lf 972891877848776712) (lf 5704818709) (lf 5704818709)) (node (lf 3162371) (lf 882809985133166628) (lf 3162371) (lf 3162371))) (node (node (lf 118207768879251) (lf 102265050841116) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691405335) (lf 126458199326806) (lf 3691405335) (lf 3691405335)) (node (lf 12839366270349736509468) (lf 7453376395475658784780) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3178809) (lf 972888581595545642) (lf 3178809) (lf 3178809))) (node (node (lf 87971467526284) (lf 8412535045109425029160) (lf 87971467526284) (lf 87971467526284)) (node (lf 1017924579749298371) (lf 8634058127770183745620) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 13208400242012121219142) (lf 972868789043773462) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375481) (lf 127557845942340) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1677860873) (lf 15033491552) (lf 1677860873) (lf 1677860873)) (node (lf 3288670217) (lf 116560312827956) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 7674566185375712411656) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074449) (lf 1044931881311010848) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071633) (lf 125354526933016) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 8634031089679745056822) (lf 16040452267) (lf 16040452267)) (node (lf 135804653084887) (lf 7453160222693544607756) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162383) (lf 122060286967844) (lf 3162383) (lf 3162383))) (node (node (lf 2214797333) (lf 7896125283639350624284) (lf 2214797333) (lf 2214797333)) (node (lf 3691421721) (lf 128658162139236) (lf 3691421721) (lf 3691421721)) (node (lf 123160269373646) (lf 7453160227091591118868) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424585) (lf 972885283463266352) (lf 3424585) (lf 3424585))) (node (node (lf 10625756950164884652056) (lf 9150503887250951602216) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 125358554259650) (lf 9150639019429028773972) (lf 125358554259650) (lf 125358554259650)) (node (lf 9076870068535266394278) (lf 7453367393773962166294) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 702645114081869848) (lf 972891882277961802) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1663115) (lf 16643981323) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 8043735278220454035508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 972868788104249352) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 972888580924456992) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 9150566928849641881624) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030800529) (lf 9150503897146556252218) (lf 132503030800529) (lf 132503030800529)) (node (lf 136903762043033) (lf 972865489837752332) (lf 136903762043033) (lf 136903762043033)) (node (lf 3244315) (lf 8781505954281794551846) (lf 3244315) (lf 3244315))) (node (node (lf 972865490711134344) (lf 9150548916650155622428) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1414164371814629402) (lf 8043744298613848326220) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101206689) (lf 7453250299084138692628) (lf 15101206689) (lf 15101206689)) (node (lf 3318163) (lf 972885284402790462) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 98967589650476) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575865442438) (lf 8486529214475047567450) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1080992019110461608) (lf 792718200034066458) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 1008892087766876188)))) (node (node (node (node (lf 1138823) (lf 1026919680415924276) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 8634031084182186917932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439491) (lf 9150666053121420951658) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584211051) (lf 7453376403172240179226) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187979) (lf 1117021359777448042) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 8634112153373526245428) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 7674728314962298044424) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16712016089) (lf 936842186350477348) (lf 16712016089) (lf 16712016089))) (node (node (lf 954848893111279762) (lf 8486313007608072929308) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 6863008549520194945170) (lf 136353133035596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122060489179290) (lf 1044931879968833548) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244331) (lf 7231979454286396899370) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236565) (lf 6715389554328785485864) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844192430) (lf 8855491109851092566092) (lf 105015844192430) (lf 105015844192430)) (node (lf 55531981545509) (lf 7453205264187376533526) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375473) (lf 1071975471321563198) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483134469) (lf 13690830859) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707362447494) (lf 8855491092258906521644) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 114912724082885) (lf 7305586267904576503816) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317913796814) (lf 127554086535200) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5435957257) (lf 7896026202248525037592) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 128655075131446) (lf 3154468903) (lf 3154468903)) (node (lf 14497259668) (lf 127557845450760) (lf 14497259668) (lf 14497259668)) (node (lf 3318163) (lf 999903577189629988) (lf 3318163) (lf 3318163))) (node (node (lf 963853893275631750) (lf 9150422815860589019164) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7986405415) (lf 123159932829786) (lf 7986405415) (lf 7986405415)) (node (lf 6510338139) (lf 7674755338759085572108) (lf 6510338139) (lf 6510338139)) (node (lf 3359035) (lf 972891880130478122) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 116559507521576) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 8486511196778003169364) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563297027211302) (lf 7453250300183650320406) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473785) (lf 972888583474593862) (lf 3473785) (lf 3473785)))) (node (node (node (lf 756688309946753158) (lf 15301959780) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128104984289417) (lf 125356405981236) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989319) (lf 747672307484622856) (lf 6375989319) (lf 6375989319)) (node (lf 16175145169) (lf 7453340377673756033056) (lf 16175145169) (lf 16175145169))) (node (node (lf 1543675923) (lf 136349643374616) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 8412724203990356328502) (lf 1450033) (lf 1450033)) (node (lf 135804653068487) (lf 5903651734897633214476) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293455) (lf 130857453862948) (lf 3293455) (lf 3293455))) (node (node (lf 84122774184073) (lf 8486421093999130017820) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120623129) (lf 131956831289446) (lf 8120623129) (lf 8120623129)) (node (lf 6510338081) (lf 972862191839690772) (lf 6510338081) (lf 6510338081)) (node (lf 3195211) (lf 972888581998198832) (lf 3195211) (lf 3195211))) (node (node (lf 88521223381137) (lf 8855392010868080934952) (lf 88521223381137) (lf 88521223381137)) (node (lf 6912860231) (lf 9150566962934502342742) (lf 6912860231) (lf 6912860231)) (node (lf 9076870067985174806694) (lf 972886381230080022) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 10201686040) (lf 8781650089261079969866) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 81000834017446539126980612) (lf 1008918476045942860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218878664867) (lf 9150539922645040398388) (lf 96218878664867) (lf 96218878664867)) (node (lf 53331750412365) (lf 8191120055436793167880) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 1044949473497317408) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122309) (lf 9150620972045170425880) (lf 46732801122309) (lf 46732801122309)) (node (lf 1080961229026328720) (lf 8634031091878768312378) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136904298930329) (lf 909804095509135372) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211553) (lf 7674755353052736733222) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 8634058096983858167836) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 9150548943038434689100) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 972885281584218132) (lf 7181475939) (lf 7181475939)) (node (lf 3391845) (lf 7453376422963449479230) (lf 3391845) (lf 3391845))) (node (node (lf 12013887651) (lf 100067101294636) (lf 12013887651) (lf 12013887651)) (node (lf 5436399625) (lf 9150666044325327929434) (lf 5436399625) (lf 5436399625)) (node (lf 61030076604459) (lf 1044926383350136858) (lf 61030076604459) (lf 61030076604459)) (lf 774711504212951080)))) (node (node (node (node (lf 1204363) (lf 12214255627) (lf 1204363) (lf 1204363)) (node (lf 100616656707747) (lf 8265105209906579554348) (lf 100616656707747) (lf 100616656707747)) (node (lf 8043708269824413548682) (lf 7674476113383164837896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 8191264180520473935898) (lf 7584210991) (lf 7584210991))) (node (node (lf 1433739) (lf 9150287705672744402968) (lf 1433739) (lf 1433739)) (node (lf 1351106279510458404) (lf 9150639001836842729524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839167571) (lf 972886380290555912) (lf 5839167571) (lf 5839167571)) (node (lf 210014640652382) (lf 855780690384781348) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1237015) (lf 7822239228152575868956) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 125358553464916) (lf 3557072917) (lf 3557072917)) (node (lf 745549) (lf 7453340366678639755276) (lf 745549) (lf 745549)) (node (lf 3522861) (lf 1044939578563608618) (lf 3522861) (lf 3522861))) (node (node (lf 88521223397525) (lf 8412490009113151242280) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644359235) (lf 8265105231896812109908) (lf 6644359235) (lf 6644359235)) (node (lf 128108474425541) (lf 1044923084546768918) (lf 128108474425541) (lf 128108474425541)) (node (lf 3482023) (lf 1044943978355015748) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 14227767307) (lf 188423) (lf 188423)) (node (lf 2751782949) (lf 7896026217641687826484) (lf 2751782949) (lf 2751782949)) (node (lf 114362968260804) (lf 8191029983444245594120) (lf 114362968260804) (lf 114362968260804)) (node (lf 1080995317645164718) (lf 972868789714862112) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9731940489) (lf 9150404799263056248856) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 7896125297933001785398) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 7010429357724455305228) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 118760409694244) (lf 3227913) (lf 3227913))) (node (node (lf 1253401) (lf 119857237147676) (lf 1253401) (lf 1253401)) (node (lf 135802505322647) (lf 131956025983066) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087631) (lf 972891878117212172) (lf 6376087631) (lf 6376087631)) (node (lf 3162431) (lf 1071984266072408106) (lf 3162431) (lf 3162431))) (node (node (lf 4228112407) (lf 125355600674856) (lf 4228112407) (lf 4228112407)) (node (lf 6778560517) (lf 8486529211176512684116) (lf 6778560517) (lf 6778560517)) (node (lf 131407277777095) (lf 7305766419586253045782) (lf 131407277777095) (lf 131407277777095)) (node (lf 3416479) (lf 1044949476047454278) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138699) (lf 15704580202) (lf 1138699) (lf 1138699)) (node (lf 127554691580040) (lf 136351522422836) (lf 127554691580040) (lf 127554691580040)) (node (lf 14027448519) (lf 936823494652755976) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 1044939577892519968) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 8633995044390051610648) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 116560715481146) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 999917878962077846) (lf 6493947545257412608012) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3293461) (lf 972874287675736102) (lf 3293461) (lf 3293461))) (node (node (lf 119307280507017) (lf 7896161312436369653788) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120508441) (lf 136355548954736) (lf 8120508441) (lf 8120508441)) (node (lf 15101321433) (lf 909808493555646484) (lf 15101321433) (lf 15101321433)) (node (lf 3391829) (lf 8781587024572645507120) (lf 3391829) (lf 3391829))) (node (node (lf 88521156264080) (lf 8412724196293774934056) (lf 88521156264080) (lf 88521156264080)) (node (lf 56630687948871) (lf 8486529212276024311894) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 972891878788300822) (lf 136905372803303) (lf 136905372803303)) (node (lf 1080947482513244184) (lf 1044957173300052048) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 112711552966797) (lf 1117009265149542484) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204227498147) (lf 8855401024664405458996) (lf 129204227498147) (lf 129204227498147)) (node (lf 6510223437) (lf 972874285662470152) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 1044957170078826528) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980840616371656237060) (lf 92369446043676) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3691421747) (lf 8412724206189379584058) (lf 3691421747) (lf 3691421747)) (node (lf 1117012018962530456) (lf 7453232280287582666764) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3195173) (lf 8781559997477323096102) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897477251082) (lf 8486511165991677591580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 104466155389082) (lf 8855419052257054507084) (lf 104466155389082) (lf 104466155389082)) (node (lf 6913024067) (lf 972891878654083092) (lf 6913024067) (lf 6913024067)) (node (lf 3539301) (lf 8781541996272953114686) (lf 3539301) (lf 3539301))) (node (node (lf 55528357437477) (lf 119858310889516) (lf 55528357437477) (lf 55528357437477)) (node (lf 180325276221448) (lf 9150612004428334268512) (lf 180325276221448) (lf 180325276221448)) (node (lf 1630361895557480490) (lf 7010555466210603302938) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 11275427880)))) (node (node (node (node (lf 1597587) (lf 1008906381418037302) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 9150566939844758159404) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 7010429355525432049672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 8191291202118238208026) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695919) (lf 94568200896536) (lf 1695919) (lf 1695919)) (node (lf 11812577450) (lf 9150422830154240180278) (lf 11812577450) (lf 11812577450)) (node (lf 5839151123) (lf 972888579313844232) (lf 5839151123) (lf 5839151123)) (node (lf 2040049) (lf 936845484885409828) (lf 2040049) (lf 2040049))) (node (node (lf 84023517546404981246148614) (lf 8486322014807327686684) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148162708) (lf 136353669906516) (lf 12148162708) (lf 12148162708)) (node (lf 794653) (lf 8781505939988143390732) (lf 794653) (lf 794653)) (node (lf 3309873) (lf 7453376411968333201450) (lf 3309873) (lf 3309873))) (node (node (lf 720662262378037388) (lf 98967321215016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 9150548947436481200212) (lf 15235326147) (lf 15235326147)) (node (lf 15369781444) (lf 127553415446550) (lf 15369781444) (lf 15369781444)) (node (lf 3473779) (lf 8781560013969997512772) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1237127) (lf 14362435670) (lf 1237127) (lf 1237127)) (node (lf 2751782921) (lf 7822257255745224917044) (lf 2751782921) (lf 2751782921)) (node (lf 114362968211596) (lf 7010483398720960593928) (lf 114362968211596) (lf 114362968211596)) (node (lf 202317723713616) (lf 8781415878990712094752) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10805715081) (lf 116558433779736) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 9150503894947532996662) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 6272568601973985820684) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195149) (lf 1071965570347876388) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768329) (lf 128653330300956) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 128657893703776) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123710025162959) (lf 1071975467966119948) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309887) (lf 972881984928333872) (lf 3309887) (lf 3309887))) (node (node (lf 53328528777241) (lf 136350717116456) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182403) (lf 8634112170965712289876) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 8191210135125922136086) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441023) (lf 1071975471858434118) (lf 3441023) (lf 3441023)))) (node (node (node (lf 614411) (lf 16107044875) (lf 614411) (lf 614411)) (node (lf 32438747504683) (lf 8486421107193269551156) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972619) (lf 6494001586253917896712) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 972886381901168672) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 9150539907251877609496) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849705) (lf 126456320278586) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709622509781) (lf 8191048000041778364428) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277079) (lf 7453340380972290916390) (lf 3277079) (lf 3277079))) (node (node (lf 119307817394313) (lf 8486457122796149047324) (lf 119307817394313) (lf 119307817394313)) (node (lf 1531963) (lf 8486457149184428113996) (lf 1531963) (lf 1531963)) (node (lf 15101321377) (lf 7453232284685629177876) (lf 15101321377) (lf 15101321377)) (node (lf 3424599) (lf 1071984266475061296) (lf 3424599) (lf 3424599))) (node (node (lf 123156108083344) (lf 8634112146776456478760) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023109831) (lf 8412724223781565628506) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388457) (lf 7010483408616565243930) (lf 132506789388457) (lf 132506789388457)) (node (lf 10469212171) (lf 1071978771601277022) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 918828892453707914) (lf 1008923970718318603) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 129205167055019) (lf 8634058110177997701172) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965201) (lf 7305766411889671651336) (lf 7583965201) (lf 7583965201)) (node (lf 16712130743) (lf 909818389160312868) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626131) (lf 94568469331996) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550840499) (lf 116561923440716) (lf 12550840499) (lf 12550840499)) (node (lf 6376087635) (lf 7305676342096147333132) (lf 6376087635) (lf 6376087635)) (node (lf 3162407) (lf 127557845696550) (lf 3162407) (lf 3162407))) (node (node (lf 120409073885339) (lf 8634103132980131954716) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 8634085144969901506636) (lf 4228341815) (lf 4228341815)) (node (lf 15369789603) (lf 1044957169273520148) (lf 15369789603) (lf 15369789603)) (node (lf 3457383) (lf 1044946176975650878) (lf 3457383) (lf 3457383))) (node (node (lf 88253503491431971867082756) (lf 131952938975276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291179273090748661770) (lf 8855491120846208843872) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 8781442897289941483546) (lf 129207851638955) (lf 129207851638955)) (lf 1116987274916986924))))) (node (node (node (node (node (lf 286725) (lf 918833289358835764) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 8043735273822407524396) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410282221763) (lf 8855491123045232099428) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071985919098699946) (lf 8191210137324945391642) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253963) (lf 1117012563684425818) (lf 253963) (lf 253963)) (node (lf 8633913990596238000266) (lf 8855446060660679245876) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178579089) (lf 1044939576281907208) (lf 132505178579089) (lf 132505178579089)) (node (lf 25233924214) (lf 855777391849848868) (lf 25233924214) (lf 25233924214))) (node (node (lf 117110136316053) (lf 7822230220953321111580) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 126457528238156) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 7305703363693911605260) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326247) (lf 7453277332776530870314) (lf 3326247) (lf 3326247))) (node (node (lf 8043618171440365453450) (lf 8855491083462813499420) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819316918) (lf 8634112166567665778764) (lf 12819316918) (lf 12819316918)) (node (lf 15772442787) (lf 7453178242589612261398) (lf 15772442787) (lf 15772442787)) (node (lf 3162479) (lf 8781587032269226901566) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483101701) (lf 1008908580441292858) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 9150593961442522431532) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 6493929528659879837704) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058031) (lf 747685501624156192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 8633886957998994522136) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 1044949471886704648) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 909831583300042788) (lf 3195139) (lf 3195139))) (node (node (lf 118209782161559) (lf 7822257242551085383708) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309031) (lf 128657222615126) (lf 4228309031) (lf 4228309031)) (node (lf 1826911) (lf 972886380558991372) (lf 1826911) (lf 1826911)) (node (lf 3227961) (lf 8191264189316566958122) (lf 3227961) (lf 3227961))) (node (node (lf 2214846491) (lf 102265856147496) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 8855419056655101018196) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 8191102048734865047574) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408249) (lf 1071975471724216388) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2751668233) (lf 15033171979) (lf 2751668233) (lf 2751668233)) (node (lf 97318121824393) (lf 117659824472116) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449747535) (lf 972865489569316872) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074417) (lf 8781442900588476366880) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 126454038577176) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 8265105215404137693238) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881943) (lf 7674521151578461880332) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 15571025956) (lf 3211535) (lf 3211535))) (node (node (lf 1677893641) (lf 8043699236229295472668) (lf 1677893641) (lf 1677893641)) (node (lf 8120623157) (lf 131956697071716) (lf 8120623157) (lf 8120623157)) (node (lf 123160269340878) (lf 972859992816402452) (lf 123160269340878) (lf 123160269340878)) (node (lf 3457353) (lf 7453376415266868084784) (lf 3457353) (lf 3457353))) (node (node (lf 10625756950164884652048) (lf 7896161319033439420456) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125358554316997) (lf 9150666041026793046100) (lf 125358554316997) (lf 125358554316997)) (node (lf 8781695141208057757862) (lf 7674728322658879438870) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 837753102903230488) (lf 999917878088810570) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 1155085) (lf 16644137080) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 8265096207105371308084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8781650092566125297862) (lf 8191102041038283653128) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 991351) (lf 8191264183819008819232) (lf 991351) (lf 991351))) (node (node (lf 46731190542357) (lf 8855446045267516456984) (lf 46731190542357) (lf 46731190542357)) (node (lf 797232803100295312) (lf 8043735281518988918842) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 136904298930389) (lf 8781370831999322030092) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277083) (lf 972885282792177702) (lf 3277083) (lf 3277083))) (node (node (lf 972865490711117960) (lf 8265123215508996046876) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1414162721943142426) (lf 8412679180088710447180) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1013431976446263456) (lf 7453277320681902964756) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490145) (lf 8191237178713918963774) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 8043591158634331406380) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 8634112174264247173210) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425576) (lf 909811792090529818) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 1053928084040663068)))) (node (node (node (node (lf 1204359) (lf 1116991672963498036) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 8855392013067104190508) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206509461699) (lf 5682227753418909384712) (lf 129206509461699) (lf 129206509461699)) (node (lf 7584211047) (lf 972886381498515482) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187975) (lf 1117024658312331376) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 8855473082258443518004) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966672) (lf 972885280778911752) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 136905708339416) (lf 118758664650788) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 954862087250813074) (lf 9150395794262824747036) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482805) (lf 117661971955796) (lf 1482805) (lf 1482805)) (node (lf 14698496154) (lf 8781442889593360089100) (lf 14698496154) (lf 14698496154)) (node (lf 3260715) (lf 7453340383171314171946) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236557) (lf 94569274638376) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 9150639015030982262860) (lf 1597507) (lf 1597507)) (node (lf 195719848542276) (lf 7674566193072293806102) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408241) (lf 8781650082664010203198) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483200005) (lf 13691347020) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 9150638997438796218412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 7453160220494521352200) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080995317913796782) (lf 1071944679626670112) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288604689) (lf 8043600154838469885976) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 131953610063926) (lf 4228243499) (lf 4228243499)) (node (lf 118761551593620) (lf 1071975467697684488) (lf 118761551593620) (lf 118761551593620)) (node (lf 3482023) (lf 127556100014116) (lf 3482023) (lf 3482023))) (node (node (lf 7896026202252887867526) (lf 112160655638556) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 125358956118106) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338135) (lf 972888579582279692) (lf 6510338135) (lf 6510338135)) (node (lf 3391803) (lf 999917875941326890) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 117659019165736) (lf 2080595991) (lf 2080595991)) (node (lf 5704884293) (lf 8634085149367948017748) (lf 5704884293) (lf 5704884293)) (node (lf 131407277777123) (lf 7010555464011580047382) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506553) (lf 8191264204709729747014) (lf 3506553) (lf 3506553)))) (node (node (node (lf 83572548509830) (lf 15436144742) (lf 83572548509830) (lf 83572548509830)) (node (lf 96768366002312) (lf 126455917625396) (lf 96768366002312) (lf 96768366002312)) (node (lf 7449731143) (lf 792708304429416456) (lf 7449731143) (lf 7449731143)) (node (lf 132506789224625) (lf 7674701306558673305632) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812111379) (lf 7822338305145354944536) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 9150639002936354357302) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 693631310845132812) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178773) (lf 7453250308979743342630) (lf 3178773) (lf 3178773))) (node (node (lf 119307280507029) (lf 8633995046589074866204) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557105689) (lf 136354877866086) (lf 3557105689) (lf 3557105689)) (node (lf 53332689952801) (lf 7010483405318030360596) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244363) (lf 8191264192615101841456) (lf 3244363) (lf 3244363))) (node (node (lf 123705863938201) (lf 9150539916047970631720) (lf 123705863938201) (lf 123705863938201)) (node (lf 6912925767) (lf 8412724221582542372950) (lf 6912925767) (lf 6912925767)) (node (lf 132506789404901) (lf 8191246163922941165590) (lf 132506789404901) (lf 132506789404901)) (node (lf 981868290979348504) (lf 999917878491463760) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 95118293082253) (lf 963886877550231636) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 8043744285419708792884) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843434573) (lf 1044928581165465608) (lf 62127843434573) (lf 62127843434573)) (node (lf 974951) (lf 999917875270238240) (lf 974951) (lf 974951))) (node (node (lf 83417800140907063963435012) (lf 9150638986443679940632) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026295952) (lf 9150539925943575281722) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1117015867454570708) (lf 118756651335692) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244321) (lf 972888581327110182) (lf 3244321) (lf 3244321))) (node (node (lf 50031738740763) (lf 8855419025868775440412) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 8265123241897275113548) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778806339) (lf 972886381095862292) (lf 6778806339) (lf 6778806339)) (node (lf 3424613) (lf 7674737351848366751806) (lf 3424613) (lf 3424613))) (node (node (lf 15235113123) (lf 8412535047308448284716) (lf 15235113123) (lf 15235113123)) (node (lf 5436383241) (lf 8486529217773582450784) (lf 5436383241) (lf 5436383241)) (node (lf 1630363545429098570) (lf 7453250302382673575962) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 810740301231980584)))) (node (node (node (node (lf 1335435) (lf 12214951990) (lf 1335435) (lf 1335435)) (node (lf 127004935774371) (lf 8634040091381441675308) (lf 127004935774371) (lf 127004935774371)) (node (lf 8634004080183119200394) (lf 972854494452875272) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960551) (lf 1044946174559731738) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695883) (lf 6715371531134182948888) (lf 1695883) (lf 1695883)) (node (lf 1351104630041640972) (lf 9150666023434607001652) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107603027) (lf 1044943974328483848) (lf 6107603027) (lf 6107603027)) (node (lf 210014640652350) (lf 882802288551657508) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 47832447000599) (lf 7896026204447548293148) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387137825643986964) (lf 126458065109076) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 745501) (lf 7674701295563557027852) (lf 745501) (lf 745501)) (node (lf 3178801) (lf 8781505956480817807402) (lf 3178801) (lf 3178801))) (node (node (lf 88521223397517) (lf 8633850937998068514856) (lf 88521223397517) (lf 88521223397517)) (node (lf 97322144410151951708749891) (lf 8412679184486756958292) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 127558718603460) (lf 765694402843934742) (lf 127558718603460) (lf 127558718603460)) (node (lf 3359091) (lf 7674755369545411149892) (lf 3359091) (lf 3359091)))) (node (node (node (lf 319495) (lf 14228217940) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 8412535051706494795828) (lf 22542605918217) (lf 22542605918217)) (node (lf 936861435992506508) (lf 1044917586049024008) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1076488969238724782) (lf 1044926383752790048) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10805715085) (lf 102264782405656) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 8043699250522946633782) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 7453151215494289850380) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 909835981346619428) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768341) (lf 123155772080156) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 136354072559706) (lf 135801968320663) (lf 135801968320663)) (node (lf 105784551419033653416149022) (lf 8191291194421656813580) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211583) (lf 7231979457584931782704) (lf 3211583) (lf 3211583))) (node (node (lf 6375596055) (lf 126455112319016) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 8634103163766457532500) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 7453340372176197894166) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359103) (lf 8781587036667273412678) (lf 3359103) (lf 3359103)))) (node (node (node (lf 106507) (lf 15704612970) (lf 106507) (lf 106507)) (node (lf 1044931881915957384) (lf 7822338320538517733428) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966989007) (lf 118756382900232) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 8781505950983259668512) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 8855355973274968883224) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795094032) (lf 117660227125306) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568621101206) (lf 7010456379322219577356) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3162391) (lf 1044931881713664038) (lf 3162391) (lf 3162391))) (node (node (lf 88520954912905) (lf 8043735265026314502172) (lf 88520954912905) (lf 88520954912905)) (node (lf 1405152774043533336) (lf 8043735291414593568844) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 123710025179297) (lf 118757188206612) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490133) (lf 999917876343980080) (lf 3490133) (lf 3490133))) (node (node (lf 1008894837687255184) (lf 8634085125178692206632) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 118211393151171) (lf 9150621006130030886998) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789404841) (lf 127557845565462) (lf 132506789404841) (lf 132506789404841)) (node (lf 1116976279800709144) (lf 8781650092559614853200) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 774704907479523466) (lf 981902375571374166) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 129205167038635) (lf 9150548929844295155764) (lf 129205167038635) (lf 129205167038635)) (node (lf 7583965261) (lf 8191147077034557440008) (lf 7583965261) (lf 7583965261)) (node (lf 7986798647) (lf 1071984265401319456) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321931657363) (lf 7822176177757792567324) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 8855446063959214129210) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454570648) (lf 972868788372684812) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3227941) (lf 972891879862042662) (lf 3227941) (lf 3227941))) (node (node (lf 85232590957989897410068490) (lf 8855446047466539712540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 9150566957436944203852) (lf 102816283967642) (lf 102816283967642)) (node (lf 15504023779) (lf 8781587009179482718228) (lf 15504023779) (lf 15504023779)) (node (lf 3359079) (lf 7674755366246876266558) (lf 3359079) (lf 3359079))) (node (node (lf 55528894308389) (lf 123156845821996) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 8634112177562782056544) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 7453277323980437848090) (lf 131407411962059) (lf 131407411962059)) (lf 1026913083346157608)))) (node (node (node (node (lf 1597603) (lf 12483354682) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 8412724198492798189612) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679437) (lf 7453151213295266594824) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 999917874867585050) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 927837190414745734) (lf 8043555118842196099096) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 96768634470540) (lf 112162400469046) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107586627) (lf 8191264170624869285896) (lf 6107586627) (lf 6107586627)) (node (lf 2040033) (lf 118759067353124) (lf 2040033) (lf 2040033))) (node (node (lf 84023517546408279848181766) (lf 8633895967397272535068) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482900) (lf 119861129461846) (lf 1482900) (lf 1482900)) (node (lf 696397) (lf 7453367388276404027404) (lf 696397) (lf 696397)) (node (lf 3391797) (lf 972886382572257322) (lf 3391797) (lf 3391797))) (node (node (lf 87971467575444) (lf 8043591156435308150824) (lf 87971467575444) (lf 87971467575444)) (node (lf 13624729795) (lf 8265123246295321624660) (lf 13624729795) (lf 13624729795)) (node (lf 15571132612) (lf 6494001593950499291158) (lf 15571132612) (lf 15571132612)) (node (lf 3506547) (lf 972891881875308612) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1368199) (lf 14630469643) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 8264979113515059462196) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 7231844327605877866504) (lf 1695823) (lf 1695823)) (node (lf 202317723713584) (lf 7010555469509138186272) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879456905) (lf 117657945423896) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 8043735279319965663286) (lf 16040468655) (lf 16040468655)) (node (lf 12618104419007622332438) (lf 6493929530858903093260) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244301) (lf 936859778536783908) (lf 3244301) (lf 3244301))) (node (node (lf 2214797335) (lf 131951865233436) (lf 2214797335) (lf 2214797335)) (node (lf 1107986125593821334) (lf 131956428636256) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245099727) (lf 8781650055176219508748) (lf 122610245099727) (lf 122610245099727)) (node (lf 3350935) (lf 8191210149419573297200) (lf 3350935) (lf 3350935))) (node (node (lf 53328528744465) (lf 7822338313941447966760) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377247941) (lf 8855473099850629562452) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 1044939577221431318) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473791) (lf 1044957172628963398) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1155211) (lf 16107266160) (lf 1155211) (lf 1155211)) (node (lf 58827026571307) (lf 8633995059783214399540) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714443) (lf 7010510420318724866056) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1044943975939096608) (lf 2023603) (lf 2023603))) (node (node (lf 801725406134829203) (lf 8043744270026546003992) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 97318390276241) (lf 128655343566906) (lf 97318390276241) (lf 97318390276241)) (node (lf 136903762043093) (lf 6125039685380314759180) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293463) (lf 972881984257245222) (lf 3293463) (lf 3293463))) (node (node (lf 720660063086346376) (lf 8855392004271011168284) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576050203) (lf 8634031101774372962380) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272273) (lf 972868788909555732) (lf 15101272273) (lf 15101272273)) (node (lf 3490135) (lf 7305793463174249873470) (lf 3490135) (lf 3490135))) (node (node (lf 1335331) (lf 8855473075661373751336) (lf 1335331) (lf 1335331)) (node (lf 963883583311200390) (lf 8634085152666482901082) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835899561) (lf 7453205266386399789082) (lf 136904835899561) (lf 136904835899561)) (node (lf 10470121500) (lf 130857454731374) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 139275) (lf 1080981565829988363) (lf 139275) (lf 139275)) (node (lf 129205167022243) (lf 8855419039062914973748) (lf 129205167022243) (lf 129205167022243)) (node (lf 123709085573325) (lf 7453340364479616499720) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781975) (lf 936839987327189028) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 8486276978811053899804) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 117661435084876) (lf 12148170915) (lf 12148170915)) (node (lf 6376087627) (lf 7453250294686092181516) (lf 6376087627) (lf 6376087627)) (node (lf 3211559) (lf 1071975469710950438) (lf 3211559) (lf 3211559))) (node (node (lf 120409073868947) (lf 8855464061865049227292) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341791) (lf 8855446073854818779212) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 1071984264596013076) (lf 15772475619) (lf 15772475619)) (node (lf 3359083) (lf 8781560010671462629438) (lf 3359083) (lf 3359083))) (node (node (lf 88255274378863047984037892) (lf 136350985551916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385855918090) (lf 9150639026026098540640) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857656139978) (lf 7231979445490303877146) (lf 130857656139978) (lf 130857656139978)) (lf 12080701492))))) (node (node (node (node (node (lf 286739) (lf 981883684142137396) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 8265096202707324796972) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206375243971) (lf 9150639029324633423974) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 8781505947684724785178) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 1117015862219309152) (lf 647199) (lf 647199)) (node (lf 8633913991695749628042) (lf 9150593965840568942644) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069898670284) (lf 8781505937789120135176) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16712130793) (lf 891806189405683748) (lf 16712130793) (lf 16712130793))) (node (node (lf 117110136348821) (lf 8043591149838238384156) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 128656551526476) (lf 12550824099) (lf 12550824099)) (node (lf 14899962058) (lf 7453277316283856453644) (lf 14899962058) (lf 14899962058)) (node (lf 3162411) (lf 972874287944171562) (lf 3162411) (lf 3162411))) (node (node (lf 981886983751221386) (lf 9150638988642703196188) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819316910) (lf 8855473095452583051340) (lf 12819316910) (lf 12819316910)) (node (lf 8634112179769926238370) (lf 7010483406417541988374) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3285391) (lf 999917877283504190) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 1116994971498381370) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 8634112148975479734316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436448837) (lf 7010438362724686807048) (lf 5436448837) (lf 5436448837)) (node (lf 131407411994831) (lf 909815090625413152) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731785) (lf 9150395792063801491480) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 8781587002582412951560) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 936853181466918948) (lf 3227907) (lf 3227907))) (node (node (lf 118209782145171) (lf 8043618171436002656284) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309015) (lf 131955757547606) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034775) (lf 8191246158425383026700) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277113) (lf 1044946175633473578) (lf 3277113) (lf 3277113))) (node (node (lf 2214846487) (lf 8633913988392851816488) (lf 2214846487) (lf 2214846487)) (node (lf 6778560579) (lf 9150566961834990714964) (lf 6778560579) (lf 6778560579)) (node (lf 13208400238163494748198) (lf 1044926383081701398) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424633) (lf 1071984267817238596) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79790579942186610048679940) (lf 15033524320) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 119858847760436) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302214727) (lf 8191075019440519381000) (lf 5302214727) (lf 5302214727)) (node (lf 16175194321) (lf 7231979448788838760480) (lf 16175194321) (lf 16175194321))) (node (node (lf 7674638256168252833928) (lf 128653061865496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 8486466144289054965814) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415303) (lf 972859992279531532) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 130856380121124) (lf 3244303) (lf 3244303))) (node (node (lf 2214797321) (lf 8265060165114212745244) (lf 2214797321) (lf 2214797321)) (node (lf 3691323417) (lf 136354743648356) (lf 3691323417) (lf 3691323417)) (node (lf 122610177982670) (lf 7010456383720266088468) (lf 122610177982670) (lf 122610177982670)) (node (lf 3490121) (lf 972886382974910512) (lf 3490121) (lf 3490121))) (node (node (lf 10625756950164884619280) (lf 8043735271623384268840) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 8412697199984778100822) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 8191237156723686408214) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 10201653272) (lf 1071975472126869578) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 80999653353768227677749252) (lf 954875280517398604) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 8486457135990288580660) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1712209) (lf 1044926382142177288) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 8781559994178788212768) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801155093) (lf 9150611964845915668504) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961229026328744) (lf 8265096210403906191418) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709622493337) (lf 855760899175383052) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293467) (lf 972886382303821862) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 8412697168098940895260) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 8634040108973627719756) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 972874286467776532) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 1044942878440718398) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 8264952087519248678956) (lf 12013854883) (lf 12013854883)) (node (lf 5436399685) (lf 8855491117547673960538) (lf 5436399685) (lf 5436399685)) (node (lf 1117024664621465768) (lf 7453232287984164061210) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 1080949681804935196)))) (node (node (node (node (lf 1335431) (lf 12214255623) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 9150539918246993887276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 7231754255613330292744) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856897103) (lf 7674755346455666966554) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433745) (lf 85772107743256) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 9150620987438333214772) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670224) (lf 1044942874816839688) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986864223) (lf 127554757672996) (lf 7986864223) (lf 7986864223))) (node (node (lf 954862087519248530) (lf 100066027552796) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3557187621) (lf 119860995244116) (lf 3557187621) (lf 3557187621)) (node (lf 794715) (lf 7231979437793722482700) (lf 794715) (lf 794715)) (node (lf 3309867) (lf 972881984525680682) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 7822194198753371848744) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 9150666036628746534988) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542244) (lf 972865490508840982) (lf 195719848542244) (lf 195719848542244)) (node (lf 3441009) (lf 1071984267414585406) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630814725) (lf 14227767303) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 9150666019036560490540) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 7674521149379438624776) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855513644349823500462) (lf 6272640670563140157472) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5436088337) (lf 8264961083723387158552) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 136351656640566) (lf 7449468971) (lf 7449468971)) (node (lf 14295793812) (lf 1044957168468213768) (lf 14295793812) (lf 14295793812)) (node (lf 3178761) (lf 1071961172301299748) (lf 3178761) (lf 3178761))) (node (node (lf 963870386017198214) (lf 116558702215196) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642841239) (lf 126458467762266) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338127) (lf 1044946173620207628) (lf 6510338127) (lf 6510338127)) (node (lf 3473723) (lf 127557845729322) (lf 3473723) (lf 3473723))) (node (node (lf 4228112411) (lf 119858042454056) (lf 4228112411) (lf 4228112411)) (node (lf 6778626117) (lf 8855446078252865290324) (lf 6778626117) (lf 6778626117)) (node (lf 128108608643271) (lf 7453277321781414592534) (lf 128108608643271) (lf 128108608643271)) (node (lf 3187075) (lf 1044946177512521798) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92368641532038) (lf 15435874315) (lf 92368641532038) (lf 92368641532038)) (node (lf 127555161366694) (lf 128654940913716) (lf 127555161366694) (lf 127555161366694)) (node (lf 7449862223) (lf 882780298319003656) (lf 7449862223) (lf 7449862223)) (node (lf 16174948529) (lf 972881983854592032) (lf 16174948529) (lf 16174948529))) (node (node (lf 1812127763) (lf 8265060162915189489688) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 9150666024534118629430) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068439) (lf 6125012663782550487052) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195157) (lf 7010555472807673069606) (lf 3195157) (lf 3195157))) (node (node (lf 88520954929289) (lf 8855355975473992138780) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120606761) (lf 131957099724906) (lf 8120606761) (lf 8120606761)) (node (lf 1585320401457250336) (lf 7453205263087864905748) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293515) (lf 8781560002974881234992) (lf 3293515) (lf 3293515))) (node (node (lf 123705863938193) (lf 8265105207707556298792) (lf 123705863938193) (lf 123705863938193)) (node (lf 47834057990211) (lf 8855446079352376918102) (lf 47834057990211) (lf 47834057990211)) (node (lf 136904835916005) (lf 1044943975268007958) (lf 136904835916005) (lf 136904835916005)) (node (lf 1008889888475185176) (lf 127557846040656) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 112710479126669) (lf 963886877818667092) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 8265105214304626065460) (lf 129204361732267) (lf 129204361732267)) (node (lf 7583965263) (lf 7305703361494888349704) (lf 7583965263) (lf 7583965263)) (node (lf 974935) (lf 127557845647392) (lf 974935) (lf 974935))) (node (node (lf 83418980732527781374738436) (lf 9150666008041444212760) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961228892078224) (lf 9150548933142830039098) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1008925627905638552) (lf 127552744357900) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3277089) (lf 8191264187117543702566) (lf 3277089) (lf 3277089))) (node (node (lf 85231410240267290920763402) (lf 9150566931048665137180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454634) (lf 8486484170782192386124) (lf 104466155454634) (lf 104466155454634)) (node (lf 6778806307) (lf 972888580119150612) (lf 6778806307) (lf 6778806307)) (node (lf 3457381) (lf 972886383914434622) (lf 3457381) (lf 3457381))) (node (node (lf 1017911383730471075) (lf 102266124582956) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 180325276237892) (lf 8634103170363527299168) (lf 180325276237892) (lf 180325276237892)) (node (lf 1630363545429098538) (lf 972870988335497242) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 11275395112)))) (node (node (node (node (lf 1597579) (lf 954863185621057590) (lf 1597579) (lf 1597579)) (node (lf 100617059377319) (lf 9150548925446248644652) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478226456714) (lf 5534689829625983565832) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076833839) (lf 8781559990880253329434) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433735) (lf 92369177608216) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 102266795671606) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 8781541966586139164680) (lf 5704933443) (lf 5704933443)) (node (lf 210014640521278) (lf 891809487940616228) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 84022336846697872777953286) (lf 8043600157037493141532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482930) (lf 128657088397396) (lf 1482930) (lf 1482930)) (node (lf 794709) (lf 972881982512414732) (lf 794709) (lf 794709)) (node (lf 3211569) (lf 7453367404769078444074) (lf 3211569) (lf 3211569))) (node (node (lf 86322065875085) (lf 9150359772062875484200) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 8634040113371674230868) (lf 13356277955) (lf 13356277955)) (node (lf 15571132642) (lf 792716001010810902) (lf 15571132642) (lf 15571132642)) (node (lf 3391859) (lf 972888583340376132) (lf 3391859) (lf 3391859)))) (node (node (node (lf 581639) (lf 14362402902) (lf 581639) (lf 581639)) (node (lf 3288670247) (lf 8633895980591412068404) (lf 3288670247) (lf 3288670247)) (node (lf 114362968260748) (lf 7453178234893030866952) (lf 114362968260748) (lf 114362968260748)) (node (lf 1974385) (lf 7010528447911373914144) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 9150422813661565763608) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 8265060179407863906358) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 972858892767887372) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 118760543928356) (lf 3293449) (lf 3293449))) (node (node (lf 13745439023113) (lf 125354795368476) (lf 13745439023113) (lf 13745439023113)) (node (lf 855784546461073558) (lf 125359358771296) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025195735) (lf 8781587004781436207116) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244351) (lf 7453340386469849055280) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 128654135607336) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 8855464092651374805076) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288199) (lf 7674701301061115166742) (lf 135805324288199) (lf 135805324288199)) (node (lf 3383707) (lf 999917877820375110) (lf 3383707) (lf 3383707)))) (node (node (node (lf 221195) (lf 16107044871) (lf 221195) (lf 221195)) (node (lf 127555161366664) (lf 8043699249423435006004) (lf 127555161366664) (lf 127555161366664)) (node (lf 16040730831) (lf 999873890375467016) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 972885282389524512) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 9150503878454858579992) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 123157785346106) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108004270018969750) (lf 7453178237092054122508) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211543) (lf 7231979452087373643814) (lf 3211543) (lf 3211543))) (node (node (lf 119307817394325) (lf 8265096193911231774748) (lf 119307817394325) (lf 119307817394325)) (node (lf 11511308763640348606488) (lf 8265096220299510841420) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 15101321425) (lf 999880487445233684) (lf 15101321425) (lf 15101321425)) (node (lf 3359063) (lf 127557845778480) (lf 3359063) (lf 3359063))) (node (node (lf 123156108116120) (lf 8855446054063609479208) (lf 123156108116120) (lf 123156108116120)) (node (lf 127007486173379) (lf 9150639020528540401750) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835915945) (lf 1044957169407737878) (lf 136904835915945) (lf 136904835915945)) (node (lf 819740903416971292) (lf 1071984268622544976) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 918820095555379338) (lf 981902372551442443) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 102816082649251) (lf 8265123228703135580212) (lf 102816082649251) (lf 102816082649251)) (node (lf 62128917192781) (lf 1044931879700398088) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 765703198936973348) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516071190675) (lf 8043537106642709839900) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 9150620990736868098106) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454554264) (lf 8191102043237306908684) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260709) (lf 1044949473899970598) (lf 3260709) (lf 3260709))) (node (node (lf 102814874558611) (lf 9150593952646429409308) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 8412724216084984234060) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 999917874464931860) (lf 15772459235) (lf 15772459235)) (node (lf 3408231) (lf 972888582937722942) (lf 3408231) (lf 3408231))) (node (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 8855473106447699329120) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962027) (lf 972874286870429722) (lf 131407411962027) (lf 131407411962027)) (lf 11543085063)))) (node (node (node (node (lf 873787397950750854) (lf 12482723851) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 127005338427555) (lf 8486511174787770613804) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388921925) (lf 972858892499451912) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090855) (lf 127557845598234) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187857) (lf 8264916047727113371672) (lf 1187857) (lf 1187857)) (node (lf 11611226252) (lf 116560447045686) (lf 11611226252) (lf 11611226252)) (node (lf 1744981) (lf 1044946173351772168) (lf 1744981) (lf 1744981)) (node (lf 1974497) (lf 999895880608120868) (lf 1974497) (lf 1974497))) (node (node (lf 84023517546408279781031942) (lf 8855256896282189807644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 696349) (lf 972885281047347212) (lf 696349) (lf 696349)) (node (lf 3473717) (lf 1044943976610185258) (lf 3473717) (lf 3473717))) (node (node (lf 87971467575436) (lf 8264952085320225423400) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235342531) (lf 8412697198885266473044) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 7010510428015306260502) (lf 1892455) (lf 1892455)) (node (lf 3539315) (lf 1044949475913236548) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1630343) (lf 14630871130) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 9150422829054728552500) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 7305631303900850290696) (lf 5436465227) (lf 5436465227)) (node (lf 202317723467824) (lf 7453277327278972731424) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14026940553) (lf 119856968712216) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 8265096208204882935862) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248573974) (lf 7010438364923710062604) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260685) (lf 118760812396580) (lf 3260685) (lf 3260685))) (node (node (lf 1677910025) (lf 136349911810076) (lf 1677910025) (lf 1677910025)) (node (lf 1107989974220062870) (lf 136354475212896) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1008928926708973774) (lf 5903633724897170210836) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3547567) (lf 8781505959779352690736) (lf 3547567) (lf 3547567))) (node (node (lf 10625473221738958618640) (lf 8265060171711282511912) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 116561924366530) (lf 9150621005030519259220) (lf 116561924366530) (lf 116561924366530)) (node (lf 135805189808295) (lf 8781505945485701529622) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506559) (lf 8781650087062056714310) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1269899) (lf 16643981319) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 8855355988668131672116) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 7453232278088559411208) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 8781541979780278698016) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 8265105198911463276568) (lf 1220629) (lf 1220629)) (node (lf 132503030833321) (lf 131953878499386) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441764505) (lf 7010483400919983849484) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162395) (lf 8191210143922015158310) (lf 3162395) (lf 3162395))) (node (node (lf 972865490711134356) (lf 9150539909450900865052) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 32439015923739) (lf 8855392030659290234956) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622460577) (lf 1044926382947483668) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178845) (lf 7453367415764194721854) (lf 3178845) (lf 3178845))) (node (node (lf 2617548835) (lf 8855491090059883266088) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 8855446081551400173658) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803241) (lf 972865490777276442) (lf 136905372803241) (lf 136905372803241)) (node (lf 918820095219302428) (lf 1071984269562069086) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 253969) (lf 1117010364661170262) (lf 253969) (lf 253969)) (node (lf 6862972516324592599178) (lf 9150566944242804670516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132505178595533) (lf 7674701293364533772296) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781943) (lf 118758396182564) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136283283) (lf 9150359765465805717532) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 119860458373196) (lf 12148170899) (lf 12148170899)) (node (lf 6376087579) (lf 972870987395973132) (lf 6376087579) (lf 6376087579)) (node (lf 3227943) (lf 1044957170481479718) (lf 3227943) (lf 3227943))) (node (node (lf 837755303000948874) (lf 9150611967044938924060) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 11732412989545260630046) (lf 9150593979034708475980) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007363) (lf 5903651740395191353366) (lf 15504007363) (lf 15504007363)) (node (lf 3391851) (lf 972891881472655422) (lf 3391851) (lf 3391851))) (node (node (lf 88255274414891845003001860) (lf 8265060173910305767468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 113813212455107) (lf 9150666047623862812768) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857656139946) (lf 7453340374375221149722) (lf 130857656139946) (lf 130857656139946)) (lf 12080021515))))))
set_option maxRecDepth 524288 in
private def p37986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2413147b38562015c0d787b306ba078c8bcc2690e121ec439a912c8f671ecc78241d58aaa07528bbc03f07c91ece15881af1b5631a411c87b2a2eb442c13451658a1a150a885d10b0dc942ee061848a8e7745948b881af22ce45d47688ecd18be36841538243015204fc89690bb0ec61cea8bac1af056245a48ba8c711b5e341c09f80a1212145d615881af22e636ac63487b381521eca8b9c2b1006a06bc896916b20f945a611b9168a2e33b6c79b8c7d1b6a0a940548239027e45be0d6916d865242428b5c6ff0f421cda8b4c23b18e1459e19283271b4145966f38dff186e37d46c282b104720cb4054813f03664242508c52d14211b7e3d786dea2c7032c09a8116a2c3017c8a750a9819642a28afc0bd009f00e4027515d81a6007a8adc12101b9426e84d82689fe301847f85159858618d28abc45f0b95455605d90a2a2a702c422180888d931b240445123806a448a8a8c0c508a602728a7c0c508aa0272844c03b211145360a5804aa297155426b514985120b428a3d10d038d42b68568088a28b0aac83e474b8f621d2a8a1c061056e027220bc063082d277e170809c8837018c20d49dd93ba18544ef5141807a0ae404e513f864a41f289ec269000e05ba89dc09105d944d689a841aa27300840355137a1b61c2a89ac011013944ce3618088a103420410547b3827e42423cbc7b30f2e1962881d1030e0544c632682eca25f00c411a8025008d44b61ae837ea257436c38c5129872e0f72893c13b014e08e41529091806242ec3b187030412001c0029090a17700c435b86dd217542b6856820c8e731e1c39c51258a9a02243c8c791038d448e06781ad00b20d74196816f222642c437151218ec61c3a88fc09b091d447601d84c50255446e0d7805706fe05bc39d87630dcd44663628088a22f43740df5115a1b61af2889c0cf022d444615d838684c30164130510f8f721cb63d9872ca21b42c4376510b8f0e1c32884c263220f019c882c70f22071d8c36051018572089287fd0b10e151e9e3d487a6a1fb1b2c04447bf8eba1d9c3df47538f661d4a81bc707206e0b4287dc21b067143e6337852d0d2d43de05990f5807242f2879c2f706f60d8a878c0b521551ed63db87b520d143be0a78050a1db115c04e50eb88c6150a874c0b3218d186e01a86c90e02022430d820ea1cf098c84dc08921361c22872c7af0e0d438e0f185a1041d438604490ad20f9437e3d086fea1bb1bb486dc7a10d65435601a823921a942be0198089215e047a395c7b70e5543662af81daa1af0e6421d50d58046011a869c7b10d7541e683c82d2a1a33f9c3b450cf8b1e422e32c908b0ed1433602c803503c642fc13186fd21971ec438450ada15a1bfa864c035217d431e02e807491fb23f448581f712f11b1e3638088a18b150c26850c38df642fa860c45b0a8d42fe0f1820aa17b04cc02650bb808e000c08b50b980ce0b4435d90b78f621c5a85ac06308a20272859d0af01111c6e38d8088a1631e8436c50af8db242b63d086c68e371b2481681168d571aac38d50ab80ba066403a50a980660c4c09c8355022e1c8c36ac7af0da9429e3c386e4a11b423437d50a5835a045a851c039009942863d786faa13f00e4025509d8f621b8284dc7b10d89425e02c82a3015a425a84cc035046e08240df86fb0f5e1ba284bc1bf01121e463c886e88307017c0c1509581a204a2849c6db0f0e1c02848c117008e423e36a908d8f5e1aba367c7b10d9d422e3db8794a0ff018483f5089829e0132811c0632045421e3558702a10b0b1419e50838f721dfe3d9877ea1031c0c04486ab0d9541fe1608282830f017c0c3507d83c608220c3c0d7030d41ee168907981121c543c8c7af0d85014601c80508d5b1ab43c850778cca1a5483acfe90d0941ce2338432a0e3017c0c341e983ce07a4330506f824a0cf2836c06f087541ae3338684a0d3199434b471d8f661c72833c10120c5419633983cd0971418e17c8318a0c30e1c82fc09b0a89417626e9058a0b719c434b5059820e12aa82bc2fb063141560e5905382060672828c4df209f040c2554fb58c1a0f347da504d879a3eea3ccc7990cb11d5e3db8756a0970dc41b983070501412603781cf033d411e160827ea08b0afc1405043877a10ca820c40908651246349863b0f6a1edc3c54487890e0244248503f80360efa803c39d200d40f60318459073a106a81dc0d1021140e634e869f0bd140de3d78714a06b02442a1503388be133429f47338f5e1cca818c03f07be19f41ee502f807202ec0aa804ca05b1e1c36d45b78b5e16dc330502b85f60c5a814c0950132007a813c67d09a600fc22c83dea04b00fc22c83dca047116c20d50218cf2150280ac0390186405280fc0bb029e074a80ec4630139406e32d84d4a03319dc3465017817600e480ac15b0099404e0ab84f6a0231564807c455091d40362f485e30cee1982805c0c105d5402615e8632a00f018c22c8412a00b1354269867d20053fd603183991fe9400e2299001807e0e5c1ef4fff88a6123a7fec039017e013a7fdc4550a853fe601c845307bd3fde01c80bf00993fd6215845108253fce22983dc9fe30b0c1414fef83ca09fa7f6c7a50ed71ecc3b54feb8b7a3f927f4c7a31fcf1edc3da4fe583ca0afc1164fe388e60fba7f0c47508f22dfa1f7c3cd07dd) (ReplayFast.packedGroup 6 0x1b860e686a08d4f1e4c38840758db2046437080750dfe1c5c61b8ddd0d4e35240a68e108e2f078c02c82a706ba1c26134870b0f42443237fc2a718be379c71880a9035e0d748488d5b029a3bb203ad12d00ea30dc6ee8325028e22a2353c0a903c60164153814121aa1abc3d78707224d01d601d86a7212a01d2353c2a700b2078c1ae82690e121ec4362870b0f421bfc35381af006a0334373818b188202a411c8023011242fc004843d0b3e0e341e483df1cb101d6153805903c60d7413487090f621c5c362870b0f421bfc0d78035007630740548239011242fc16a843d0b3e18dc3078d710c66023c03a8128a25b0a9c01d8c5f1bce38c405481af06ba424484a8d5aa12305040c5907d8db606fa370c059054e1b6408c86e103c64244099814922521e84385826906ba30dc6a49107211a41f2894c2a7221b1bfc83ec035064a45a483e510781524352848c1e300b20a9c01d8129025e006c06480d1212230dc6a480a90472008c8869107224f098c88dc28b1bc9444e2bb8602a21b06dc70984c51c21441e0f1803500b21c2c38487a10f621a9c37f86c5001242fc04483c90b3e10f41ef8e0aa12302d4373818903a51b8615386d90232317c6f3803101520d7437081330292356c1218023008e1abc3d7870703a91b8601d8129048603241ae81af015200c405a8059054e42dc0c4816f0dc21ec4362871701120b5421e863708de3bb48488eeaa16f02d40e9407581920d7402c82a700ba09a4373870903121ec403a871722911b6636c8df5216e3b4285ec03b029e04a285bcf05202b0ac439dc05703c60d7413487090f621cd40d7832522591b6608c86d90e7637b409b8e39202a33f40c68325121e42dc0a5819aa16f00ec4548143025203446b150159c7202b46f681af054e02cc192804d0266052c6b1818b0f664262026c03b00991cee153805903c604dc80a873b19ae377414682630e121ec438b82370f211b06052828d031a1b0281bc0c901a21b9c387c70f031a062c65a470f99c2063c6a746c180b20d74134870f0ec61b04373800300cd1e461538790a02b078c01a82a7007602cc39d8ddd035202b4192823720fa1bfc3d090bd21851cee0f18059006a0a9c1ae82690e161e8437f83250e753bbe38587a10dfe00d4153913e8f2302b41684703a06e098a37dc32522e51b9e02c81af06ba45d40b746d9854e3b346f38059035e0d7409b8e31015a1b64679828d031a099438787630d821b9c88946d9815a0d740d782a7007602cc36c8289218e062436d90bd037d1b6e02c86ef0dd61e1c3d8870d0dc244f236cc2a706ba02b405981af00b200ec13287090f621bac38b873505a244b41178347229a06fc0c58d5a87a742dc38443cfa20e099209bc03b029e02ec0264119826e0f3c76d8f371bfe3c346da82a5035a078c3658e4b015a0464689818d065204f484c41199bfe1b2c72580ad03c6033c0d68057054a02cc1948237027a426485781e3054a00d401c8263219a1c2c384859f0f421ec436c86c50232022425983d3087a0f8c7b546cb83c6033c0d68057054a00d43658d13051a098c38587a10dfe0ca439d46cb83c60a9401a8329046e41f438087870dfe1b6c3d081170e1604e41318d69051243c21e7c3cf1bea3b447828daf00ae06bc1ae82b103c60cb48bc43cf854e1b9477787911bda36ac67e8057035e033c196811f823e3a22169d10d037d047e05280350072077c11882910056082438186fb0ec61ebc36586a90d821b7438a8089001201ac08f82d3071a0f3c23684b31e363fcc7904791854e01640f190150f223612889c067000605ba80ac1e300b200d4153832d22260cb40f18059006a0a9c1ae901504d1444e66b828d04c64056889870a9ddf0a9c7668de71b4233cc02c81af06ba033c14682650e1e1d8c373816f031a063c718902f1ab51b96372804b1bda36ac7779015027a38e280ad0171e453bbe19687370db61e1c3808035054e08dc10487b383be3a22025c2a70f6636140d9832d0096405488d80ad1bb9012e0f18059006a02cc01c8133009608bc83e86ff0f421c2c1318289027a04e47778ddca2370cb40d981e3006a0a9c80a8ddd2186444e3d086ff0e75430e02c80b30dda1c2c0df8263215f0624855c289218d40560f18059006a02cc11b907d0e061bfc3b187a10dba1c2c08b826301960a24777d0ab1a911ece0f18059054e1e461ae82690e161e8437f8035054e459c39dc23720f91cde0d78035065a444a372cde70dca02c40568eeb1c62405477646e59b42033c766835d054e1b9409987370312459c88d4737807202cc025822f054e431c0ea8289206d1b966d08033035e3b341ae82a703aa1c2c3d086d922ce444a09bc13722e237fa1f2c0350dca0f94357859f0f5e430a372c047004e44a47af4533a2a615343c841378e761ecc7688ecd18be379c6d09167026d075602c826902eb078473d4137819e06bc054835d00b20a9c09b817502de06242998eef0dca04ec71880b503a91b960d78031054e444c36c87a10e6e44b20eac13303aa3bb2299c5310a6642ba09bc03100b21b8c37287a10f0e1b64386911304ca04ec09b82891c6243c46ad47b38e76459c3d950918abe123a3d9c2b1006a1ecc61b8df51bda3614054823900b2078c0d9912720fa42446ee86ff026e1e846a4870b21e2)) (q (ReplayFast.packedGroup 6 0x98c0fd86f50e15012e026831f2022012c19f50458176055484f5027831e1b2a3d7c14708d90f260c68e89054a08c4052802b05221eba025d011046e013480883c9009633f482290271d114116152831f0f65409e05290a10e2a0a9414882d087934044152804b009a0c7c0f183c919ae0a3481382628793078c15283c9204f1c2c86f823704111c2686f8ff2879309a4131835d051a344a025d01100960f2479b87091be90f260259011009a0f246f68c69204e38e40a3831f04720a943d980a9210e1adc8978e88a04f08e4152831f066e409c09981491ac6441c35790a10f671ecc10450278e6a358c85b8189028a008c0668f0d035e441c35786b10dbe1b3c812c1710a2203ba3dbc563091d1ec68838d630e6b066485b43c9a0220a94025804d063e078c39a8c7d04723fcc37e90cb0792098a39ac1e3054a0c7c3d88239186e0d747ff826921961cd23d8c1e3054a0c7c7f986fd219609a4131835d2235012e808804d063e012c19fcf371bea3c14156835d035e078c08cc7b704d1012e0259011009a0c7c08c833f1c7237b40d282a5011204cc372c14b1ac6062c3d987b0867f0a9405981e3067e37fc6ee81a9015a08dc7f990df21ea430a19fc237067d1b2e06686e6867f078c1528ff30dfa432c134826306ba0a2472590e9034a062404481330f61012e808804d063e012c79b8df51e0a0ab41ae81e304d21c2c86f8209045e43bc19bc3370cba0cfa025c0b300963c3484486e4809702cc8449011009636d43658dfea023379c76d81af1d9a0ab41ae804d063e07543dbc70d0e720dfa299c0b10a651ec605690988e070a8c38147af80aa42e23d4c03521011e8601a90ac8c370acc30d479fa04e1352373c2ad0dcd1e7615382d48f3700dc8714799818207623cac1a722c51e4e01f91508f13015489c478785564332023c031008d05be02b816e841300d4104406b80aa01aa133c05904cd098e02c826282e3015c0b8406780aa019a1fdc05b07f505ce02b8172841f00d4107420b806a082a106c0350419046e019811a823b00cc08e41178066045a1fcc05b07f10ff602d83fc80d30154034426980b209a23c2c03b22991e0e3d487988ef31ea43bc475b8f521d6a3a1c7a90e851db63d4876c8e4b1e8439246f58f421bd2368c7a10da11d9e3d791328d471ebc35147498f5e1e1239fc7af0e911cc639f87308e431cfc39047138e7e1c4a3b2c7670ec91d763b3875c8eab1d9c3aa47478ece1d1a1cac79307291df63c987828ef71e4c3bd47458f261d123b7c7930edd1aa63db86a88eeb1edc3be47638f6e1dd239ec73d0f111ca63b187288df31d8c37c47618f0e1d82393c7870e4d1bbe3c386ee8d4b1ec435246f38f621bca32cc79f0cb11d7e3ce86588e831e6c32c46a98f2a1962291c75f0a450e563a0839480131aa400446a58d4a0022351c6a3001111b6053803108d93ffe1ae81af055a0dfa7f9c03522893fbe067803321491c5e0d287169fd700f48804fe580c24112777c061208d35c601f8ff28f2302fc7ff470781864042209c063082501ee02e807a80f3017403c46ff807a3faa112c03d0449105603184148833018c20c422d807a08b2114c03d0451089e01e8226845700f4115428780c20a1a13fc06104fd0a0603082808507018414146d980c23fba142c06105090f7e01f83de825f00ec0974131807604c203bc05d00ed04b601d812c825700ec095418180be06020bfc05f02fd061602f818487c300fc1f043e3807e0f8a1eec03f07b91b161ce90248d8700f47f246c18332055485b46bb81121ace0ad8eec811302cc8514075859243b2026c11900ea3b6c79b8dff1e1a0a9402b81e30112392c056804d1a260a3411b8702809b3cdc0448e4b1bfe013463e83cf1ad213140a68f76898b0344094c03b02510f3e0d286fe809b3cdc0448e4b015a37fc0d28f0d03c6015c15280b3009a04cc0a58d69031606fc37787870e1a098c132c289033a431a026c0b30099022678681e31bfe015c79b82a5212235a40448d13014a0a34014818f221102266ff90911ad23c340f180571e6e0a940448c7d0152099409983ce84cb42446b48dff011231f479b8f0d007604bc13281b11ef213147bb43cfa1aa1abc3d7870704c60f261458ea484cb008c11c80a9019a078c02b82a5006a3ddc26484c51ed60f247bc4089816a422203ac1190db201d46b882a7011209946f38c3719ae37b46ee823900aa0a340f1826307a61e42132c1af04ca00d41e78c6919fa38e40548239004206340a3846da22e011a1e7c057054e0d740f18269079e08e477743cf854e31043608c1084cb015c1538ecd18be38c4679835d01520634010828d079d02261328ded19fa31a48488d63028a063c7668c69047202a401a81af00ae008c15390d50d5e1ac435987af0f621e8436186bb0e32022403482d5083a10f431b846d21763c821e4c44b0112420436287b10d4a0f240044265854e01641328de7186e335c0f180a904720a34381426580b2424415381af06ba09940f182690e161e848945095983a063c608426580b233cc6ad828d019a063c132910b02dd424601d8149212901d636c80751ae337d476887099e0a015c1ae82b103c61c2238bc057019a062c0b740758db201d47668c6904720c9412689a08e23160c00f46ff815205040c5911721a9) (q (ReplayFast.packedGroup 6 0xa948b78dab0f6631a401080470d621b3c18f8129212203246b1820d831e2262102c11b0d760a946f68237023e31a48b78dab0076012c02e80b50d82021c0d88f250e063ca43d881491ac6008c88386af0d6242843a48205041a167c2d08f1b08be13348bb801b073e04c4199832f0cc108166f680cd00ae0a94102861d0c723c8422a90a4840b00d42cf82050b421a9478d838d08be449a078c32106561bcc367803503be0c4c0ff820b0d4a03c42b483ab0b42125c1cac3950e811ec663487b10e6a42dc3588d6303121b3c0668023113303b41898e888e070b2480e453388be14ca360c0b500ba0a9411b916f1b5600ec02b80350d8205246b180cd220e1abc36f8767087a460404e8f2105923ca4227844d1e4a3c6c2ac84cd22fe14fa360c7b10e6a42dc35786b11ac6062436f86cf019a008c812411f823637b405d870302361b0467e86bb1bda015c1529155029e36ac0678329023d1b0605d86bb023608dc6f682a505aa1b04381c1ad038d1b063608d63019a1ecc05d8701205a045c0e342d581760ca40e3d0891b55046e35d81e302360a340528059046e1c0a08dc6bb038e335c11b811b02660b5444c8147011230da16ac133016a1cd46a4814504cb428c61b411b8d76071c11b811b015a42e46f241b58296428a08dc1c719ae377435d82370096046c61b91391bc9046e16a80b50d8235241328237016a078c15280cb065206d47f98e130dfa1c04865902d04c609a408d828906b612cc86390a3039a4182307c4550a890b5611b82a505aa1b0439a8c37029202a48b68d848a6713341f142d5846e35248088de484cb42246c241c78d7645f40e3823703c602b48a641c7a2fa1aec0258265232a051c11c81a5015a078c02c9139232e4664381828905aa024405c860f038e14cc023802707d636640688f95029a04ac88e84c91f593e567cb8fc51f560e5c8c6460f847244e475e42d5847202b41528035218e01e40c49097037e11b421e86ed0de2009c86f86ab21920b541e5859f0c6e11bc3078f9508621d7c7cd4f959f2a40047d450dda1ba07028ccc2392259071e0568059054a00d40e35197847244e41e78d528a67016415280350a6546560568237217231428c9c0d10252042418f830d208f458c7f94265816643d48be86bb04ca464c11b80b32146411c0a5828b1b31464e35d8237225a1aea8c8c3291fdd099605986bb046e099286ac28f21a9463e17a83608d77379c35d8ecca31b13341ee500381720aac0f18035004e3d0421880790512098c3c390cb0b3e446480183cb1e89462e32587b6a313114c24447b7816a1eda8c2d185088200fc7a2517fa2fe07628c0d181088200fc78d5187803a0f0244cc8991bb9461621e8445230702741648f4ea30310f4222809d05923ca232cc7310cb11d7e164863284cb45f435d81e3037209943af5047815a411a3afc0ad0ebd4436886870ca2fb1aec11b8898a2a30a2403c508fa1be423a8a4c1e32291449e26691769133449c44c86bb0152454244cd12701521aec15188991cca45f28bfc4f922fd399602c81451a9e04cc01a813f1cc6362c06881290256447418f84c91cca3fcc72c81b1210e44ca8bfc18902e145f644c91272272389a8a4d0a121ca0824134910b863e0d6c1c54d6f82de442c1344899a24e02a435d81e300b2012c44c9149028a04cc05a8d6f22f715840ed517988c2400244cc899227244b46cc81511d7d226689c804103c60a8c12688990e6a354c88386af2142082418f913da132180289cc0a905460a2c86651278d76078c02c91272272338414680a50e0544e68a880a5182233ac808902f1969449e89381332272022462047098e121c2a89cd127026644e439a913ca27302d487a5127a24e1aec89c8c411c4e078c151828b04c61c2c86f8209063e44b48088d8b1a9e45ce0a584c4a2731aec8b99138a27f158c0ed513983c60a8c628828b04c61c2c86f8209063e44e460e9091227d45ce81791730d7545d619f912d1ba145ce8b8814f225a36648088d42a2e3027c85151278d76449c8a851638e021c9c1aa5153a25a330a8a8c1e3229b016485c8703051a33aa893c6bb224e453462080b32146052c8a2514d83c601648a4d0f105121c0a89fd12d1859449e35d91271882078c89f5145a25a362a89fc059217e1c0a893d127227b307489cd01118a144a61648386a24f1aec893828b2252053c89bd12d1b3144ce22590fca25b0ca4849cff321263fba894c0b52145449e35d904783c61d7e02c87028d77411c35d475d8eba1d7a88dc0b3009d445e0d286bf8d7e443637781be838f1abc35a86b70ece1bbc35581c708e20b52884d0db008d44160d2818b004611b2880c3970781438e1cb83c2a19b07840128263226e011a35dc6bb2199435601581e100ce441413150cd9c6202b485c8e7aa17f0a240ce90e8a173016414590be8d770a8c35d8cf3051a029486690b9045e41146ad818f0052019c35c90e502ea098a866ccf3219a39ea840d081063e0e22866c0a5051a016485fc1e10e0542e61218c5ea15b0e6c33050a58ab24592847c1b108861b1a840c047211e3fba35dc6bb18be090c35d8c5f210239ea84cc2c90711420605482a3004a0a2c0f0901104c6356c385873521b604cc0235047847a39ea808c2a3051600b4026433f8ac60762026c1e10626) (ReplayFast.packedGroup 6 0xd419f804b057a016412d817504ce31f408d8ca084cf43a416b804e84b73dd464c835d203e0cdc8b3837304b504661ae81af064a04620bac0591a2634c408dc35d035e111484d40f18096379c0788c5f02ea33cc08d8e31034a1aec010826708d9046e0258de71d9a03c462f817519e61a9c35d82bb01420084060811b055e3bcc35f86b121a6019c1478e7a8237012c76680f102ea046c67946bf808e08bc17686451de1046e6f38c5f0d76028408d46bb831206340c78e311ab603040e981571dd91ace04d84888d4f03c462f8ecd1db60ab40ba8cf301421a9c08d46a58e721a92355c0c10d551a9e6f38ecd01e2317c0ba8cf3014200843538267008d1aae2b184888d4f0634718818f1ab63b6c35787330d4b3ffc18f909122cd05d60788c5f02ea099e1208e7a82eb012c0788c5f1bce3b340ba8e3104ce1a940128e7a8d4b0694236400786ba0ab436f90e50d4e001c1344267814e02dc0c48e7b03c20094863804705121abc86690e5055a0abc1338edb1de60d6c8944175809603c47668de70d4a05d476d81d5857618720bac1d50332356c06681750dcd1a9e1ae81af02dd1a9602580b701e2317c7668de7031239ec0ea8edb0576076435280ab1dd6157c77646a583a600940f080470d4a356c0a490811b411a9635886f3062642ac0fd41d598be39ec01282ad06ba075438590db008e02ac77585630f3118761c383c987120c041ba4137855a0d7409b40f181e208bc8af804a84b7180454c40f19bce3b340788e3104b633cc73d80a3031a0694015828f0d7e019a12dc04b1bce3b340788e31010e096c04083c90c391a3e32782ea8c3b39ec6ad802d217e01321e7c2bb229d096e73d861d0d1e0f3c0f080cd005a0c4c07686cd0da61b7c37c871704b607ea347c61d079e07840d280cd01da1b44861461d83160f3e6ad83c982b23bb21d5c10b0222035418b43938c6618c4102c57d0c05071e8b38ffe826f069483e40f181e2012a08fc6210139046e86a8e7a81e31acc043c0bd2145012e0788ed11bea3c1401a82ab00ae012c099808718e245a40a3813f028a38fc7a58daf1aca1cd484880d11a0e0c7c88e812b01423fcc7a684c9210e06c48998f44810f04cc8b88ed11e0a0aac87b8d07023e081471f404b81e237d47828ed1009604dc6389169225a36bc0e38e3f034a021c16a8d06810f029c0d28057055600d404380b91e9244146b28f4b01a20534094812b063e046c870408780ba029c0d2803b00ae0aac01a80871e8a0f243b386af008e400c1f58f48810f017405381a500ae0aac01a83931e92400c03a80471e9e1abc04387668727029c0d28057055600d488291851aca43f406890871fe60c7c1d581308723034409841c79e0a44b46d781e300ae0aac01a81c7013e020c05580a11e92341c02e80751e9e0f3c7a285a10f0e432414486fd0e0a43c4865873d1aca09a430e80cd00460d7c31b86a50e0e0e4c1c88f4d0c7e1a3c3568740879f017403a8f4f1e0a0aac22983cf0b3e4324382873d0c3a18dc3db43cf88a60f8c1d5c4c91e95071e0f182ab038e341c01080470d5e4394131828f1d31071e01d81e3055600d402e80b5038e167c1d58f4d0e0614cc7a785a11e890eae05a805d00ae06c41d5843d089e460a1d5d1190ece432c3578263008e0a2401190f11ac9071e155878721920a2484390f10d6e35940118046810f0aac043844f20063d3402385330d5e167c85090c880eb00ec03a413781e23b440e380f1026e38fc7688f0503c637d402b82ab006a44b46d783ab013e028c0578d071e92428c0a58d65019a062c1e78f451d3200b402680ed05121b3403c86a308620e3c7a043cf9bea38fc6b2818b019a3c1402b84531d32078c1558035005a03b436690a10d4643241c6859f07bd0eae7688df5225a36bc1d581531e950f2621e844d23050eae7688df51c7e0aac0448d07040b063486a8e98826f03c47688137038f08cc74c413781e23c147688df5225a04dc6d7411b8882110c7a284cd1e9903b6016831301d903c635d8035054a046c6f68057046e03c4099820518d202a40a3813f028a38e47918dab1ac64244068831f025644742648f251e3606c40e34321a15a0f0a102c133046e37b402b82a5006a047c71c80ad034a050c09e8d631e4636ac068812b02524474264831f1e4a3c6c0e3c44b040a43f208fc0bb21e903c635d811b046e37b4025811f1c7206940788c69038e33f416ac021031a11b20e3c035054a015c11b80ad034a45bc6d583cf1ac60b540e38f2085ab0344791814d223a3c942219124838f02b405c81c7031206fc23686f1004e1aac78b82d1086245420e3c0b9218e01dc144843105a23c5c38c8027221103c671c8ded07920a9411b81c7232236ac0d280f10dca022467e40f199fa02cc02e82a5046e071c8c88dab007206940568057006a0ddc19080890296358c066818b037e1bb437586f10dd2437c84e86ab0ece1c5c168843d06c2027439782c90d4e3ca414a802d01e1071e0d280ad0dba1b5435586e905a206fc1448189031a43a467e411f8d76046c11b8ded054a047c04f80a918d20b540e3832f9fde083636e8205a10e1eca08fc6bb023608dc6f682a5023e31a48b78dab040a33f401080470d621b3c19781491ac60334106433388c61d7a197c23718d2008402386af2142)))) (q (q (ReplayFast.packedGroup 6 0x43a4144804c872b35a40c58e4a86bf31f4616832d212505d60ba8c1c8007012c0ea80028383069416a40038382000c0788f0d056208ec1928e8903be44bc84682088383000c0e0804a84b711841ef41c18382457c634420f85f20c5a0e0cc6904963c9a0d8c2331d1105a606680ec8007012c0ea8002804f031489840038006009c02580f102d237fc11d8cd70042011c35790a10de105a66ff8169047606c4357912f1bc906c615581e3214243947f9837904d105a66ff81691bba08ec05b82ab03c60c947f986fd0e02432c3778263215e06fa0b4cdff0556078c11d83251fe61bf484390cb0d6e098c0238289004643c46a44027800603c41558059006a012c0b480b70182031412d80271a26392c7ba8021047644b488280471b6a35a47bb86af01a2053488e876708863de2013c25b0556078c1ae82690476009a0b4c00301e208ec00180f10556078c0e081af02d2344c01080470d5e4394131828f1d4905a60d7825b03620aac0f18059006a083c8788d69019a008c02386af0d62428487286a30d9e3fcc86482690ae619d41af816901de125c3cb87b920b5070602580f10006186c15581e300b200d41d4802704d20d741af8d130042011c35786b10d6a42843b390d30d9e1bbc7f990c9087a0c7c33a83951ad24244725818d00d2070420e854908d63dd4246864d1ef50e5636f8394804f0aac02c80350e16432c86d90df2232011c864843d004e00841e5859f1a3a400469143a9809603c400183a90c360aac10783d11c96431c0c482ab00b200d40df846d0dda1ba401390df0ece3d7c864843d0796167c8008f6a87a3017401d82ab03c6016401a90f11ad2033401180470d5e42843b386a3219210f41c683d1013a3dac15e83e51efa13342278f7887530aac0f18059006a0d74134870b2196436c86f9119225e011c864843d004e0f2c2cf8eb120023ad21cac0cd031e1a8c0b8806901de15cc1e8849d07520e5230dc2ab03c6186c6da835d04d21c2c86d912f1b31186e155916e841f0a248668ea48007012c0ea8002826f08cc713411b84663662003c383217a03641ba400381e20aac0f18059006a012c08d80bd016e03040628c3718fa3104608825b19320d740c686db1ade09a400381c10006432c35c911908d601a208dc0f10556078c02c80350096046c6ff8c37026e37740d486a519ae1aec6c286bf064a06fc37686e90dde437c3b3820f087a167c30d8e151c2e191480446bf83c606240c88d4901a21e140a5822f02123794186832500560a3c0fd83550e4e1bda35dc32d0d4a335c6f282ab03c60a3c131870b21be1a9e3818ff28d4b04dc6ee81a90556078c86190df1bca0c9435d4137855604dc0c4817319ae43546f241738332352419281731b0a43bc1178de51fe60c4c8b14173864a06646a481890366032c08b86d70d9e03b46f241378556078c0a78cd71bca0a3c09b414f8556078c8748de5051204de1198263064a1c2208dc0f10236053c0b982ab21aa3a9415590d5026e389a0b9c0650556078c0c4818d0e1e3104725835d04d21c2c85886f50e6e362c81b814b0f0a04241178e27061a00ac14781fa829f0aac0f1852902e631f41ae9027029e09a20b9c2ab21aa3a9415581e306ba1b9c813912304d2032438590df02e642f418f8d531fe608bc822452980ca0aac0f18189031e05d463e9095089b0d7413486a50e190b960a481d282eb40546b4904502aa08bc89691931b6905ce6a19045045e459c7f9411b81e20aac0f18059006a012c0ba811b04b60b9463e8c1118820d74891805d0db609a461681c10e1a432c01d8549214e44640b9843d09f214a464e9033013a324415e844d19410b961728d13026e3382172c0f10d4e06d412d82e51c960aac0f1910d217e098a353c2e50e6636d2172c2ab03c60d74373912304d2033438590df05ca1cd409b8d4e85cb04dc6c5411b82ea03c415581e3023631f41ae86e704d203340a7c70d0d4a307208dc17501e20aac0f1811b1a260d74373912304d203240668cc30e1642f465a878521be0c7c353411b807205d407882ab03c6016401a804b00ba046c35f81990dca35a4375870b04c60a241728db5029e027421e831d1d4a1b1c18981b1114a3de4231860085cb44b411782e48237012c0ba80f10236066437287330e7b36d4877824b1ef51cce8968703845e013a375c0cd0da203b475246e58556078c1ae86e7224609a4066870b1a86437c38190ee8d4f08bc7f9417581e20aac0f18059006a05d4375825b0d4e31f4608835d0dc91a9e15581e30e661a9a39ac7030f091cce0c482ab03c643a414482630e1642c43998e4b031635a40da82668e6706248748289009e1c160f182ab04c61c2c86f8703845e1bc61928ff28dd705d40c480f10556078c02c80350d7e31f4608835d035e1b9602e82690e16432c85891190e6e10f461686c18076027235fc0f10556078c02c803500721afc689835d035e09a438590cb2162446439b843d1986053c04e83730f891afe15581e321d20a24131870b2162437c80f82670e6e459c6cc86bb84663fca133d1911b6905d60c480f100960af408d826718fa30441ae817518a20b5c1b986010466269a133c2ab03c6099c353cd130e1e0d74134870b21621cdc0da8cc284cf0624133425b835e069472541758312431a08dc2ab03c6) (ReplayFast.packedGroup 6 0x16c2248766837b1dec3a041b1882e435c20d4173805200cc05181730f2a05d636a86b882e7064403341698afa17f20a7c0d72179046e29e850681e3035c0bf40838afa18c2040c327022d012e06d82fb02fd010e05e811a805b14dc283402381a6064c0bf40078a0e060a001c04b0006008c0038c69005a051c71c402d800e31a4099813f028a3c8c6d58d6301a204ac2648f1b01820fac86c8f208047000c01180430046027c001813304ca0204011808300fe00b40018133009605a40a78173188203c405181bd027a30441af8c2d00ba00ec06883cf025204ac64e831f09663fcc380876109fe14d20b9c023013e43d400141698102008c00181330096021c62080af1931053e04f81332146053a03ac4610745008e001802300ea05a40a38ddc82d301d4011802d02d2000a0b7c5850e2105a6155823b028e399203ac023005a000c099804b018201d40b48e0f03b6157c708416982e60304155803500b204cc0ed823b064a3fcc70890870aaa384c22181b721f901d602580c1000604cc89f804b000600b4011807503aa05a209bc23b026d05a615581e3006a0164099844d1eea08ec09f8f771b6a0344848911d063e3de48478ff280eb07541558075028a35a2011c02d0556078c01a8059000604cc0258081004630dc62081a5029e05a406280f1027a0aec64d8c2d01a24474094812b193a0c7c2648c910896446487e90cb210e098c7f9879b051208bc650864905d105a60d282ab03c600d402c8133193204f464d8c2d01a244740958c9d0966110c2a691190ece1b2486586e90ec209a429a816b0389053e6208143183904de155839482330aec1754081809600b4040902f186e0754078c2ab02e90206025802d03c6000c0998081186e03b40c481d5026d03b606081d28103012c00180c121e900b6001802318be00b40a38e3080fb0e7c330402d800604cc776804b018245ea011c04b0006001e09980868007012c0788003013e020403f8023000e31a405380ab014238e47908cfd005a066419f402d9bda3a246b18235005a0aec08c856303120762016c23503be358c7868313064a458c1044007804637b4001807d00fe02040788007005a027c0d880812146052c6d58329065d00b671c8ded006a358c066818b1d12077c01681690d9a1b7c85086a30e2e05c424e823303be0824105857305ee0c94195865906c1001e81780f10006008c0038cfd036237b403f80810096358c0c780ed05763a2408cc0cd03be05a436686df214205bc885820881db008c6f680070006020407880ed038e36aa076cf0d065a083439b4007a05e012c0788003004606c46f680811ac6046415d8e8903be00b418980ed031205a436686d5214246441048dab063e001a076c1df203e43a46d5828901da464208ccf0d064a358c08c81891d12077c0b4820921421b3208cd01f21d236ac74482890e6e077c016831301db07ec37c86dc8047000c040809f01e2012c08c80a7015602840118ddd1c1e335c11d805d01da0aec3c98e0b07d238547048e110c9a10c42af848681db37fc0f183251fe61bf4865826305121a3c04d918b1c29008e0018119014202ac0538081013e03c4025802319c234ac076814f03aa344a0a7c1e306ba09a438590b121be1cdc6619091063e08ec7f940ed80ea344c15d80ed045e009c69740ed996a033403a8d13057645243669153029e06240768cea829f074c0a88d2c80eb08ec1ca40238006046405580a7013e03c4025805d004608ec0a782bb03fe39848a286c100ea1e4c733838f1cb107fe0cc82e522e9053e01180030232029c07881e30102053c1d48e4a829f078c878828904c61c2c85890df1fe60c7c848916704cd008e02581d50045013685683be80470464078823b00060464055807d0102027c078814f07a203341ca802303c600d47528313009a0a248638079031210c40768f5f0d9a1b4c35186f9074e07fa1e8c1e3075235a21e5c45307bd053e0f183a91ee9046600180f1009604640a78c36836b115c319414f829e05ce0ea8dfe829f0f2c0a78cd7014637748228de5051e1c120a7c3cb064a01fc04f81731bba02bc70786a702e637740a7864f03120c94380902d0dde070c1e881b51b090f462a4811d0a5a403c70943cb9a92379419283130466411a0b9c173029d046602581d502310e3e2d08787051201e423f82ea85cb066417241c78342407a08dc24b009d046608d80f103c6000c0408119013e071c381912d036a36d20e3c1e30102027c1ae82690e161c3486f87390de208bc3c281c68233046463e417598a208cc1e5411b81e2078c001807d0102027c08d813702ea0f4439d8d691c9603340578f751d4a08cc0f18035005a013407682890d9a01e485086a3086243241c68f5f0b3e3fe41c78f6a87a30f4406686e71a26028c72543d19a9e028c65a417581e2078c02580030102046c0ba8136872b078c1d441758dca05d4896873c82eb08cc752413798fa1b2c60e411b82ea046c1ca818b026d0e561198d52823705d40c48529023608bc877835f8466314208dc1e3072a0d7c0f190e90512098c38590b104ce1cdc08d435f9a260d7c661439583c631f4616835f86ba1cdc87f826882eb05d40f183a9072905d61e581890a5205d480f835e8797078c63e83a986ba0c94384826886bf44dc1af9153005a)) (q (ReplayFast.packedGroup 6 0x3632718c097007a00ec71883369a7f19e460c4c21813200fc01d84d70a89306601f803b09ad020e0418c170d360264046848f1f99305e04c803f0076151433c84d690f304f460b486d984204e460c4819828e051409f8d3e8107020c0998099011a1a6c0ed848f1031205e77f8fbd0b423f7a041c68b0f8e13a471c881701060264271854509d238fc42683cd10d9020e04c8097007e00f433b85c70b921a6c041486d90f2145c4364e3f807e00f401d8dcd06523ba271cc097007a00ec19b867b1c630cf418083869c4f05ec0ce4e218d760c5a6c6c03d00760be419e4819807600e440c8c2f027a310a40cc147027e363240bc8190a2e205a70ac03d1c2a090c1208e789c2b00f401c8c5b047a312a3aec6730eba4192709c5f90bf617023d4c2a50f51384606d80d50339383e18083709c1712a40864e09a0520f7a6ffc57d0c0937f6048815103b537d6313857d0b8137b6048808f0c6937a62178de78732104a0b8c0cd031e05c26f2c1e90449378e1d086609bc302340458ddd8732007a6dac401023536be0cf81a301a641c26d5c04b063517d622e85f5074210526d0c16707ea142a6ccc6810cc1362e1d88d858ad616326b7c1250d0235a628386cf09b135961d7858c9ac717b484186929ab7102421c4d538d0213426a7c403086d353621d855d095135263058d478ad61b342f64d4385fe03fc18d4d318c1215c42f64d2f80e60a72696c4e7095508160318061040934ae165863c9a471db43c74d1d80ba018414f4d178eae12ea689c06300ba10da683c1f30b21340e23a863a998b018c02f850a9983340c662841f1981340e21084251b8933f66dd83291dbd33ce298852d11010026394800899cf04fc6454ce19fce1a5241fc06300c2444c02e8017107d337e1bd870c99ab17541164ccd820a0c72659c3c1095d3246332868498fb197c18b483f878610e2410c5210a2a21a238fc76f0e3d205626d84aa90170a3c1458d028feb339c1468e928fdb1fb40f881f70fe91fb63f681f310151f9e031805d090210da3f2c56b0b1d1cbe7428d95065a39da357c25f07ee3c346d5832d1d99111e02e806100be33346f0828d1bc50de6010804680a70de40298cb31042004c094813101260e0c22345ad8b5a1982223c865012a024c031806109c61a7434d82d50a860e4c3008cd5088e1f843f187e70fca14ac3058f8c888f05ac41f436584be0d942f782ad8efa1cba0e2c37b102905b60b681c480a732cc41080130252024c02e805f00a605340a882ad07060de43ee816b03890de640a837b10410ab616a883e80a70b54029883e82db31f46a6818f19bd014e0b68cb31042024c1c188150fba004c094813300c2017c0b58ce11bde380c80f82ad06f2014a0e2cc911bb5014e049806300ba014c00a805f1a96384466c8c3906920c9401480310142011c6f486af045a07143b38e21088e16f47064ce180ba017c6a58ddf032233620b6c093071605b242ec48f086d05b616a816d107e32cc41088150fba05ac04a809300c6018402f88470d3e0e4c42e837b0c02381c305885482db004c094814b212232cc410816d0a361f5a0b6c2d500ba017c0b6837b0fc2335e7018e4f031a345a16ac06300be14320b6c13306f6017466a816d1c9e345c640834905a9335602f8e02996b017402f81cd033d32ce02e805f194242440d04ca180ba017c0cf4c9d80ba017c0d04c919a8e064466a4c7d831606346594c77831e338a411c52b104531c615f81e5044d31a632986550971317e09284a909aa135c22f900098a307ac0f6866098830c1c61bc66103da0dd22aac5550a8930b6723818d1bf93076284841a9533107c2148d1293bf3f142a68e62934f19b434a4899818202723e2c46107c51ede3db8c7704763b523dbc2370486319a3dac7b50f451ece7ee8efb0b423ee2265c4cb00f91e1e01d87868f63136c82c47a78e7a027402f83748f3718f43c9c6ad0f551e1e01f84d28e9316f41164067a22a019a39ec0610582027239dc0db20e11ce62bf87378cfe19821e9c091011e18c2130c2a305a20f4c13047358546078414582628e670244027472781ae04c238bc45f07c51b3e22c86ce823b069c859811c8e230dac777470f8bde0da61bb825906dd0bbe1c383690c390b9e177808f05cd1c3612f860b1e291c2e7f486968e1301cc0d1470588c64022381c69d14911c0632e83168def0c9c6d146f18ad2163a375c5a50dd31d8c3b446e78ad2433a372c10106311b7e069817e8dbb182c34a46db85820e2236bc53908291b5623186328d9f0e741ef46cd8b1a1b2e3b687808d8f01cc15046c1817201e235fc42f07320efa35dc65f0b351ad6204802c8d630bec1ba46598cca15dc20485070cb217f2353c6070d251a961de84ae8d471a0426c468f85f214a233ac6810675196630385250d2519360bd861b881214322b9c3bd0b3514a634081250675127613a8374892f182c2f8448d8aee17f2235c4090a0d113e00f844d8af61652225c681024a137c26a43e582f614221e8c57b003d0f3e160838687530e942c643958af615e400f405b80b601642f8438f85b2277a1afc1cf01390cfe083831a865f09d42ff432b8aee165a155c27506dd099e17d836e84cb0bd41b2423580b601640ea420d820e0c720ffc7a70f0107562b585f2838f0b041b5838a838b) (q (ReplayFast.packedGroup 6 0x47b68d691eb8a2e47a62888b2aa3cf0bc41b751e5967e478e2878b34a3c3144428b8a76a3bf144428e851716d9477600e8280879306041e48372a3b709640ea51d98a5a1a4a8ebc34513d5475628b8918a3a71eac3bd85a2a3a315c430a8fe887a30f442cb51cf8efe46c28e6c51f2385472e18091c98cfe0cf28e3c3270975471628b8b3ea387145c49a51c1816e19428dfc681024a13528dec34d113546ee34d8b46a3731db46c551b786d21a528dac2e305b602728d9ceb51e4d46c62b886150bd946be33f8f26a35b14240bd91a18d3e46848d5d1ab1621468628b851f234146ae28d892ea34f00ec26c4941a34e46ac4a0851912ad46ae28d852116ad469e28e85170a3e251a8d2d1a5234d46a64af852116c1469e57d8521125d469628e851f1259468e58d90f5a1ea290a8d0c69f1269467e1a789b09efb3df4527519d8c2a29328cdc58d23333fb4648519785be0a6a8cac077053d464e1d08586a3230d244cd518d8d46354c09284f6a317095c77582a0a30b0d3c4d451838aea17342cb518182fa14228bfc67d0b8145f61808738a2f70e7422c8414879306041e45175885a193c14e5171871e0a6a8b7c42b09513c8679084d2a2db11442475169866e459e0a9824ca2c7178462f515d86a223028aac69b09e9454e03184a909560e648a8c0fd003d44e6039827100c64324136903d2272453c3e98451090a02728a7c0630732129c00f914d82ee06828a4cf4d20ed442e5f48c0b17ae442c60351459f1a34c289fc41b08a210ea89cc0630952134c1cc8f17003d44de07c915aa267018c25484ab07324572898c52d178d44be3c0876d1b0944b63fe912790c20d14408512582fa09c400f51238032006c143911d8136106a88cc69d14a5443600d810ca21718347df51098d061a82883c34f135d441634d8a52a1ff006483850f786a222ea87ac345153d43961a888c8a1c30d4445f50dd868a2a8a86cc351118d432600890c8a1af1a7c59b50d58d362cd2869c0df0e11433e3ba878aa19b0db433050c98132106a861c0730fa6400c22885950742106a85fc48f0186067a85ec67d09a142e633c84d0a16f08cc2d250b3874242c61cc859aa15f07b42cb50ab89c21342853c65b09a13ea63be83771f5142963069076a13b035c0c0509b8186123a84bc45d0c61378e6f1841aa12b173c2ba9074a12717742ce508f8b9e399a846c77f21131e3431d508188f218ea7dfc5311f7d40de336860d0d252f0681b8bc0a0fb031417650758cee1702823cb4f0c1a2d227dfc3cd1f7d40de3068bbaa06726e41a08aaca05b182c30a8bf6a04f182c30a8bbc9e9b182c7a65025803e0c24330501f89b2134409184f694f341dc30a850f14f1407609386a2a02b03a4073888ea02319741b850038c9610ea7ffcf0502c53fe60078097050d3fbe24787d29fd30f342d14fe58c163b427e2c3dd0b953ed630590769f5b1df47d4c7bd0d293e6e2e882ec9f2f18344d34f9585960a827c6c1ff20d53df65a8834f136d3de63d286849eef0a1c15b82a09eeb2d1c7b5c345154d3d3e0f282bf050d35de5488a8b14e211e47da4d739aa235cc2a68d769e9b18545464f4b868a2aaa73bc2c30c61398e0538e76982708ec8b7480b8cda398a3fac80b0fe91b8e26f8c1281df119c37140cd819a03ba035c02b00d5326664c8fb88f3b02b43ce4297816e0a5a0c7c029031d1d2616387488f2b00cc3ca478981421e2269fc4dd1a7d1b6615f86d89e833d0403c4f4982f6142a7a2c05700b209927a0c08f01220a0400e84149e53118c161809c9e4f0c0419c4f2583ea163a790cd5321213c6e15c822a9e2f034400d84ab07853c3632f85c69e0b04bc1c881649cf7077c119820898ef39ec63b8dde983f20646188139183d3bce06280c10ac93bc6340867f07c13bb677686810cfe1c5a776c45f0cc201f41ee83df0b76033a371c3eb0dc5348605e82ec98bf32ac62f8fb8819f1a04266833c80cf348464780218042019a051c5911a4618f2040c13d019e063405180809dd702cc03b4ee981a2052c0854edf8cc242b476dc581003d3b4633290750d2535c61cb8d709d9b16cc12d4eb583ca3f92758c2b1064a1e82033c0a100ce011a172c0bb213d0b4e05a82e48103069c16980809d4b116c28285429c17160c20385fc8c5b0e646f182f91c1518ae315809b0c591bd613a829a8dd715a4378860d0dd50a5e14b90c68d7b1af437a81fc8f53077c3d44e9389f214fa73dc19103163362371cf9307da3eca0c7c191014601a2077c029031e03ba368c6d10dc5310e25784f6987f30f462183e7187d30be1f38c2e9cef04ec86e804680d70a440354e678aea1652732c42f00ed398e30685a29cc300fc01d865b09b132661f48fa298bf0fac7e74c138d02317a3d4c2310f51109664c8425182539760bd8e0e9cb343748974e4b8d521e8a3d6c5750b2d1d1e32d84d687e70fcc3a387ac9c8f17a42f385750b3517262b4858c8b8b172432d85c4995f19943494c17881217f208ec32d056204723e9c07308751f3e0fb85908107305c34580830f9e023409981db195e1f4c09e803b007230d2657c03f00760fac6e7813b1cb91f4e01c8c488f9f020c3e98c1701321a6c2a284e30f9d1f4e01f80391f7a0fac65747cf8f9e11e43e94c17810600fc01c8c1719520fac7db4e3f8cf6) (ReplayFast.packedGroup 6 0x40b45fb8531240214049298e22a4ef485488452758c161e943d1877f1fce125c27e8caea4e714c4657527189ba12a2937c60d0c7548567d49215247949b659f8345154949ae2e385c324cf11841ee5215877a45be821864b0b393ea67d4911d88b6150a7d4c30d24ce0f9481e916f07ea3ea485c90c9082e117484a850f0a322d8c88e8b6ea1930ef4864859523fb1a2c2544fa9889e45bc9338fa907ca1464287921523fa4042934c52d1da13ea61f286a11f520ddc1c090970a1e40f484a83f5241a2cba933d16f089e0f9481e83f50d4242e4595923d163e0ef4298908f24022ce28f2c4e923c9499630585ed0ca61a52931c377235d4986271925f8bae406292cd259167549762ee868ca4b7181c31e52598a2e2c5a92bcba316753ea6180867b1f512e8e28b850f1745495600f83071dbd493e1e6880aa49b11e48fbc66d0c1a14b4248516fa2de47da3b7c6f10ede1eac835523f8732106290ad0c90ae548163458594a1930ef425790c90cbe15ec1d092510836034c22892550301113e34f844ea2eb04a426c444f889e45d48fb51e5820612c28bac69f22e946ce28d8b3aa2ff485459d5175889e45be1f28b3b0a3624ea8aac2db0499453e10e8381066d113e34d844ea26314ac898513983ee07d44c850b989ba42e288ec52d2401113e34f844ea09729fc2878a86a0234044289850f16fd40465f0851916e913ee32b8314889f13ec22791e49f5346cc1b74f8d8cfe16043304c418712412a5e8c0b7218d29e6298852b17a11e0e3c18be10a2a25da3c1c50f0a3625ba366ca590a2629da27dc69f09f6113c366841907320e8400e841708ba026c864903d235a0fd43c19153095e040c7c68a4d22fa47ec33e84f48f0710641d0801b003a105c22e809b207a0fd40c08a470f0640445264783a40214ac52446cd889e1e0c00c801d0836026c366827123de0f22366c44f0f06007420d847f013646b427d869f2192018c1fa924d14f231041d291390d9a2932620c01d0836026c21d8fa900c612bc0cb904b18820e2433f8a4c94f3292c18383bd23064474524836f06ee29e2366d23f0ad6096436681d4a27315ac36691b09f530fd47c64783a35a113c34f90c91f524934039878322a6453c21d84af22ea040c89c91549f5346b427d844f0d3e4934902924f22de292c1fa8f8d0cca15ac8648fa8a2df40f41fa84511fea45bc325864708360e84257810322fe45527d4ca4d1f5210bc8a74fa9a19240f403183f5087612bc07e8197003e0e8492b86070c4a17b47d4904aa4af494432e85cb23f63ad41628372a2ff3e348bf8a4ca49f4324180924f24a205dc92ac063003e0e6421d9253832e12ba928c37506e20b04140524f88a23fd48b7841b074212bc6cc810322a9481686483bd21664474927841b06024812927c3bd2166447420d837502ee40a2926c4fb089e1a7c92689090a2a29da926c50f0a36241a923c34506a222a227dc69f089e13ec91e5011a2fa0e2480891faa47b48d45808513165548d628791998a322bfa27dc4fb235a113c91e92470d3e43248cc8073069e0d44926850f135e48d445f524d80e626c4460923585be040c6978271229e12ba8ccc69f0ad648d4287919913e5492e0fb858f24931dbc3d58684a48f1a7c86144fb8d3e48f422784faa48b040c25744fba35a13ec861878324872cb42878b36a18724cc28789348f070ef486144fb87ea13ec2878b2d23063e3459744fb87ea2cdc59583bd230644743328b390ae246c4900920d0f0213ec3c1511da16644748f65241860236628a7d14f22a548fe00c83071dbe0dbc33f8388a47b113c34f9218a44b14c45e652218cbe0dba90cc5150a362caa8e7c7810ef2168a227c44f07ca489286bd223167d242e2ed859c889f435c8d6918107ca018c90c8405077a242c34f834f239e146c3ec844f11e5473e1de88431362113e2ed844e92170ef490f83e507ea1a7c8e7851b1f1a242a8e7ca832442473c3d2523b8d3e485a91cc57b0b2d48868358a82a43f15d42e68594a24b09c414f50d787ca435c49f90d70a36488286bd12507ca487c86b893711f648de2b59198a1af1a7c892921f0a36435c91ac56b13ea46660fb91990b1d48ce1a888c2a46319f4330521f87ca487a917c2150b0207ba916c4a924570e641e05229869628c2913c3a501be12ba912d2212447146c49f52218d3e2cfa8b8ca870a362432892d2190802101428483e500c645c428d87d9224945c634f8843224b44948b8521f8d3e4876481851b1491486e180838106dd484e90989510a3225da909c5210a362dfa4a4d2130a32146c4a452198d3e0f9490bd2151602148449a52158a32146c496521396ee14844b852118cfe3b7a907cba10a262d6a906c6152362420c4d3520b860219ec33051eda3f20a02502ca050a1e281a4abc26d1a5d25564aa850f0a2a255a4aacb9d0a3625528d6d1ed235a1a7c904cb0f0a1e2c42903c38906dd4816031809b07fe007c1c4830906dd480e16f82a09f1b3e348d85201a362420c8f351ff83ee07d44c651f38a3e47ca191c323097547f61a28ab4a3f717042e585d5044947de8fb8b30a3f315ec2cd51f78a1e2cea5eec5110a2e2f728fac0df062947ce288851712c947b634f91eca3cf18543368692a35f086c8d7478386ee479c3c151f18a2e2caa8f7c073053d))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac92952bb8a1e2cb27d6cfad22a315ac2f7429583ee0a5495d87e48a7b05ec8a892bf0cf20b541f2853d0a1a30dc8bd841505f60c04184839918824a44938808f021a01e4271819f2583052426b515182f6454433c82d507ca14942868083080a49f461bcc3724a14afe0bd83e52087410c28652bd83ee1f3c14a92bb8e261dca95cc4010a894ade28b850f173d4ad628b850f14c54ace1db927ca563348c31f52af8396031a956c34711454aae0fb86f0958305ec28648d99582236408a8b94a55304340ce52a7858e3792952c0910a894a8e1fa8d30a5430d24454529f859a26aa94ec37704b2099a839c3f520e54a6e16689ae882f116c20b528f859a18f2932c875165d47a61fa83a508650fde3c5863a85030a048158a4920560a041fb91e18a2e290a387d1e916210a0618682808d7f14b481b428185021c3c0bd86be8d77145c5874281850247840bd83e50d76143422d90b1082947868f082818502176442e868b0d0e1c3c0bd83e50d7630842cd83b924fa499436dc3750db60dc2932c17b24c91c3e38783f70a2e4a3a94cc7630f154a5634d8b3c9eb314745be470f85021c3c59d86bf252a1a6c93285dd20663d6494b89f49eb31a6c7ac5297859a26c294ac69b205a173c35f52658d76482a8f6c2b706dd1c3e0bd91e90e1d3d662ee85cf0d160b9c3158f588e1f0fdc58844978f1a1e2c3bf8fe70d261a64329870e86d31e343c5877f1fce125c1b4926494ab146428b8a54a167182c338869285030a048f6817b07ca1434859929388b610528efd26f0f2641aa5aad1df16a94a460ce81a1016a01e25cec01d077d2d565ce85190a1e2d525cecb570a262e72947c50f161d1cde2ba8736a3db0a048f0d1df07ee2c3c8c8c51315f5404e1dc859a9c9717442cb4a57a32228c251bc6670ae2392c83544cf860e0dba140c4cf05021afe2cb86bb8cbe15ec928428194ae1a8435d83b9099e0a041fb85930d7e28da7dfc5170a222f8235fc3e505aa143435f81a1033e404c7df865d0d021b6c1ba4fbf8cc2308493e428186e20dcc7df8307050128de35085db14ae0fdc51b868123c128de350864b0d76164c26783b9146d47868d391e1148528de330854b06120d9c814841b086e017493e80970c39133e35086bb077205ec0bb84cf146e017c2a1809907a128de52b86a10d760ee42679183146e46b632d8596a34f1404539caaf068226ea280c34f068a2682267ca570d421aec1dc85930c96176c2808ea5086e065c0ca911b00be05ec2a1809924fa19842618681099e29ca8b7c34f112d400e81088a294e7059460f8a73114528de0bb805f0a9638248d392848d7745bc2ce90030c96017421990b3146e1aec1ba516f87ee05ec8d685431d4a11542194a5794ae45461f2817b0a8a4326200850c8f6b1ed46485055869e26aa821c45b0a89217602e80630116025442e4fd599523edc1f58fcc9f7f017c005928a9e9b3f3c737854d1fb135de93e836e97cf0674393815e85030a049424a7d80be00549284a73983e491c4654a578a82140628086a0946f47b404b8277250914068d683f78d9a0fdc28083e502f6143422d8be48a0314041fb83bd14ae2922519c10320aa01e40d0499d8ae218242f748a58cd619a451943f787ee0f940bd84a90a1a116c5f385449107171c2e082190c610fde1fb86cd85f60cfa1fbc50122a249c434d90430d9a29b48f28883090e0fdc7a684791fa50fde24386cd0bba173c6bb862b0af2482c1fb899d1f7e22941a38a3687ef29cc52f8a7d15222a3429383f69e9b29cc52f8a7d0a6211cc7e94d77890e1b342e7862b07c235dc7a68fbf88f2182c7ea8a6d8a5a14ac5364f4d94e629f45468f4d1f7d410e34d90c9208610e403784a9091e1a2c04c916f0b2945469469051250e166c25780fd0af615e48a890291cc3150c730499d8a1e2672140c09705014a3692284f50951295e28c850f14ad4a2e1b8837300c249f2944c05f00c20dca943c08b03b63282942d27d003e4a0e0bb9250a50315347a8527f9c9e3dfc2a68f86a4fb0c1c184801ea46b15ec0f75205a40a0d0c1a689a0a40b22a41a08896a3ef2ab45558d31155146663358669154145be2bc915100ba3fea89fd03d22e940869239021155d43560ce81a1016a076a810c34311953fee89f84389f532a941a188c08a0314040bd850d07ca116c5f2854509522f9e261854b0d7649425f2c3bd17930e6420a49a78c1632ba441c54124e20eec2a0902109ba12ac07e854b2052150a2a5c3070af61982280c5011f5248f47fd90428a03152c1de92350a0121d62b886150e1e269a2a5d27d22de14048cc8fa921aa10e402e854b0d42020c5f2454b9f524354821846708722f24441860b0a5a3ea4821843900de385c02e854b0d4249c4257887521e245449028e70910701744418be5a2a215ca5e4cbe717d249c48478bc923ee2f9293ec50f0a0149ee2e7868ca4f319fc10d85750ba2170a8b7cfa90a0245bc88452778c1a12428b7d16f2469494e2968b1c87ef0fdc90050fb8cfe43ea280c501165545462bd857922a212ba280c501077a48f290ac57b0aea3822280cb3b24ee48547d4850124793f2e33d84e90d19140682184390172385c929860b0a02065c3524e1788ae123a280c5011f9613fc70b450189fa1404711525397fe49c48478bcf0c56) (ReplayFast.packedGroup 6 0xc8c19e91cb21463bc48b14a6194fe144c53048e386d21b34331849711c6414496f48e391c62e3439392df0206057a5c6d2ed0339238e14081cd25bd198e140869f0cc5235e471851311ad1d663368bd48daf0f9436b850c8cc70da414086cd0cc62e343ac856103464b9c180836f23ba12ba973c28109ce139496f4759971a0da414084e525ce21843ac52e78502198c1b484e709b64a0c1b78eb502560cdc97a4b8d86d20a0427286cd09ce2e3418092dea5c30fd42f94b8d85020da4272866309b603f4273812b06de3ad4366833725bd1e9e04783888cc71b3433183690502139418092f28cc70da414084e509b615742a9856107ca4bd433192e103461e9c5c68b350a26280c5b58ce1171d1e9e140838109ca218426d806f0f4e442c257862b076e10bc1f08464a5c30a041b4855307ca4be49704b8d97d2144c5c652e186d20a0427291d6a5974b2c36e510b94fa4b9a50dd2e103ee144c50d466387ca0ddc14084e509b649441ba801d03da09643308f8d0cc63bc431592f722154be625381971a994bde7d6860b0c2a302297ac3690502139436692f389ce4b7a4cbc1f703ea265a976c10325bd3afe7468ebf0bd63b1a8eec0790782023c8ee52e1940607dc53052db872e0f82959c56b0bd91d6664e87588d9b1b341b451d79616144c59a4c418a22147455a4369a5b60da418082fb23ae4b849598c40a5d33f9452852e18a2241e296dd1d706d20bec18090f4a5ab0aec1c44f4b9e96293a1b4c3690d3e0a021b4d2d523ae49d42888b1706d227c296ad1d702f60dc4834c37719221e8c7f39069258714941f252c18cfe170a95acba50a262d7a93acb311666182c83b8c9106ee1e94974836e892b12542498b1c8f37182c3cd8c9086d32c3c58c83690cca182c64886bb0c7a0a2c93a51d7a3ae125c95a8f6b18830a04180817b07ca14342ad8063033e31040478078a56b2c6c8e392b3860205ec28680631882025c96a4fe98c123fa2954c53707c942263b59088a497471c58d52338762028a6f1c5650a76378c21b51d7a3ae125c58d91c705021a7c5a8817b06ea09641b8837716360f9429292c30c1614745c751d7892e2c6c86e91c78a222cd286ec17b06e20dd41608f48959319bc3388ac8892f1a7414043698c16125c27e836899c3182c33785310d26125c3dc92cb0c7a1dfc6704f4994fa0a040bd92512092003c04e84010a723d227b5cf6b0a22144c5b04f6b974e14745ba433f8762341a191c48308fa0272140c28106462cdc19f832305023dac86e513fa466292a86ec3230502143c9708b2c9ed70c0417d88a59ed6292a19fc323067e0a045a34759a56612ba191c7590646492c180833f24d91d66191924b05f62922191d24b06461d6486e83011e951d66925832305f6293a20bc417227d0c8e19190dd24960c0419f875920a2408418082fb1462414417d834b11451d6692590dd06021d648eb8759246e43723acd24b06461d6417d92b48eb30bec97692a886474b0492582fb0602437495f8a6d114a15ac1789079148a28c424c879706461d648e3905aa58343749258301246e475a86ed0dd25b641449258301067e408496052eda0a24a1c1808309060e05ec2868c41012e023c00f81db080a01e40cf52db867e143c96e52c1a4960bec96d524ba4962cec92589f5258248dc97652c1a4964b02978c67d0cc23b6e2bf8edaa5df160410a85c6a5c305ec95f8c370d024b82976c31724962922975c3b7095d1efe3df84baa5d309643bf9150a5cb07cc35d52e3a452228a966c113066d492e287924aa0f70a9c058907a86471ee43dd87970eb60c8a925d2cd20564b8c9728681186e05ec97489f30cca36642b3924aa5d31a0461b817b148d4b9695f89f325ca07dc95f92cd0cca1aec59852e78e723e349424d179a2e1e8a972d02b257e291a971d2cd205641e4970c17b0db54b7e8108a52a59b143c96652db867e294a966c33f25b64b7c34092cd186d4b7e19f92dda57e2cd296dc33f0db64b360bd8b34a1bb4374960c33f167d437628b90dca55305ec32e830106124afc28682d51882025c04792a925aa45ec9488079033e055c960512f8d0241ba841c60b2166420c2f750dd867e2c6a83cd0dd148d338614591508ec344bc8a842a9816218e415490788e1f378421d46bb8d0a3fb43f2433f8d760a0419f8b368a7b33843c5433f867e1aec59d433f867e14f491e45358d921d8429a433f8d761a6c59e869b067e19e429e856b0d761c3c82884dd24e234fc94384ab074a0edc07e92cd032e49548168d850ed21dac3ba878d0bda18ec1fa8467086d4b661a389b0867f1aec19f853d0d364b62941c01925054b664fa8b2b163e292459e81f70cde14c430592cb0d250cfe17d833f0a7a1aec38752d789de1a3289ac06322694b56202927ca553076c95452d38c1a3b1a968c4dd09554b3e1849250a59743443f252c3a2a2420c34c52bb89c61a32840c69b16651aee95d853d0d364b0c965853d0a1e2cc430586bb24e20e948408d231b094b3633c92711a7e4acc61b52cba5964aee14092baa59714f4965850f13e54b2e29e869b24a64b0c28b850f161e2cc496587b90ed61b3452381f70fc94b2e58e8b310cde182c34952c98a2e2812508c52b14214b1e08192c589d212aa95dc53d25752376295852d11b94b0e2878b32a4a7)) (q (ReplayFast.packedGroup 6 0x4d3e09180dca65b0c04897530d853e0a8416c828697ab4c34996810720c62f549a7532da61a4d7c1de932ca6bf1a7c9af928519c14d7e9ae869f19c14d7628c9184a61b4c3434f9312a61b4c34107930d26b7467c950d2a113424d661a58896a5430d4c950530d8d3e4c328c2d1851481441e8838a46a6af4c2c670518d8346067c07d918ca6ab14dc28451918a2246429a9c1031a594d461de843aa69f041c64e92e1095d4d361dd84aea697187c2ff534982f6067a9a3c50d231b017c00f50ff8db24cfa7dfcfbf16353a6654981da9d13017c030837496ff2dfc5d8851916c12dfe28b851d16fd33ae6758e99051a3a227d0cfa11ec53c0687f827e9d0b1fd47808cf905223a12783d071033d37760318ddc9cc3196c2bd918d09b2014c7304e8d99fe3c1c684828f1d3933fe746828b052233fa746cced051a3a329a2c9f10a2e27d29a1c10103b54d062bc83b90b293e867d086911f494cfe2e286630d894cf60bc8508a6770adc1415339856e0af42ff5337856e09fa940d2811c814cd606b8128a6670b041435331820e12ba997c12b06794cb6257810322c519162bb86448eb319bc3ac4c2198421e1a995c5770b354ca6092912f0cea4c9e1628226a2c7458c6e0cdc111460d4c4cd5043a0861422992c2c90c69407e22f83de9cc3196c80f8e60a64715e42cd5321880a10ca609c13f1825431604d83df21894bb6814801f0912025c9764e61a052398400f425b8796096c328531d82f24c7498fd2930a194c762838509082a05e4814531ba45203f40bb80dd033a054486a53198cfe4bcc3305317a5fa198298ad2fd0dc94c4e8e28b1aa6230e5c704530f872e4bf2974d2e913414c36670930b0a2e2c6a985c51720a94c265229307869e26b282ad05514854c1679d8ea905163c3a549c08f070d28fe51f825f152531f663e8596a607180c311827ea603165c32f85790af60c6c97fc0fb003d4bf617e82ff003d4b861dd92e0a5f74bcc6cc52f9870e19d2385c66519220ddc38552f386064bca97bc03d012e30a2322c6450bfd4bd67ee8f890d223f62979c305003d4bb631a865098df31bc25b8c24a5d30dec4d24e1f858e089a1aecf2f1f120d7470f52e7832a065c0b252e1820e4a0a359d0af0d661942969cae106f62aba5e5c52d17951ace3598286a50b146458552839a860c6c17e801ea33b46745275275a4a633866708a48a4a30b0c1438641215d491e3409237860a1982832c4990a624192914c01f01fa12aa8eec073086d475e0928336a33f040418e516f839a1592470c47507dd237646e88e10a62237a8b1ca5313760d34465514f955e26ec1a388caa2172b4c1bd8a9ea1bb48144cd50c18cf63e6a858c0d50cc12b263328ac8a00702440ed4f9b860a0ce2778c1cb01393afe5858de38a3a2c6a6e2c1db033519162bb86450b2d2f5643087ef06922042322c5770c06117414d864517a937061a8916e9b5f0d3c4dc4ce1a33e2cfa53ec47314f930a601d8c1f870e0cda60cc35f013a01b46d7485390a6291a5eac29f0b2e0a6c03682bd1f3640225c6ca3114e70dec51c4a578a0229ca30ec57704ea17fc52b817b06e60b2430e4a5794c2295a53ec3ad1f3929ce5398a5294c309d48f74a578aee09d42ff860308ba42c420945018a02295a52ec60b09211b3634e8b1a836310dc0d883ff2045198e33e85c286d3371461483eb1b81003e1b4800f0cc60c0436684ab020629f250dc12909ad1b361b4828109ce198c180800f0d9a491c140830114b91b5e55588c7022a2c92331c2810d3e0da433184ab06d2003c36b8a1b06d2040c36b90d9001d286e0818351246e226a36bc663001e1b3436b836890070e9425446d7949e15ac25483a52335198e00783690502136c2738a1b0cc6436436b8a608cc70da450d86d71006003c3668663152332443d2876b15173614538c3a5095d286e1b4828109ce136c0078a1b14e2436250dc3690502136c00786cd149e437452392e910a714c4522480386d20a0427384db001e1b3442986d71436200c86c8a61100732443d287a30ed61dfc7f386630ad621d4545910b1aca200a545cd6514b529f63668a7ba48e4b8a429c3690502139c007885321b2214c00783690502139c26d8a71a1ba29861a89275119222f4670889a90a7003c1b4828109b6286c86e86cd19221e8c7f38a6110a62a4453d8a71221614c481b8a8a94c3003c14083690d9a286c97c837124a20ddc7c6914894bb139c9714a1b85020da4273800f248e0da414084e7001e1a0c36692292005238e12c92e0801f0a0434f800e8cc729742898a7a801f198c36683690502125c471830114fa4a0c007881525521a046cc84a9186e306485692550b0e064c0cb862b18a20dbc1c08b8d0832286c5168a931816301c0fb92d294373afc50d8a60971b0c8c6f1400f892e003c471830123ae1b5e140817b24a2007436b400f86d2198c827800e94ff084c127400f91c60c0424b92830cc629fc00781a3011204ac60f88ca801f29fc1408369092e238c18090dd250629f4331800f032e04ac25483b710c24a148a783230aca430421b400f86024a0c53e828106e249441ba9049033e0e040078eb50e7a04ac19191cb0aca117c044916294ff0da424b88e306024a0c331812b09560a040e7830114fa064c1b8925106ea0e04007801d1d6a) (q (ReplayFast.packedGroup 6 0x5f4209541580c2018c889541384ea1bd4a08c29f281f02dc03b53078b961b142fe51418492057288ac2c90bfd1e2688a8788a27314942354a81a60e2ca24f3d1410b85267e4cf8a8103e6279a4e9d139143a07c44e9508b885a02e4228848a8417422c2c641df83be0a94105540d80e20a82a05c43100ed5026116824c921b257c073890ca80f02dc0d154058afa17faa01c2dd0541500603682a0a4070b2c90153ff844a079c18b53fd85e20c5a9fdc4ab27f31b7c28653f784e20dd29fac2fd062d4ac61de84a8a2574ac42c8423fa7a608fc8955137860205f489b53f38d02049426b47bf8cde1efc34b53f189ce12c29f7d2491b154fb61bd82f706c14fae0928160a69715f49a546c1885a1b029f4c60d0cda12429f3c48108654f9630f8168835706940d581a91c094f8e20283a29be3016402b8df09dab2b6c1bd8aa89a970b0c1434cb788a60f8a51aca35046608f476a4a359d4208dc74149ed8436093a4f0ccb71a9606346a846bd8d7a28d40f889ec8d7b07d40f989e0805700ac14886bd00d54f4e01293d2a7c30b2431853df827a051c61853dd803204229edc01707814f66628827ea7af13e40c053d587360f02895d12b05a1360e0d48d82a7a708fc02353d1818a122a5e4c45117914f3e1fa850690f30bdc1b141b9828606e440c887899a3016402b8cd0a79b06444c1426183c20a2c13053cb80360f028a3c01d00360c2c8564117834e04f48a381169db30ca476c53c9817e427a9e3c34114914f162ba85cf0b2d0afe0f282bf04494f0e05e82b905d94f0606b812aa77f02ec0ed517788b20e748bb53bd857a44ec8044e4b8aea392a9ddc089049914be308852f0d254ee6068812ca76f0b1c11553b5953a0d1452053b3824a058a9d8d3ad25e644ba9d7c65f0b2d4eb62bf83d90b8d4eae91c859d0b2e0c6c1cd80f7003d4ea633386150d254a4e284850d07424a4a9d3c65d09a94e9630590890fc94e8e23a83af1a4718ec691858ca74349242c841bd837a168a83dc57d0b85110e22181b720f54e7e3bd87bca0e741cc8a2539d88ea49ba9cdc4110a0d4e66361824ea4071df4901508da11a17b29cbc03b2516035c00f539584f609b414047eb83d208a23cac06100ba0a643f541ed850609fc0f685fc82eb063c0ba8794a72315dc2ff53898f8e0d0c4084c29a7121c2c3fe8097007a00ec1a28811272230a29c4c837271221829c8c30106794e269c488428e171c2c4218861010619e49ca470b8ffa1c2c421868327224e562968836a7231a04893470b807a00ec3fe834510221c2c19b4207840e169225cc49309714e362d08ed0a71314b40414ed9864e3b629c2c3e91f3d367e01f803d007636fc6cf85a11b65369619383251b494dee7f39036a573181c83b52518cbe196c19e5203a2a2096414d4d8d8cfe3632375c66d0dd547ce039843892ab47cc4aa406b814a01aa08ec03502391c6e019871a9cb3029c72c4005808e0014105512d829a4cd2862c2df04ad2f5617f83188d6717fc36c85ca85b72f542ed8c7d17aa1acc16d8e6180e6480a16dc69f17aa1acc2ed923924a20b6c1de937f095e03f46e2912d003d371602e806308710b6e928912d05b6242c5ea4c99993232aa16dce6109ee2f5435985db24720ee46e293850aea0b6c862933d02f2407c28684010a8a049c3a350c58cb6371427b90c50a824ae47ec42e3870e0cea16dc2e3011e0b6c8518256a18b4314171936d824e4d1e26b901f09a90b8e116936d05c6093a97ac67f0436049c19e52b991ba2f2c1a88852a42b0d445264dc5803e043402f805d01163712730c6b31cc20ef49224e61a4a244b45ea86b30bb648e490a85950cbe15e473092b9003e40a490fc05f00c645946624e6197aa176c90a85950af2197c928923926f61acc7fd805d003e03d473080dd0242048c2a084ed24da494c7ec4e6181ea2f542ed85950af23fec06b81951cc213b40af4e618af2196c90f938d086611fc1e585431cc148565ea86b30bb648e41dc93850cbe485495c8ddd268d4ae607a933d02f203742868123257148569c285750d660ee49288bd50bb64dec9c480130126025490a83870c6a150c73084ed012a150c97a5389a70a197c35983b924a22f542ed83d101ea4e2406e812121e94e2632d865f01ae4e249c89312a7270c4c51f5391a4da4e3e2879078a71b40f481184d8a717048419e5389867a0cec9c3c217070d4e165ea934f8bb6165a87ad31321ea145c93652ed877a1652928cbd526f20a0291ed27d003e03d40bb934e8d672f542ed9239247a0b7c8cb91830b3a165c15080610cbe196c2bc857700da1a7c02692ed001a4c6c92886b2a47b1a7c91e52e38aea4e0a91ecbd50bb64b8c9bf923926f60a04896936324794e0e33f821b24d54e060598078a25b4bdc896537f8af20eec2ca537da02e068a9bdcbd526f3176c1955191a3222bfc28e8b0ea6ef144428e8868a5c72f542ed92dea4db49b452452df8b3a165c2bc83bea0434b7c81092e2a6eb15ec109830303dd4dce32f865b06754dc62bd936f842607ba9b6d0a304a54a169428b3e8eb319943ac536b82b209529b4c67f0b8d4c6e93e931aa6cf32740819286a6374c6c00f46258c3e18941435365811e076a5f0c30520e12f2e53c8bcb17c14d8e16a931d003d4d865df861517854d7e00f81772515) (ReplayFast.packedGroup 6 0x2fc126550f89a613541ce84592061543632e9456aa17197c32e8c511e9e352c2e1550981b60612a83c37b21f154161bd905aaa0711e423a8b6caa03199492454ff81f2007aa6ac66d29a94ab61a092aca3b319bc8ec541f880a507a65ec66719794c7600c931c801f16240074649818a1922747c67d1d1d4f0e12293c2a9fb052c81d54fb89be4fca9d6c67d2759334602a8cd0a9f3177463e540b8172502a316c6810c590aa622282a890e321c443252c98a924b227c6c3031f1953de1cb84ae9ae31b146b884368da302d403b4171a0f22cd2066c1710da2033244cc2b9113143f601981b321f9523e1cc842f07811be622886f8a04714148115445a88a523c7c8407d8cb6197c03e54f581fa3b6aa79c105291153c63039278a9df0b2ca76c4670c7d53ae1e38d52a9d3183429e54e7a2f6141aa72c6790d19538e11081ee87230e4425554e18206059268bcd170d09537e3628432a9bb0f847dc54db89c2134aa14c67f2851523ea478fb08e3f163c38f94c098172944556834516a5301e6038c090c2a302a603c60b0c1a301aa6cc405077210e2324c4570c91535e33e84d6a9ab15c430a85a4a9a715f42c08286a2b3460c1959159232d53462b49037273e202a844c60b21123612908c6030bfa439e16186328a7b14f431d4da98c1a348a6cac4a71b5132ee02c90e69973365465c8cba8f0f0b5440a84db0a6e4d5401680d30f0e0e645e4879f0aca42440788f210602484436754cf8aea48c2a66c0c103b5532e26b80d114354aee33c92baa99318347cb939f0b49531e15f822b058a0dbaa62c27d03dd530e253903f0219530617a8314a97f0cec19e82c528c152f61d29270a97714948df54b985ee1e5a27dc1f70ed61c7427d858ea96f097c13254b5874a5082a59c16f0c0552c609d81a708d94ede07180e7125d4c3e20493f9095d44362da93b698d319cc63485a6991700fc9874c89991610846444dc39982370a6d4d10d078536560328cb91b2a0a446d454af811e074a731c1a71cc552b600c801d07a20f0aa55c0fb1db543468598e2fa1a23612712c60b22a133767128cdd051e38baa54c25f1339529e29d856508a6134a8e9c3cd23a641aaa52c5ef055a0d82a51c3950b355286069818080fb01f41f0506f8cfa086c83781250cbe135c1ec93189bd3180c14f845d1bd1527e67e823b04663162a4ec01d04fe0a141618e0aa93705647fb5499872a1662a4bc4770c75047e311811ea92b4bf418d549387b2135a747c57f07b217026c8c01b021128be5178a2508ee280a680ce8f1a1633bc1458d0097c30c045f04c47a926364409f8c46a927051c09e8c32a9230f342d4548fa88a0fb46494d238ad2348aa46c48d27aa17f2a1fc0c5201d4f7e9ef943ea9170e9492453ab8bb64eaaa44c4df0955521e304863aa90b0e941fa91f2a907097c9f65481a80a0a6c3038d2aa8ff03d4384547d89ea12aaa3dc2750c0551e66ad83b728ef007c2c2827d28eb1024301497792ee147c28d8bb0a8e74bac00f5471886610e4a37c0b9218d51b632f865b06713086614870b184151ae217923e9e1322a41bd88b49d1f3a3c784828f1d413a3e148828d1d1d51a6315863308ba180aa33c40302d151962178078a8c7080419b46f98856122a35bc2bf053d07f60fe86f90d6d51860f48226a8bf1324095545d873e17f2a2dc3971d9943b606290eca8b317e46a545bb8b7616fc3304331860a035c1988370a1db0af487646498c92123aa2bcc51050d51562be85f90b854f4e05493d2a8a716e4113473384921ccaa28c219049d513e06c86608e6716e439983dea89b00e405e809ca89706a41538766a297118c3184bc988562f222d8d14b09b116b62d885aca89301b40d154478956413c36f5445a88a32341f58f9ca88b0f9c1f48ca2a88722e4520835116155106553837b15b1131e263866093df27ac1bd89eea87f311409f8d8e9b2f2a941bd8ad6997b15a42d34cb999720a3c1458cbc997332e41468d96a0f74bcc33a45bd8b7a1f126c4c147027e3622065c0cb0e353a0e09284ec9b4b187c83d4cfd9d0609046334c8f9b4a33f263bc5170a3623d24f0c543243e0272436c0db02fd20664cd91ff136506e640c81b910d922061f583e7191d202600e83c2900f041c64e4805820232723efcc7713c1002e005805d002e005416a8821100a46343f085130a1e1f7a402c807100a143c3f388088fbf1f7c3f387e29043146c28a88210fce2202435c3bd1b8921a6a1f886b0a1e21a2a1fc5130a322202402c8070a262012438c7cb06a22002433d37710e2144c433521f812a487aa1ec69b05d537fe03180611bfd50ee32e865f0b8150e610d8254a86f024c030805f285e0e241b954358cf61a32a19c2ed053950c602e806105313c3632e8f0ca85f0c04744542d80c60184301542b80c6017c8b254298436171c32f83388d63018402f86b0a84f1b3c1e58436a84b007400d830aa847086c16f85d5049d3fe614f82a11ff2450aa10c6692491507e00d941d82fe1432792c9031e4a23ca924d2491b0925de4af851712ed249e28d851712b1249649385150a222492493c9270a3e2b9290cc43b086e0e941fa8d48a1874864861541ba82e09c46bb5419876e12a42ae9320a82f007c0be928a8827100429c8506865f15dc00d827506120cbc889837508ba)))) (q (q (ReplayFast.packedGroup 6 0x3b66006927c9daf00349454e3f801a49521e8c00d07a138e600691329c6300348a94e15801a3b7a6e8c00d22851cf6006873c871f00341c7435f801a0d7a6d3c00d22c10276006809c803f003400f4d9fa7820cea6c9c6c50b95142e0fb871e800f001c28546b38afa1aca6c6c6ad240618f269fc0730341339e1db8c0e84f70034235840927ce41042429567023e09ec3004c89801a186c0be840906d652ca637c275244251ea624c27d06dd30f60069478986b4ce405b82ea98530f0c820433386660dac30d4333881251d4300857d06653086006939b003d303e00683c10c3605f4a3b48618cc205be006816e90b3142499a8d68909b0034a4c4849801a0174087801f10870edc2544837801a4bfa170c00d00e60a7c36382d905c20684537847f23ba100c22d840110624c3482b844e90630064408c27120e11ff606082b705d91fbe11092c08f271a143c98d028fb3034409547c7a89e04aa1c1cc89181d07262b88fe8838730d40a38d92813304fc09e8c48812f15a48cd408d848208ec740407f839201fc0e14083848630f201fc25f0ec100f67f685c8807718547d640398ad20f342c686e91015003601c8861001a1ff4893803b007a0cdc1bb838310b24bdc85291cb109900e600687fd1c724e2434e8c2909c63082006c38310b2026404b808d007e00f401d8039001a1fbc1768da70fb220c4424881106920d1c43087c709c613ac41b8843091e020c23c8c6f187b08dc63048499c7e36342f34831801a025c1c1808d05da1fbc11d8e148fb3025c1c1808d001a0bb43f7803d0fb208ec414c2431da51f6600680970706023417687ef0072385411980ed846e3132008c13d1879003601e80391b3e09341078811063a20c443094f90fb21f1c00688490706216404c808d007e00ec01c80111052122c1e083af08ea339c1b4400d8706023404b82eb013200ec3e3800d1a7e041c41b869d0d1603b408a88430106123c6e8400d81320234008800d0786042c34e8fee90630d2c3e387d9a33e33343ec851f1061369e1c18097011a00f401c87ef05da1eda6cfc03d0072094ca4f87ee903b0c9c1928da68e1755347704383aada1a0c04b803f007600e4ab7884d0e16204489387fd205620741c1837b1c6236f46138db31b3e190c1f58db69c6355b4ab7884d0d061c2c89387fd10220d243f7834b0f8e40ac40e837b012e0e0c01f803d0072004476c8329079a3b8462e88370bb60fa476e8ed709be0f0a385c70b1c6155be04b803d007655bc408833723960e1aab7d56d007a00e41a487ef0baa094a385c69f0e021c2aab6c69b10c1555eaab8db8aad709f41ba53858cc20db49ec4ca581de32949c28fb2aad3301c7c752a78cbe19742e392a7287532562fe860305864f62440c2c12a1903be07788811929559e23f848513c155961e68fc0aac706dc29a525d89c619e492e4f7b8176013a789cf8f1ef617ac7894f3fa47208a24e9c54b20491b2e36592b2933f274c4cf4a779e9e0a6a537c05f013929b65368a6f14ed39163488f7e9bf73e8c7dc83e71f9d34365998b3d0a4e2c9a040cf3f1bf639140408d0c822f02b408b556192de14c44b1555f8d620e1aaaec3271ee1556e34084d6aab33ec431c8f46aaaf3e1c25b8f6eaaab2a845948349135937466e9854d1b1d370e5538b47069226ca5d2c5151749330e479890f069224fa660ccc11b86330c2148dd0aaa7182c7c55497a0fa026caa251c394d648423eec69d126a1f7428b892e8fbb13a434d893d238624c434e893509520e943ee89390d7e18343dc87bd0ed61ab4a4b892d077a172449b47dd89d219ec2558105120603e4254869b127a1a3434e89350fb21f7492f85cf1db64c644798937076e11e40fa84871d81470e3ec87dd238624bca978f8d0dc5470e34e91c29bb701240e880c69b072d4c6bfc8c906a229426a0c6c30499306e2c282730bfd06b660d81ad034e06cc6ed4c1b983606940d78d869837360c6bf4139827e04e460d41459a820514613555184ea0a72853d4e7214d47368168bfa96fb47344a7851b16f91cce12487330b720074027808f044d3ca60308f2894df14c45374fa78b061614a7f41ffa0d607fc4ce4f99889e141a78ccfa71e3217ac7cc5001a002406aaa7c04f011e0892aa6c3291b7946a68d4851f0a3a2542aa5c58308221812aa3c40f2a8d55261c2927d0db5551e29c850aaa8b031424755438dbe12aaaa0c65d0cbe170aa9fd0c7086d3fee0398ffaaa7b15a46b2536f84e616149b7553b84e607baa9cc40902d11d7624c85270eb954de182915aaa6b09cc2c281eeaa670d0454f553189ba4ac2a97d48909be53eca7f952d872e12a26ccd2f3003e16146cc552b9fea17f2a94d0e1148d42161378600a00b006c0875001a03e1d1a535c62902d1236e04992f311b50de61bc8922921b40fc08748db8d02421483d48a781260e1a1bcc37b121d02860508378912716bc80040e5a00a12a2071c893121a03940718a6a9127236c44980e9114d473628c852112e9242628b8908a35747348d555279206223c1a8893eaa4b26e4528834d1191548e5fc91e717f954862bb85dd0b2d1e7e01685370f3d547e3cf8506aa3b091c7a78298aa374ed4585551985ae0b744f0479f8a1203c43cf55178d8608b41639390aa2b292c461834d1365544e89f8b46aa23) (q (ReplayFast.packedGroup 6 0x143c28d89669227244c28f8511122d244e55e8515122525ee4bd8beeac3f201caff83b726612f7600d83d914352e8e1ec960095e32ae428c8aca95cf0d2c4634ae5940a2b945ee825f15e12b965d1825f15ca143c5734ba9a56e2ea2b0ec34b11752e8e5d18bac95872b0c5864aeba4925872561c51f126124a6494851f15d5247648e851f1585587649d95858a3e2c5aa97d4412a5d452e1ff8882903714542908b708faf1f5c28d881a92e708544b94bcda29645d24b0cbcd0a3625824bdc51b12f5064e0c98564937b56144e485191379586e541851714cd296e52d851d14cd58660828814ac2f15fc1d156158a6e581ab09d3b9095525ce13881ee92b7256c28b851f12e5256e5d5851b12b558462878946ac1f583c4ae851b175d583e28b851f12e958360b280d102c5489622b8630a26344c49124cbb8bd632ea53bca7704a1582e59b958b8a2e2c4a563c667158d2d665ac958b16ed5826ab79056a59f2aa41a28a4c957f05f49674a5985f621d218cc6df0631295652a8a650a3a296255bc34b153e147454e4ab195622adc28e8abe9563146428b8ab0ac0f4cf48ba5605a9ce1712b01d19f2c02532c18d560185fe286aaffcfed062d20de7f68837063157f61a595fb918257e628b88ba9233246428d8521156d57deafa834b111e147c45d55f5921e57ce28f8a9ea3ab475455f851b122557c61a5890eabdf27c45699483162d57b65689483160d53d629089029233244428c891898ef2c0c2908936924f249ca7a8ba891f323e463b89c8958f19a43358ac6abd70d2c4624dfd82ee46340d08375033a037403685611bfa1cf2af4c6c725bd4e6616f9399232d2dceaf38aac92db2dcc4a7851312d92dce290851516e5579e1a588c8abcb2c24290893c93a715d433e84db09520eec4e955e3863a578618b95df87760bf4ab755dd89be210caedd2ff29112ad6290851515695766ab78318abaf2054abd83d9299557564fb8b4304be2b62ae9c6650d295746292846722dd573e55e8513156123e628f851711f157361a28902a3ab147c8ea55cb8696230aae4c51f126d571e15095c58112095aae1d02b232e542c18b55c1868a292aadfcedb0b8556f652495bb8a322902964d3810345286604882ea940b4b245028511143156be16e804904ad089e6388226a9b73bc40d149099212241428d8a64a97f197ca5f4f59824a536a6d0c3bb2b5d17c612f94b71b4217c25bcd1e72b6e46c25adcb5b16f214745d54b5f9eb22ebc28c8b5e9eb3145c7ac55b9872e556aadbc525279d56d62bc857b2add56ce2ca86a50cb6197c3ec94be844f089c15c829a9397275c28b89caab630ee489955af8aea48a270bc3d31c2d43de87b8a429f5b55bc7d655ada5fe34b2ad5c5150a422dbaad4c2170139569e08f8650a48f15dc9234e1f866e31c470f85fea6db1a049b655a38cbe196cad143d18b3a0ee41e855a5877a1672929d2531671568e19e833b24724c9aad0d37f077a1a942ca959f8af64bfaacec4df2561566e2bc9000ab33121423f809cab2f02440ec5215a42a23125d0c50f0a2e2e825adc5170a322d6aacac07b018d564e16f86f4ab230e6497f558fa54a54faac6cc51053548969128bda88b7142422d93f8ab1714745d441ed83da1802ac4cffd02c5561e9b985c0ab0b145c28e89beab0709c414d558187020272abfc4ab09520edc97f557d8b0255f297dd2fb095555f62bf92ff0955367e1808d9f06e10c86190843295e3144428b8af0aaf70f0425455798ca23fdc128557785be093aabac10324a955ce888824e9213147c48454e1839a5382ab8c5371aa555be07f801eaadb14c424c8339067a0ddc08987beaacf147c2888966a7170c149c5554d82f20372aa4c0fd003d2d6628c851716b154be36e8b42aa3348dc99754ff9dbe1982a7ac9270a3e25c2a77d09707454a763d18fe70f4a1dfc712929d0db952ce1ec90bca95b136c25454ab8a6e1352a51c4110bf95266039819e90f30dec7f3872b20b6149443c81670a11525635a8786a8f304146965477851638926c6c60b1b1951ce0e6819d030e057aa27c1570639398e3138629013937d60128e6288b3189c6fa845902d1506e6288284a82f041483153b1893213fc25d4c1185ae10a616e809c884b023c0ec441f8122074a1c1ccc1027e0e0c212841f085230429d5d07103414e26a7787d2a28f451c1e05363a45a141a9afd0a304994c6e14d829f263302dc176408784a6021c12753179e52136427a5315a7824352794d33521a900360068f2894df00345374fa7801a3e9a4e9c00d13a54c36006952e9b3300346cc4899801a2262980c00d2a314bfe00694fe91b7003446d52fd801a552297dc00d29e946d600691b4a5ef0034a4a52f3801a528a978c00d27554b8600694ac9db7003476d52c1801a4bc2945c00d295541be006906ea50700349d8527d801a4c5a08fc00d023d42d600690b4a1db00348765255801a51ca83dc00d20f548f6006941aa453003498c5221801a505a1cac00d0729278600689e0a04b00348124d77801a35da901c00d2629466e0069362a31b00349af5161801a48f2778c00d1de1454e0069300a287003498d4ddd801a3772899c00d25f5449e006918c9fdf00349144fed801a4bf27f4c00d25c10c8e00683229f5b00349414edf801a4bca60cc00d1831) (ReplayFast.packedGroup 6 0xea92dd13524b64a2624f95f6a4b729ec89a834b062e40ac17e88cd0a3a22e289ad61d14f619ac30b834b2b96496c89a9283291652b2941c51b1181496ea459330a49f19f426d95d696ef11e45bb46178c2e2aac30b8ae6a47b176c9cc522185be2dca8a9cd1d22a546661d288e292270ae41164617a332244c34287a5233229ec0058617153e2a8455484930ae246569fe87968c2f57ac1a58571117622f424994b9205622d2103c5710c2e081a489c913041a29ea5b9c29b05421b0c9dd491392262b1c34287ab0ef644d48ca8aa915562a840e4851b16e61a7c5525195958e0d2caf588c7117a15c430a91d2a26b57c44474945948a29340e48a50923f15cc43595b50d49246eb088944922b247c48a81c91235418e6a18a769fd315a49274ee98aea566a733c4e729c1039626d80e49bd30054970426184c24cc23f7c5810fdd220600d931c86cf0d9c4404d779bd217fa61ec681250518b600d862c974b02b4a254b6585aa30f2562d289244108fe054823e957b4b3c5a64ab3a5124e5a53bcd1d25e52576944923c929b4a246bb41c98ce60722492cab30a322b12471d1ef11c647ca489c00b14f50d762e88e6684c3201c7f4400b84c2002c18e894d1a3a57fc36b83170cba33348cf835d07b246ac27090ab09ae14ec7748ab901390d761308ccd233e46ac005820f04c240ac725919f129a3474aff941f199a2494489866514ee0e1434287ab0d5a2d9412c835d168a257428f8ba486bb0a6c165919f20563474aff941f199a249418b886d0cbe19747258abd06ba091c31f863d08ce181c2e590e329bd2d9634287a50e5a4fb255ec317063a40ac68e95ff0dae05642ae85531572543404e829b07fe0f5c165925b08c92ae610c82d7049929de2ea95c2929b0984666891da33e4692130d02b04c11b5e038940284c3002c36b826111a1234e33e865f123a3fb2468c31d062e0bf446683aa90cf0a84433829e919b47bc363886785ae0a1a130c00b0dae098434185d51a3a0c5c1068fed076e507c3508d4d095201c42ae843307fe44d410c82d711a11b5e4698e4b119a0f1418b820f05fe197c32e86832bee1b5caff83d92c020e8c27b8867082d234e466868304c213cc0058e4b078a0c5c32f85d5041e199434286d70f5657fc356894d11a20b2c5b98ab70c7e1e6c23a88d2929b1754a8e85b904920e8c8459444919b002c106831704c2233446882dd05ae01dca86829e91a30c5c126808921460a64047950c919b3d3c123829a90cf00b48bd9614906f3e747a186391f49208684b85ca9037206c4a6445ba7f2105436f845a8fc70b5c12746d785aa219a130c26100161b5c18e83172a1647bc1d546d78016392c10782610fc60c7436b831705fa197c1e288212bee20dc8cd88668daf0f1434184f327723e8c6ea8ab70dae0ec41d788cc90434eb41ec8e8f043253ba130c00b0fc61a0c1308d1d062e542c7f6808705360edc9e184a9104213d41ec8e8f0c923292410c4db0aba10cc3628ca48fc70b7c53b80890541098600587e30016392c8c38261232e0b7c7a786252af109860058e4b230e4f6c18e8317010e3eb4253865d0cbe542c1cb8261110650ec9e1845718bd1f8e99883172a16098416e919484c3571414c400b9c96002c13082f90cfe086c19c902b0baa0e1c88894508017098434f800a8fc3128c58b400b8fc2002c8cf91aa8fc30984005810511a2236416a880710421f8428787e291b34bac97b48d18016467c90b46d791b2147455c8b65022a2342005c00b0d3e0982278c9ef06f21484af6400b801613c414095f689e3002c13085d50d0646ac36b84f10cca0e143428f890f4a51043b5910b0a2e418a36bc68309ee1b5c1ec8abca0c7362c59d46d78cfa5804945400ba056002c13085d50d060e1436b81d709ea3e2473784ab1e1204f49dc8dd480170c34130800b2c12418a005c08b03b6002a831c2610baa1a0c831867d253a041c55e94f71d1e4c5c30385251da14a7633e92172186507c7f686610b025762831c67d061a12ac25480ff020e532c0eb800b2c450986831826127622c6428f929ca76351e48a8929da33e24f28a8c51b1679418e107906292bb25749f78984a0c709845b94aeb967a2b7628b8b188daf041ca3e426184c21b5c17c867f04360ce419e902b20c644440a5824c9253024caaf46d78dae098248ec3d90b951b5e81582f90cfe086c19c82cfa2222a4c9af4261859e1b5c815822f04c22474a3c86652a5e2c5c1d8919f15d5247633286850f463f9c48e46d7859e40ac36b487995564a7455346d7845e0984555866515ba1a143d187570f4a1cb48798879164a1b5c9d88b30923b2aac59d8b252a0e2b72167c22f221258948159619125209848cf891c84c332443d2877f0cca3ed4305879b288227bc8a882cf0d76097c130492999221e94b0c952f2c522c5c2888b31233e4d540b38928ac4b4424b12902b19221e943b59627154e2aac6c58a9eac4f32443d2872d2a5e58a458b851116624d540b390f315b954be64887a31fce1994a9749298e5a43ccb1389292c531cb43b58d8b2bdd589eae48ae8ac4b19f43d884db102a12a407f94cb0f0e0f64b1096230116014c0e990a327be1f0c28a87ccac47322c96056218d6238fa945d2870cc24a2c18d560985f648c42bf85812c112af694395fe92cf))) (q (ReplayFast.packedGroup 6 0x174045809328650ab6156891d096219ac05888551276561408288d8923b19ac156893b0a422c1a45ac52522dd19ae058919f09633d2c156c4b101621a0c85994f30cd6247453b91a106920ab445a851f198522d625890b3016253cc335891d14ee46841a482ad0016147c49e88fb124622d449c51a1923a02c425890b329e64682156c9ab001657bc156931694ef40ac859491da6b242ca335c0b1123a42cc33580f79a3a404c07b8a77077257fa809c31b276e197c80953b79a3a4bda335c0b1096242cc8cf94f329161a7c33595c9016242cc25894f329161a7ca01866aa71b147c9db431980960c62335c66b16324e343de86dd2056442aa45c0b1096242cc8cf94f32355500e33593eea167247425880b12166500c1a289030a3e1454521907928975254a565403a91656748d550b3a89612c433580b10d0642cc05884b120a2500a859c4e1181642cc342544983965122a5cc4df09514e369c68b12a897247425880b129725674a2554e18d060b6aa45d48b280552e634f9403016212c4a45c4df09520e9433592492b81512e34f94038d0643d29bfc4e1005a14dc360916ea14f0d244d4491da14e500c48e80b0a14f500c8d2944b280612c4058937f09c24644016853722de429c5e4859aa1671e8c7f387ab0d5a182c85995d10c75520e8bd90bca8971a0ca8d866b2b820ebc9245403a6fe12c4a5680b120a2586434187872a365006290851312654ff69fe8afb0a322c429fec5170a3a2c029ddcd1d071e500404e538f85b61a829bfd21725e24d668cf80b0a5e31a0c936851927694a2e18b865f05fe0bf45edc59b0772007a5d4cba9256e14445ed4a97a31a2a5c00f486985aa21a24b8cbdb0a2a25c2744c807020a4bac9014a3da236010c15041ff84b207fa51dca3b0a2e28f248fc1031d124a2497f44b18d0612c4945937f26b20d2448f8cc3146f147c4d5491f8cd612c49458a37271e4dfc9ac902b00161a143d593b10ef62b0c48f851f25e14ede2888932a763347418b8e211fda0ee48d253978116024c175537fa6fe14029c4c51513e50a8e3058d02847f0a8c145823ea6ff28dc9c78e4b0cd61a0c1a28c0b259e2914304931f8ae2474a978c93d039224e28cad2f11216005c3f383be9ef34dfcad64a378d064c7c9c48f791642370c589849300162d049fe8a369ef30d249c4931f096219ac9c793971ef246542498ac2a72f15ac5868b191356002c58a860923a54e3e34f928aa32b15ac8ca538d9b1a2c629c4d31f25164d66a3c80b0a63f19ac341931f2b824d369f791a2a63f57041a28a45251602c4401c4e71006508298ec56b04154a2e258928b23554bc6978865f269d4a2e9458ccd01614b8668e831b269a3fb2945c4b10d060d14936851b12054a261838271226b52841ba4fe385be560a258c0b1233e12c248fd135163207fc58a44b1868a02c47f1866b0d06295c25895c10d3e1a143d5877b123d12c634193ef2346040c273948b096149961cc850697cf073408184e717cd3f8e0588fe325164994944528b81621a0c8cf926ca5131a0c28b831d23454996080834523c13f8e05881030d063f8c18e926c9fc70d14058866b02061a143d287ab0e8a3f8c13086a52b793f8e3b580b102063f8c975928925160e946c2884b24c94a2e998938ea5134bac16a84af074a3614932d2f72b813f8e058810314e21a0c6c28b212b82370c581800b1fc62d024a2d31f0a11247e7258944915f0ee499040b1923e02c4454435388f222ba058c91f01620d4c4d0491f8162247a8ffce470b39451627b8a1aa0c71b1c3fe91ee94bf11cc52f4f779eee0a7a80ac3bb1fd934ae80a93b711752eb6352857315cf03f41ca4a9782ee4bf253dc7d31bba477248fc34926b113c68ff881903e6278a058c0b109e22aaa43cce4b16e5203e9c486c689e302c4278880f14f62d7448f95f4901f02c4573880f14f6002c5568a971552199c43c906a96bb243c2908a9c95cf02c44078a7b00162aa4556906b0c1207fc3d582590d5a34ac14d480f8d3e02c42788aa50c2f146c48744f18162185c53d800b09e22b9c4078c910f4a1e8c3bf8fe716ba2a5e4f58aad155222d454b480f95ce02c4117828919221eac3d186ad1fce203c409844315592d763d8931d153d2b9e34f84f1816213c452ccaa513ff145c54f44f1816229ec99883a504c2540455344438c161e6c7da89a7088618ea058c0b115cd10fe5ae8519175902c60588a58869711e44ff40b18c2e4a241a58a7b087e247c33586850f463f9c3d2877f0e5a002c05895e7242e18ac26d94ad0f0e182c7da89a7247e3f1c27884fd05f6499221fc43f14b302c4afb443f869629ec103cd1d2bc6418a058c66b25121a143d18fe70f4a1dfc396834b0c2e12cc53d800b04c24b84afe854914b24c749cb928b0a221eac356877b0f4a1dfc33585710c12451410394870b46169431e805b016210fc01b938d2ac63ed29cbc9fb29062b7a52cd5ef14b22c5298ec2fb25521444932531793e22c6458a94a915a54b8613086831a3a4b8471095ff07720e640169190a5c3347413084f71c4257fc18b83970cba580294ec479290d4a2e76a8fb4a5130d2c2ed8c7d14f5496e44d835113c544d6569825f13e122d612f81fe86970d2c94491348697572c92d8a7b001619ac007834b2bd6226c45a8f0904be) (q (ReplayFast.packedGroup 6 0x1fdc0478623214617fc36c824c8fef01ec13f822d010e177c27a87f68c0b0c5c32f865d20563254803831d01aa04a42a184d88b770c5c18e80d520560bf4ab790bf030a0e14448808f012209fc09485431eda01ec30285bb11ba22747848d191e220a3c75545bb80f640ac13f956f217e075c2dd93df289a1fde74689588b7740ac13f807b19a2121c1c281d7035a55bc85f8543045e13d425385bb045a18cc1f18011289a381466e82a99c7a04f465c8dad1b7e36dc3fb82a89c7b38f472a86391c9933760eb89ef197204f466e832d123138166868c8f155916ee03d84872056075c2eb80870b761b1400893c3070a075c6fa8dbd9b7a04f47294df59a0227ba302c65f0cba13641ce83d90c661812448c317063a035481582fd2ade42fc0c2838503ae08bc85190c723aa3c248fb93b90a8223747028d1919063aac6dd8e51031a37d42878890a3ef0c7418b865d01aa1a8426e8a1b191649c28eac31d062e0bf4ab791d521460c740eb93b927be13d48f4c68b0131437e73185d721be55028eac3170cbe197481591d5073a32528eac3170cba580426e86a0987f178461f8086a17f10449fc4f6d8cbe2fbc7f64e13a83e487c00f4cdf8c1a2fd21c1c27f1f9105ae208941c822b05ac1c1811516d52fee33694e897e3160c7d790290c652fbe203860295e70ffc1d1489f9c260e8a205c3ff0816105a44ec89f0a1e2272565cbfb17e128765658af317de337c50e4f5d976a0eb45c04b57875e0ec45ab4ba997522b9492b860b0ec12fee28b8bb695eb2fc48e68af5144600fc5fd4369a12216c2008c369002139f612b85b90499314e6298241047639f26f3c4c509b1360680f8d33898a1352660ccc109b131861e28ca498a7314c1198c609983053426848d5a1222f5409444c191aa34ca20cc4c129cd105e20b801b083132ae1cb903098ff31fc2dfc5bf07d20fb47b64c7f9ec231e41f58f5c98f7379c90849d78afa48c24e0c9d708e611e44e049d793ae26fe23a89be9883201c620933097cf201c0838be6987f244c12b4453890e1b142298439185f01bc2474c2b890e006c202908b07fe41c485f4be99f463f3c1f68caa8d67187c35945bf98f60f9c63f45bd9cde04f46ea45bb8afa0e8c2dd85bf0b7a0bec9ec860491cb150446788dd1f9923561f58d24919f23544728475119d2aee21a8abb070622ca571c9870a2a2fa20b5ccc112a22b8c5018b7504be05ac6c04011987e004409e8c2f18550ba6045809305d12356239847911a922b603184072bfd22ae4558531115946869958ddd222546566ee8602a1bf398c10c8169081a0272859cfe1171e2f1453e8bfe9fbf08cc6324fc9a8d217fa161c2c304fd3ebe2ff860100c605ba7a5d02f063904ee7378cab0276375278fcc551d820fac75b4829905208dc11d8c72905320a463146f78dee0ca41928db88def1bdc76e4f1998c63b9c1f58ef483871f141d140998132070a73cc07d25b61652710c9870a3e2f0a38ccfa3195632641f68cb71f9d0b461dc8e20800b02a415282d10e32436c86f800498db31b478c83e91e3d37262299544993f090c120823b1cf11b2e36587e486d304fc64f8368802300441b44c9f87da0fa46e44c6d993e31b42f58cb09e633f7c79885eb1f913c7e7e08faf0bd63c7a744c60b0a7931062538be7876e4bda5cfc48728892dee32f83a2941f097c5074b638a3e14444b74aff88e62e3a578c09b07152ad671084a725c1298e1d5831c92cb1a0427081252955252e1ca913292872d8c28a8942925b56ac4a547878f0e148449891d11271241e28c85130a4225923c3cafd23a22c120c9c815295a00b49aa85370f0e2f240c94905a8022bfc28a892c91ef23dc4838511120923de28f851514c523d647b851111e925669c488fa925f24bc28a8b0e928b1dac3bf8d8523d24aca48ed567173e14544ac473f928a0e6428645238a2a144c4a343f98a461cfc1fc49178602507c76f47398e72236676d922890071b1c8f782b728ad1f5e333866916450ab697d9240816319a498f400b855a2aac15689172bea02c48cf87d70016200c15688d9122e1a0c52b91a30a22199483c8685005a1e941fa8e4b0efe47da48ac537290600b246cc69f0fad002e1568683156a2dec57888d9123a147c661868500161eac3bd8914923b245c48e4b7b956a245c40187d7055a02c4341919505b657cc6614af1a6b22ad640187d7055a1a0c52b8aa10cd21a143d5869f0ef6302c0e48e4b259d245e3eb80b128f202c43eb880314ee139c15686832562243c290951a92232ad44888513122d29de8288be6900702c415687d7100651e4afa9359100722943eb82ad01621a0c2b5880309c229dc8d185110a3e41e44878537005a1a7c8b783f51816119c305908c958f3104ae74a77a0a252b448785210a2a4ed4a4a907890071f5c15680b10d062a8433488032699215633293ee8faf0ab4058868310aa1f5c49291d5233e43d2492c86b0d4a15cc07c83948faf0ab43eb891d0a2e2a923ebc92510aa0ab4058810525d63a243eb92f6924b0ab4058868321ea49b4452851b121e41440818aa1296a12ba48ec2ad153d215615688551562246413092f091b319a4341955500162b1a42ac2ad01622ac448c90510206249433484af074a4924578443f887e147428b8b7a8cd70dec7cb44b180c2) (ReplayFast.packedGroup 6 0x46923e5d41105350eb601d8ccd0ac20eb23e1c5e12ad10d76276854117963e1a18cc31906ba2ee21d6c1850d420b7c8cb918b054217547758d40838b0de428f910a830b061434e803b075a0714005818528f21b46358941f2bfe21cc28f87e88d632d8c5d3851512bd1aae9c6892e875b00ec0c29479234906160c283ad0ac32554a0f921f2bfd13962bf903d229510a6345841984ae244c12941c5862e197432f81c4875b06144a042c38c060b0c2fe435d875a0ec45c14319875e0ec45b042a9a1663dfa0e9d32b1bba32520e2c8ad19290616666803a821723b445b88ef0e1a2282040c1bb167d00ee531803b01023d2c85180bf02161594048808b063a0c5c8158d430cba0d747f684a91086322c1548a1b0a8d042e0858a62822b0f9c7b3410ba0560c740408089063200ec2538d4d0aa614244824081a056045404581d300a602049ef87ca8103045400b809500260e1404581d30102042c01d84db07ba129c029806300ba061400884390915045608a8a62837315a42c6953d07622bea08ac03b022a0c5c18e865d05fa55bc0dc835d0952210c64582a92996584c34e81c5083e1b4415086ab18be091c1c286f71221071608a81b9063a0c5c32e84a91916532cb0993df06ba0bf4ab7884305520bfc6ee865f08323c241c285fd0b76502c87682a08373045418b82fd00761a7c2728ab5187e158455c831d09b64ee4253831705fa55bc2ae80111cfa0f5c2144115822a12ac08a803b095206e4af083c10552461c1cd8399038a52bc848827f0c061a74005838511ae4b4c357cdb9027e32022ddcf7f081b32041f58f6e838b00ec08a84a9037257841e083990736461c154840d2c264f7c34f869d1e120e140e284190c0629ac13f44198016235a206c11500760e1434e94ad0372493c26293df1e121a7c0e2c5e11f1106e61db95fe822b0c7401d856100761a7c08a41858d3e00ea08ac4a701fe4bcc01d84e509b64ee425380ff062e0bf47f68c3f037204549fc839d0aba004208ac3170cba506c0c2855d00162b8c9dc8011073a39f45e884371576045446b41b99fda36b40b58904807700ec04586b11252428c16a8053012a075c2a181b9184e311c0e28823104906e63e8850f0f990206029805d00be06e4784816d0f8500ee01d8081062e0bec20688d11281020601d831705f6401c75582fd063a10340eb956f01020d7442182a90832497c5b982d7281e0a1c14f44199086121c17e8c3f01322392154d22d27f1026632e8ba2810300ec18e831705fa55bc17d90071d560e1417f81d7094e1a8426e812d010200441ce93f90a82026446e8f091f023d941f68c8281331a8426e831703ae0bfc09691e881030c5c8038eab0cbe22445798b728097146c5b6403b863a0eac815804b0076103400583171fda1a6c421921280770e14025840d0016075c18e83171a86129c32e82fd1fda242ca0d869b09ea02048518089017e02f4047843b02520c6496982a9045a026445088e711da23ac3fa866d0075026600580990b760e7420c87f7130e24ac4b7892111fe1abc4a847f796162a6442645bb8fee16ec1f3884d985a343a2ddce49027a36ca154c69b0baa36f446540999b6e04f47264081862e1a6c18e84a705fa020404c8bd1218e095c126808f19a90266005843b24250206325864f04ad012e8158385081a075c117831d062e350c32e82fd1f5a506c04080990b76428c04480bf017a02441e98129009606b466884a91bba0edc1cb873f22ca286c1548e8d13dd16ee26293de86bb577c25440999e120e142548ddd076e0e5c9fc8487119e286c2a08d8681030c5c206865d28360bf46a18fad0cbe0c741c2800b094e02648518089017e02f41e98129010215cc426835d0bba301c9698f851e2a1fd4517408181121974a0d804b07a602f405f82fd0b7633441c281d7035a0f4c047822f045a021c2f084dd254a410c04082a9113a237465cc7f51e2102061c281d71e1227bc76a8e05197204f430680811c760a2c71645bb8112012c668838503ae06b405e80bf045e234c27a92a52086175c21d8df5055216ea6c3c8dd1f010aa61548d0d1b7604f472848d391a609247474099863a129c18b82fd1f5a197c2cd831705fa02645e890c7049a2bcc61dc08f0459026618e8317098a129c17e81d7013209345798c3f045a1374047809b091e0f8c0084af384ae28662eb86a08133131425382fd0cbe075c02588910022026461f84dd07c6026c50c4891890e372457995448133129c1c281d700220e741eb83d927f210e48b284f50bae026478485bb91ba2242206c40d063a401c75585bb0755309e61d8147027a309a61dcd87027e30ea755d2210baa43122ddc40d062e0bec17e831d1f5a05ac32e9007070a0bfc32f81d71d563db409685baa00f428c04480bd05413db6a65839d07aa0f649084eab881a0c5c17e8fad0d421a2c04395c705fa0b5c16e90df0459394e34d84f69c7b19e4a654dad85f63fb4a4e8f6c80230e1463f80111e1133762ea934b0afa4f9430f90fe9163239cae588b092b34c0c2fe48e5803604b427a93df10862392448c8cf1f0105ae00d816a8b774f7c78485ba8fef57c449f440d863a10341d546059ec632041f48f6e8b77150446e8f86881b0c5c18e902b05fa55bc85f865f0cba16ec64a840d080e401c3598605236a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe861d0803b030a06e40088e0b06324cc420b801d119a52741c2840518560eb433c845318fd0eb61c2803b26620c748cf93b909de0eb2229c01b007618d4b0144178076007400881851c1623340dc800b25a653e420583a517ce0e7a205c03b030a0044705800b25a653e4a20801d119a06e4998910b07620e7e88594411daa17243b48fe70eea0e7c28b8ba916f22cea1cfc51715e906e60c28a191d1e004401d8e0b00160e140dc92d305520e5c99884ed1f110aa6a1d8316837315fc2b081d3072e114c21941158cba1b92008c2a900220e7c1cb81b90b3200ec99881d3003a061420b811508160e141428f671f1e3c4c7ae83b11781105e008839f03a606142fe42a980220e7c1cb803b2662074c0c2838507b2121c2fe800b0fee13b415441b98076061400881d3072e4cc420b945d063253e41e3811516be2d6c21f857110164e7c7cb4115a8823b540dc87691fce1dd408a4417873e0e5c1c283d90bae121c27685fd00160aa696982a8822b10fc5bc8b5480230e1401d87e900160614008839b082e131413094f9233e4b4c6038114898b00ec3218010882f1584350401180220e865bd83168633002c1c292d30bc2301c130919f022b13dc7c54011830a0e8418c856129f200ec1cc9331003a004408a840ba33e401c20c4115890e0e1408a8ca52882442c76a83b11f260f340e88dfb27022d5480b81a3033e1a24752912d1ad10046243803b07324cc43f4884d062e0c748cf865d200e004427794448023121c1cc84170816581c2629301049a54740cc8010909b121c18c803b07321fa400e8385050a213418e919f1c7a4ee41d6484d8d160c6601d839907421fa40c2800b25a60e142438319180e3dcc7c283e71ed11fa60c285830fd217f2402d07127564d0c0cf47e980761c061cc933108222d5208acf71022a3e0a31ac03b233e428c277903522e915862eb907486330c6438085c08633121c99887010b96467c12484f72889061601d818503a60c641ae95ff072e1fa42b08647086515861cb8e1708650c6601d8319084357fc1aec805250d0c6601d818503a600741cb839f26621584426869b003a352c8cb800b25a600746a5839708c20e1416d83191ebe3c2c1ae83d91bda18d48c48079057a3d846878f3508420a34501484da7ca2564411d19f244115860c2803b08c21584411862b0c6216cc15e945090470e7c0e9846124221fde1cb933107b2497c8cf84ee8ac300ec0c283972662074c1c287f7001618ac96983d906bb15841ae47f7830a0e5c995803b233e1fdc0c2801d0e92021a3fbc1850b6617820e9c063073a57fa0c2c03b030a074c3fb869b0c82191c21b843317ce467c41148259772145c5f94823811213dc62f47f783a6061401d86a129f21fdc31585d70cee497c6208823078600ec0c281d30d421fdc31585d70cee208c92f8c4100360e6c441809b233e2f3427748238c56371421995ff08ae15fc44147f7a9f21fa45f383c3003a006c1cd82c314f6192436347e99b8a47ccaff87d18b061396a4e8bee83a706140e9869b0076467c01d818500c657fc203800b07324cc496981d3070a13dc7b18f6f07ce19043238f8283a7018caff8407080a18ac35085d70cee13920c2c1d30d3606122b0c50708c615120c2c1d329f2061401d85610dca040432f92c7078a0e8c64e92028ac3074ca7c81850076190c94395ff2c2e1582321c20d0789189604780910c6515863158561062d17de315816f0bee024c5f845618cbe15820e9c03b233e074a2fad38102b6068a2b0c3a3285a57fa0e9c1d3062e0bf435091970c4a48820e9c03b0ac20e140e985f50c851bfe2c189588c87416416d83c519323fdc6fd45f5a0b2190c2ed83c5288a428c18e8317011e024407d865d27b204a42fa41d383a61bfa3e6c2bd05d51bfe01d856120b2121c6fd8c5f078a428c19583d283a700ec2b09059030a121c0e990a3063a0c5c045808f07a603ec32f82fd2bfe09fc8ca83a283a70e14a2285bb078a40fc2c98b9d25a6002c18b865d03a5158601d820d09ed061601d919f030a018caff801d28b2465c22e856120122dca2b0c18500c657fc00e9459232e121c80385610732175c6524561830a00ec03195ff003a51648cb8399266213dc8038b9e830b0c5c03195ff0cba0614b00812f003a15841cc845d070a17d61d684870912190c05f8c988ac317e414243ada88a37ec044824b04921bdc74689ea830b17d40c283ad08ba15121d6c65d0076018caff83992662006c8a28e530ac20eb431545618cba018caff845d0bae220c1d6c41121d5061601d80632bfe0e64998818509dd0746550837b15a9061632e80632bfe006c8ba4075809207440b1403ba05600ec0c28ccd276200ec66683ad0d3a15840c283ad0d3a0c5c17e80750f960a1c047809b00ee3fe2214cc871ed20fb47c24075807606143e5831d062e197432f8ccd075a3474aff86ff04de1a6c1e2848708521a3403a85fd073a5114775824b054101d632f85f900ea18ca214c31705fa0c740ac84288dff175c92f926102b20f14129889f0d8a1bfc2fe46d1980e18ac2f08f8e875b00ec66687cd075a002c36843ad807606141d683170f9a3474aff869f05fa197c18e88ad1c161f442f092110832118c23e815902aa15923e8c1850f9a3474aff8e0b0dae398a3e6c03b199a) (ReplayFast.packedGroup 6 0x46008869f205600ea023c1b91ce900ee01d8011021657fc65a808b0156002c02390a30d3a014c315838525a6301c0d287d48217004434e810a827304e40a241a59b7e04fc643410b803a011c055862b0076002c1c280110a924b4c60387c304c2467c18e8317013219740d2838500164b4c08584f31f150696757831d233e062443c900710ce091c643819703323b8c7038e55034a051c72c410b80164b4c1c2801d050a042c7c582fd1caa0da4817855f072e10a217ec13d028e36fc643808905f902ae055831685fb4cd446a819e85a314dc61040ab8076467c008869d015508667858ea3051e343a055c03b041a0bfc055812d008e197ca1695ff05fa0e1410c932b05a2545c27983990bfa484437b846318422b1a10cc04705fa026402385e0815700ec8cf831d0022197434e80470cbe50b4aff82ff05fa02642f0932b072e3db42a99174813310640438c3b2145011e81583170076467c02380110d3a0264aff8205012a024c00586310155026618e801705fe0264096804700221a7401d810706320f5c279808704320d7c1c643199c96011ca1d8f0d058e0c6401d922507a60bf4851810707a6095c3e688cd18c10c66023943b1e1a0b1c01d8107002e0bfc04c82fd0cbe004434e862706be0c621c6c3850b7a09fa18cc12d09e60c649ef9007214602fc36c91951bf50c661c2827f9e123e22023c099007617442eb919f04fe57fc0458093012a201c16a90a307ba13cc1e19445091620fc7fd800b0c62011a13fc5d705fe197c32e8385013200ec096827f072e16e42d9933109e61bdc983838500164b4c5669553159d09fe18e82ff013204b42eb85d10cbe19741c2803b020e13cc13f85cb04920c6400592d31ede320435783eb07d223b4458908911dd0c6670583c506322dec845845121761044783427f8bae026401d810709e60bfc09683850b6a1bdc13f800b07a64b4c45990a30d5d09fe2da803b020e005c2eb85d105fe0bf432f80990022189c314835f071a104404e8b7b232a0f1436b827e871b0e1417f812d020e13cc37b8017071a36b420391dd200e155c9ef8f0911563e1a1c6c38509e61bdc5634099a0560c5c33e801100760e741d9803b002219f41ce839f05fa1a7404c95ff071a022c85182530e9237fc00580aa813300ec008867d073a0e7c17f8e8f07b202649d682c7179a0f5419583a087ab005c6d684070aba47721d0c09907b219f43d8855d18c2154c8038de703a50e7616a802d0a6e57fc1ce90ab2c0d0e7e008803b07660e84008869d0ba219f401d87b1073e57fc1c68dff21c6002c02388731ff64dda1cfc3a100221a742e8803b0f620bf432f83850cfa005c1ec809911a60c741b483d51c16233400592d3073e136461385250aa222cc47688ef11ce16fc868439f9c16002c9698385266a067c1fd83a308620e7c205860b16a1102e5e2851117d50fee1cc86c118fd0f5634e83c5063215446f34319870a0c621d0c67d002200ec2d983a12c2a14dc85543a187420ece08084e128e50e8617f867d14360e842a984d887430bfc094438d85fa57fc02e80530b62449a18ccc7f25a62adc7844011a0560042154c17b082214320dcc13d1bb1061604d83888157018c030838511164b4c789404780c20e1444587fb104e2234969870c802300ec21080470022061401d81b901560c5c8cb950b273102ae01d80110d36061402381b900164b4c00e8385050a02ac1cc8397055208347c793611e26145c5fe41d3a7024df2055c01d050a002c1c293310b3a1a6c9698825074202ac747838d26c102ae2768f6301563c3a0dcc583037217f418b9399073a50ea023c011030a0e1401d85df0baa176c02381d30372002c18c83b3074a2f9c1cc8397104a192c21b806f07aa0e7c9b083fb0b921da47f38fbf0a2e141c292952287f7145c5fc43d5a33e428a1d9c011063200ec0e981850372002c2ef93310c964c847df43a19ed23c54055c3b101550c6601d801103a606140dc85db0bbe190c18c439f9ee63e141f58c868633002c9988b7e8373006c00e8e0b0dfe3ebc20881b883a7175441141b984fe023c03c8804808f177c969800b1c16160c38085fc802300740c2803b0022382c0dc88cd008e4d040e983a517ce0e7c157831883a70614008803b008e06e420583852682007470588cd266252741d08acb03a6575478a43a1a662382c1c28319075a0e361d88f6686330e147c742638ad2168c374858e808f06140088e0b0076011c0dc8be7082e0e141578263233e13bc7c542af875a145c8e6902d19bd098e70583190cf20e5c345960281572f0c5078aec808f00ec9988417002200740c28e0b119a52740dc8385063253e40238acb143a145c05541d38c162d0a055cae9176a1c345044047874200ec0e981850022382c00e88cd03724cc420b949d083a0e341c283b31ed23c2c7af85eb055e11241fd874d0e9e436c89080470e2e141c572404780360f54117831d233e3a8c0f0873504c63cd414781f9049655146878c791ec204a40cc80ab1b12011a1d9c3a10076074c0c281b90022382c9988417003a2334a4e83b30e2e141c1d88385075a2b9478a43b3882e0e840c28011007606e41ea8e0b26620e141d883b3075a074c0c4919f08a61e44044843488a7006c1178429190e04a484d8dbf296239521d6d0271781)) (q (ReplayFast.packedGroup 6 0x15d46d0859a8547222c46a803b0f0e09948c2880123061a0c4768f7d0d06458c64887ab0a2614643568ce10546139c40d8b3292d319fc2ba894b86021982476cda12655206e16a8da109511e8616a92288f0f235401d8265111616f682a851d230909968c185d112d2086c93c8253017a1f3201dc88b0d0600ec13282db0f42510c43892151afe23b433385bd0f0d1e86341803b04ca4d4c9c747878f261824309d0d9149d16f64458265074a1a0c46a803b05b6252c64887ab0d5a1d1490a868328861e1c50d88e121c916769ae8ce084cb222c341826514390e0e32d938b07290996132803b11aa1a0c16d86a123fe166c32d859d039a32d497980f5024245049c5426591161a0c50e8683145e184c5ce903f00760e0c1d288d511161a0c16d8ab70fae4b7c6ee86850bce1e943d5872d0e8a16f48c88cb51bba0e9455d850d0a72059c608829b04b21e1c13287a08b7b1f5c34287a30eae3f9c3d587450f4a1dfc1808ac10b79184e341803b05b615dca0a8b9d207e3774246921108c630848c8438391160e0c46a8ab527fa2e7481f8613156e1f5c40d852523222aee6ee85069037206c28e83ad1da1206e34287ab0ef6206c7f28b06956f138409295b9077d2ad6a70803a8c271a0c50e43838d0600ec16d86130aee0e0a517c03b05b64422309c6130075287687b88ef8a3a510a309c6132321087610e82268e7f0c040bb80f522b516f62de873f10ea28ba40dcb69171647445c347a191de2b7a3c3ca1d14890e0e5ce903f0706026c6ee92108e7f147428992b511c22e42309c2a9077d00ee01d888b0d06102ea938521288500ee341923b0d424694273803b081625c44824611936a0d3c526440ba4762354180888b007646944a387d709ce102c40d82d51a5a12a439f83bb2b5a084c91a827104ee0dac19b94fd049a0bac77985250d0a1eac3bd8787208e3b42205c6830fae1a143d5877b0f0e3df201dd1a524762354445868306565054995857707763b7cad685e70032084c5128a190816184463d803b079e0cdca7e8d2c8c234694a0a932b077656b400c88d51dbe0cac341923b0bce084c20582791116139c2bb8a19045e251c96d83a5063e34b49fd8387081e0cdc07894fd013a142404f85250aae1f5c34287ab0e8a579476887b511de18343088f190c260df442787a0900320041a787f295331984acf84aa9297505499592471295298e0be873e945f2e145b8906516cd25be26f896e928f1b8c4a34a25842654ea50eca51148223845264a1b964e2c8c9ce8afc9433084ca624a0f9b5e2942504cc7b083e14ec2b284572a5527b60a69372938f0d3c4f1498f821e05924c3c59b044e51b24bfc3bb26da252e1dd894a92fb4b6c91f846492e34fec25584a90732116a4b7c44b29f6407c4b6c3bb095125461dd8950925f179c497481b903625b24b5c1651d0605724b4c5d113d9259e18194e292bf19fca0d49599e9e165c91c933328d9254607e894a928b25142554947902a136c4a2cd9126da04222fac1590be9250e98893f2925f568c2cb492d824a13847744913824a057a488d447208523d623a91de894f3b647f7801f094e37f2478c27d228523be5688ad511c22b6a476c59b11d72b9c257481b91d6206c49689430c1202c2475c5210a261e4c4b4860912d5001e2048c1728f6484423180068f1309d46bb40a18f120282473c1d1079a3b5246ac6831116295c005888b26f2392c46a48e5809e02ec0af48dd8812305c908862508ae54fa46bcbbd079a2e6246ac68319221eac35692cf18164e749da488b841e222a10ecc71043a4c6a445c88b00224d6a370c6e10345222e10786831115234e1a48b5c8d671b14359488b862e222c0088cc311a3147c466488b9116002a466c9ab06922a7a45bc2731aed22ce4c88517131d227e44f89ba8e8f19a468b45af8b5e1d1a458c4df095922b62be930691574a848a7489f913e2d4a450c0110bce31f244fc2cd13f9227644e896f0a26254244ec5210a2a2dd2448c8f10a362642446c01127ea08a2445d415202a4caa43cc8f50a2a147c4e3484d92ce25c2412c9870a362ff2411c08f091d201e305897c900b0c8c21b47fb84ea44d23fbc8ff0a3628923f4c4050a1a141c0cb860f086d1f564bf851b17e51f0e23a8b768f6319bc3368bd28e9f2e6c1e68bbe8e9b084c10b83828e9311e423a89468e6b160c659470184e61f2a37fc14d28890ea62b383a88dd30f3465e46438c82382a31ac11f0bfd18c600b83c31b8913960b784e5003d17de7d7806102de528c00f45bf85aa21822ded20f0a2214745b74011841e00422dac567058516c683994868b3315a42d2455f88c6484226cc63b0997119c4a244c595ae145c56944c18c0e382a229c1670c3510a691693fa88431b3c283901f09961c5a040c8cb010224fa20cd1b50ca1105e88084a8881715dc0f791a087f7203c1d285c887db05e40b743e9aa7e023c31281ec87af16044b943d58ad6420a1d9cb6b0a3a2e6a1d5c4a707550e8636791790bf90e7e6428f6707da3e0a1cec09b04590e36062811923da0baa10ac21504a10da66e38c3307d2373218cc4c1182902ae2c280aa85fb2a741bd8ad084c3183cac741b987ea351a0d2d597213505168b684388217002c31592d30f8502ae0b785f700c23eba01dc09b01223f2417581e50499) (q (ReplayFast.packedGroup 6 0x32443d2876b0ea632742c8858d1b0a195465282dd187e32ca652c21b0cfe1d4c3b58011194a09340248c3f193a16346c286551967293c18984a5162d32962c88c9d87620ebc57d4c898d063184643c5d50d4131fe10d93670cfe4e2c63f8c8586021ce263fd367020612ac0a9815b23920cdc8298edf20c249149328be098f7040ca244c618d0616242f0869f27fa15542c486830bc20b7c34f81030e6a318410b821305360a8414384af257e4b6ca35864b0c82150423293ba98c31f5c3549249074a4912354cc910d521e8a39ac7350c8217f491584ae987f081473188ac8aab00442aa8c3f0baa086c6bf816b19221e943d586ad09b2318430944d98c161362630c67f0d06549c45686071da2149423588530a2a438261fc6830b12178434f80110aaa30ee34195270a3625c22aac5890aaa30fc61d816b188318c43558c4118c2507c1c091ae98c3086c33f938b1db6245c5bd90fa988316243188c41012230cc3554c47915a18a43138c418646027460880711bb530fe34185890bc21a7c61dd1ab0aab155433f85d5043605ac88484e7108629a4030806301260254a178393070e0f74a3685ca94d3139c421821b0cfe55f45348b7b1297252c1c34b7b81360b247e24a69a1f60c0cad648d9a83e23622aac6830b12178434f816b0b121a0c2f082df21860b545348249042e084c2aa8ae3226e192c00f83b726412b8e109824905aa507ca8e8e1325fe01c409081d902b929a616a87d70d0a1e8c16f824d009229a43549249074a1bd62548159095d155637a957f05c6196c19a81c3003e4bfca9b815d2b2e1554235818283870edc705840703850b8e3e2830502420b8a3e2c01f10c20edc70584070f8a2dea534c6f5101e0c0ca9a480faafe054c19b925115c60e1a354c7571fce1f5c59d8b25169243e429683cd06ee4b3425f43fb8fae1a143d287ab0ed61ab41fd961b14d2172428b83a5101e2a121fdc7a50ed61e8c1fd851716722c7c2b486f109260c3c35443fb8f561ab43d2876b162a0fec58c4a6994d20fec533476f8ede2c52619c2d508260272616c0190606084c997461f8afa4d2c30f93e5176a4e542018ef098570edc2038432984305bc60b4c158b0a17fa5f9c64d05aa102464a83ed20852fbe41f801123ba100c5f98b8380e61c245c1819e875310cc1d48bee97fb210c6508fef17f309cc8f74bf386be30441378d2e97e310ec6ca81a297df10dc2fe860300de00325f5c17706e90aa615487d097cf102429c843700de02748e18bd382de05e430d4bcd82de2d943af89008abf157c2fe4bc1880e007a387c07320c647bc3638709033e09bc139907d01a60bb43878436977305640ad8708976b2e9c5b24ba9a67a28ba5cfc8431fdd132e30586dd1d12132c3dc41ed8136100c5cf81ec974f05dc07a819c974709f47e44b9f8806115c2194b8588a2426a5c1c0d302192db6876909723b92d9670585ff04fa007a4f5c409182e398c908490196da463243cc40927f5071634181c510f200446618901069214544d74901838a2e1247bc27d0bfd21e60e2907910f20d1428a890290f307145c190788a0323dc1a78878838b05ac2c481c50016140448082d516c6186c5b3817d28de2d92280d02b0a01240600886832346002c0e2816b107e2d8c64887a50a3e573448089ea8dd708dc37541c582d6002c20481c5261e141c1d2852519223b443d286070ed6305c2b3858c838b002c0b581c5170d24063b5851f12021f3c5c5c4a309f5234666192a1199a23425c3d1390f692e165518b838a2a243a5bbcf710b423b825bad2eb181e12ba476c27515960aac476837296e7102490f8db508d62dc421b807113c2047c8424b718c8e4214acc4b6f981e09ea5b6c27d12992da608f860096cf339c820444987ea476a1fcc44907f116d6204930f283a0e9400c85b50b192d8e2048c8918dd17de08f85f696bb429c54e4b0788ce4e9257ac30715a12896109912e91a700441078dc28a171474589416b807631dc28591a5120a1a0c0b59443242e139c25483a511a600ec21483c122fa025c582416b82d6485a4b8d15d149105ae0b5850b841e234a0b5c6650d0605ac8d285212a4e139c25483a50a16248e9248f7c8a1746940b589050d061484a9384e712e2241416a86832a4e34b407c88d306021ce4273803b0a164d8c34f85390bc23044ad795a9049d05ae341816b28264694290952709ce142e25483a50cca240c47d81f7274105ae8d288d30d06241429082d502d6549c49189031a5a4bfc1a780df1f4e3e3418188f3127228942b4850b11f52bce024809c95db15f491448d391a62bb44d48aed0d0614846614aed95da0d145ae4aed8d060044a7a951a95d329141a28aa095cf49bc1f3880a95cb15a43b68779216e1bc2571c2c10c692b7e30388ac95ab0f1c2e54ad38c1a1e1a245c0bf09152b462c294c49237241c48d4acf802201420c9c4db032525ce2c08972959b006c9b649678b02259a291c50f0a452b2e2c18bee958f00646fe4ab7877a56ca55acc9d29b525ce1838972945f33146104333866611aa50ed185161523b602f8ed891ab176c8ac47878cd2474a07dc01b01f64bda01dc03b23060a8c72584b111aa1e1c4764a1ba9f616e489748ed91aa00ec4458e4b230a46444458e4b0aea166c40d83bb0f41206e28e90548f0f) (ReplayFast.packedGroup 6 0x1e9430383770ed61fbc25c9055114e2424abf8f7d1b0a0e9492284af01f24bfc4f6873922fa1704a8589170d8a150479844b98cd21a143d187570cfe124c25c8747078e044cac34369819e4c243348801007a025c34191090d0a1e943a98369093641549f783b109263df4252851f27420c4c3878902893719fc273884307ff55f493582212afd0da63418a1d0a3a41549a9816a846b09c426742278a322872067c03d012e086cabb803d0436025c06791d7265a44bc08fd1292a81033e01e867f04364e2c04b85892212033c65a9353023e3b6c9b486c521c647ca08fc03d2212033c65a93530cfe086c9c580971db656fc9b484611922304465287a4819f442401e858902d631040b5821b012e139c4218a692706024ca17838728d9019e10d8c7f04a500f608f869f007a08d4341806720a2089c0674235823e00f409284e100ea025c03381cd196a529c171809c80cf047c01e8965128e1aaa01ec11f0d3e1f5c08f823500ce18449a990550d0a0ec401e4067823e08d465a81cd031204cc04b8289045e4d4c1b480730e1203d464887a50f561dac3bd86ad07fe0b8c294858b1772126c033458b996a3e8c24dcde91bba20121b4c11f046a4d4c64e8c910f4a1dac2e48368846b1f5c08f8097046a4c2434287a50ed605ac3088569079a3c941f9851f20a90fce273884329b908d63eb811f0266025c1448589045e05ac20e823500ba018c3188dc5086e139c1d284671a721a1405083f2846b05ac3eb823519221e943d5876b0ef61ab41ff849b0a53162c1d88b1515ce2c6224dd2490b1a17242b386ab000e2d221ffc76f07f70ec42c842b5890601c416e8dda846b025c08f84e710860f84ad68edf04264dbc127862b059612a41d2823528421ecc5a44235964a36143b5878d164e182c31e411f8d0608d408f9051056a4d5a113c70f23de089c10e8367225d0ad608f91091cc208d408f905127f9047e11a811f0dc6199a113c52923ae0c0c113411f9a3a08d40928681012e05ac88482df023e0c04996833b042e56641bb92b90ca1047e04b823502d6442416f81252b5e0b8c127829b1e9e047c15a42e3842e1f8a15ace0b070e41ea11acd1d046a1e4c1718683046a338498487d70d0a1e8c7f39245114e0e9415a892285c708d43418ce126121f5c342816b0f463f9c15a8f7d23b2185430842b5a3b243e430383771836382c00f812126e6387a11ac2b505c60b7c3638235012e1a0c2c484ed078a32747d143a38de20da6582851d16290b8e15a823507f64ff215ad1ab046b1f5c11a81030d0a1e943b582e315160ad2171c23522120b7c63d809705c634bc13795992b4d0b8e11a910918f6040c2c482e3095e461c9e585f685c71f5c34287a31fce1eac3bd82df012e16241278201042612bc9e58ddd291a181c2cc92530d2508d604b910905be32443d2876b046a0ad46c283a50dea095a15acc910f561dec3548b2504021ba45a4423582d6442416f8097218611ac952860f2b4d06b617187c5042e4e2a0abc51d1439025e04b81570b121a7c34185e882af083c04b868322c6025c40086830b12055c3c994fb0bca286c1ec8ede82af025c3c98133012e2004341881b0cfe229c9848ce10cd21a142968ed10f4a1ed4303877f06ee0ad44848f7d0ad6508411a8619074a12bc254814d02ae05644f6833b066e0bc41818edf0446514c3cb83a309360ffc4718301063e245ca848541035a0da438d809f013924262be8e0b2451229e3418a1d0a32338240dc5890d06025c2f247938d064d5a333c8f9069e242220bc67f067244a42e540cf9036287204bc0cf0d3e162434185e10436033c04b8011089621c46bf84170cca199c87b93ef1922184c3d586b50d5a1aaca408b8317de09bc23e835e8ccf199434188710d02136c4218edf13ae0ce4309864386ee132a20bc0110d06112c4388589288611d41d7816b0a3a422487b861309b652b420b82ad230e4f2c6ee90bd2ae229ac29d8c188897086c27091d7265a229c83740cf8022033c225855592e2130628b90f6889700440678555012e1a0c2c4910905be34742258249042e1b5c36384c10602564c294959903b20ddc4b587b5200a14941e1844f086513062258097042e13041c3852889834424225855505be0a6c68e8f4f0c863b7a225c0970aaa442468e82df0536475c89783771dbe0d9c2609076819f155404b80110d06033c43891090baa0b7c90a8c910ad2199c3d5877b054202241268201042e084ca6a85a50c26181cac98e0b003e3b7c09392f8819f52e4a7d844b0dc60edc2dc80cf0baa217476f4555a7fa05ac04b80110d0641444b885192885025e04b85551cc22ae456f80110f26025c2aa8d7f0d8e0b2c648879b0f56184c35694ed17dd2b7e3c9869f00222ae434185550f26025c64887ab0d5a1e9443880730b1217846bf867f0436136430988ad0c0e18a4313863b06be119c5f88bfc8f27155404b86831979025e55c80110d06510c0088ab9075e1e4c2ea809724291e4e008868315720ebc2c485e11afe19fc10d84750cca42243c98adf0c251fa63f4801e957331842aa8e610b121a0c6308555191218c465e81cd0e1203d465980730bc219fc10d8edb188e1b1c55c8b6d1b26201265ece610d4132ce12586c6991301cc08182e10dc131862aa801118c219fc10d8c8926a6)))) (q (q (ReplayFast.packedGroup 6 0x1dfc3328a39075e184c1f9856b04be108c2f943af807a00bc92d8c910f4a13ec51c87ab0d5a1cb43b586650d06458c01e83af27423594a9e85670cae485433f821b19ba1f1c6bf833708ea0ddc31f828b06c113ee3b584fb244e1f3a27fc00f1cba0ddc5c344c18d3e35fa1a8c02f187600bc4b884c106a200bc01e868312e21464a21850f2a5212e4309856b24b6458c0fd8c910f4a1e8c3bf8fe706c628e45488b7904be03f490a8e250bde35fc30384fe8973186c15481791b310d8e3b584fb0f9e037c1d28c4309550d4601789710d0612e40178971098232443d287a31fce00bc4b886830a32143ca219529005e25c401e868328fa07ec06f80fd06c60d4427d889a86c71a0c8b18a4523b2181c1b18d7f09fe30848ce44ff8cfe086c2ea95be86c714b435f89a7242a184c76d87d1245100be107836309fe00bc4b2822320aa144488344ff805e088c1b187928937271c4c64363805e088c24d836312ca1aaa24dc02f0b121a0c1b18417824a13842258075039a1a7ca5385e1013a085c8eb932d2ae50d8e017822306c50e8e8f5920886c700f49a2833f024a32443d287a30ed61cb43a98fe703c6086c8eb932d225e49441bb8eef098a0bc43da95d306c60d84292860702ce13fc12f85090bfe2cc219fc3031449088e11186e32bba0c0c110912e844741440b5402f874600bc111866520ce00441fd86850f4a1dac01e86ab082e147c19f88fa882f1a143d2876b007a27c49728d07162e0e946ad946f20810fee4d5851f11e5088ea0b802f844600bc984803d20aa19a434287a50ed613c41fd43558d0a1e943b5875306a900be111803d005e1f5c34287a50ed61d4c0f1c1e30b6629320f1c1e307620d52017c02f04460e8c10d803d19221e943a9866509362914521849327de0ec4288851f149e129452389030afa037c0e68416893700f464887a50ea61dac1aa83b10cca32443d18fe70cfe00f44f88b0d03ee1aec58b88ad0c0e49cc6579139161d0d561aa8590882f19fc45682a90812389c93382c30606105a017c223005e126a2d9ca430762172224dc03d0fae1a143d2849b0b1f4784524449b8ed6078c1d887cf268907ee326800e83c72c5495589f0805f1a0c276822f0cfe086c88485d51df6369464887a50ed61a0c276803d063e46ac007895f1e5e078c7f986fd0de600bc3329345098a0fcc27d825f0fc100be5278a3b04be1f946c2802f03f50fce34287a50ed649243e78a4e86ab16cc2c6422387e61a7c24d93090cd21a1401e82230c221e943b584f10de1088e1aa83a3218619fc2ce8305024244dc9c5833b04460e1a24dc3f30d3e18621f9c6e9261219a41aa83a3007a1a0c2c485e90b1e126c1f983cd0c21163e34287a50e3a1dac3418ce109e24e842c783a50a36195c25791f512051ba601e835507461a0c2c4861909ce55fc10986a90d6717842558119849e094ca7e804902320cda354c4e71f1a55fa30cc6a90fae1a143d2871d0ed61acc2c786190de2195c06f831514991ace01e83550d6607dc90e46b391f6146c4fa46a986aa0e8c33f821b2716430c2cecc8511b10d561d1803d0d06162408192eb0b3a1a7c1aa93090cd213c435d8f7d0c3e18442f283e1079a3ae230fc67f0c3e1acc9f24355874616740818133007a0c7c11786310fae1a143d2876b06aa18622d3c50f165d0d563eb86850f561dec3d2876b0d52293452283550ad20f343c387230b4e0acc8508e7a8d5307dc4fc8a710b9118c608192eb0cfe086c2ea938327161604aba461994e216422dec54124ea3b22278c58909e116769a991088a8f040c975867f04364e2c92a8edb1dbe259c87d8547001e257a2a3c967058228641c343a38c3216748d2859d007a151c64e87d70d0a1e943b58753074617242c68a5b0b67195431845478b3a32742c483c50b7a00f49fe8c910f4a1eac3b587530e8a16446c2858d0ace19543188a4f04361aa412985d5043609340e685b3235e472c08c8091016e068c0cf814d02f6151c77946a9843619fc020804907e2398c56a45b3843619fc0e68253049a444419b88ad186a068c2d990ed0dfd18c60fb8313094a27c230cd06702d516762ce803d02d617d60e681032592399a2ced4170b3a17d43eb803d02d6040c3428a710c3117d601e816b114e040c2ea821b04a617d425546198f4a1dac2e48591160a146450f81f71505167601e86830b1218c40b5859d0cfe086c9c58619049a49148c38a33020619fc76d83c10e7253dc8be873b0b962aec3e682bd08c602dc55a46318d0600f42c485e102d6167408182eb0c3317d482742eb84a6095c10b82eb2016501a2fbca7b0c8e382a01ec20f007917061398ba88143090405043ff908619fc1ff40cf897e025e10092cc807b025c341803d22c6021c0678683007a458c04b8087007a1a0c90a897120d61e943b5953d28861eac35691630b8201cc2fb8e611afd17de23c8f950c7d170601e8c3a8973146ca93436991b60e1a043c21b010d033e34f803d242a15a46bf906b0f4a1eac3b5877b0d5a2b9c2e4403d812e162401e80cf10020da409284b909c214a482a83b11f460f0c1ec955a8b1723940b04529987a088498644b9819e1a0c670803d06d24c2c3418ce110023e3428c95dd14390da61b4869f019e1a0c400803d012e4c24334867f19c214b43428ed10f6a) (q (ReplayFast.packedGroup 6 0xfe4126865b29fa07bc19b826b84d60e1a159c01125fe3b7c109825329fa0cf2134c1e3007a029402586e3083a00a418f86a109d219ec421957f07c23b7c0ee8213067a0ce40a58377049a3044888843d251209c427c84a90cc2100414f83a50ace141ca0585250b1a1da47f3877506b609a434c902d0a36182c43a898284d33c7c34c8f19056639ec37e90cb0e9609a41fe8f22835b1b8c7d381c303590a1e7f08aff17fd082662887ca835b4bfc76f936e814b078c01e80f91db6029410d867f04120b7c2ea93830b8e4daca96403d895e078c168842125d600a4017869b007a060c89b878283073f8c00f403d805e0b4434d81830842078ca11803d00521e0c0f182df005212ac0d682df14fe0b8c143829a835b2b8c1268153066e0e1c83082c10a0e10bc14c418388424bac0f182d1284600f416f80290b1212bc76f84bb035a4dbc0c1801e897709d4aa88071291e2da20d6c2930cb606b2210c029005e4b149094183830654da1fcc3390dbe4184284438d9f4e0a4a0f1c1e30d3600bc01490d6852711ac60b9475254a00320f1c02f0052012c86182930dc60b4448b842109760fe4274867b2afe12a43308213074a159c928858d02961da4488824d1fce1dd45e8838d086e0fd40088f1f0b12078c2f6902d0a36185447e41e3949e07dc0f18a2a89773e9c46e43f98b120a4c2f082d1122e10841fc865b0976084c97f83b727c512ee008811887f3162414985e105a2245c21080f90022198443081190c5620941098eb525fe55fc8c983b702b231b2168c4ab09d21a82149c67f04364e2c2ce80f30f05082635080f389d2497a052c33f29f60f6497f406796d60f345c4404b8b1200a403384e900d2241c0254069885212a49ea920a80cf00a40179212807b0cfc26f88b1159a250a014c029007a4b1c644403da58e00a40819051045e00bc2c4831f007a15045e580670d420b7c0348257209e056c0a98ec91af639cc6eb81a7215101a616f829b0206414439a806904da192c257864112fa4eea034c10309563d3c12683cf07f1019e8288c8700cd00f60148c7b020641442c484ab095e4f2c8c392bf00d202941718387007a1a8416f829b157637747a7800d2919029625791872796178416f829b0e6a2aec82f828680d3508c350403d87f2094a014c029005e4b1c4fe4029807a00bc079810325d63b7c014800f2286084c5684029a0a212ec31892c71796004408184af00520e9416884fb0f72478ca914029a0a212ec31892c7179600442a0810325d610740c4822f063e12bc1d28edf035a196c27f81dd042607bc12c904b03ee1f3c95e8e811aae1dcc01487130526029415280692206082227fd0510c62040c9758edf035a196c25782c308063fd421791b509fe027410b880f22a913fe02492ae835b06b433044bba58e414400885470a8216245e585e11d9207dc54a8a87151e126623c93e881e700f42c481fb01e607e608192eb1dbe12ec92a821320a218c425581f90cb60d5c24c906103de0cdc99d916689770484aa6449982064bac76f84ab267a141c92a8401042646d40f7824d20fe0fe60a9833685a3293c5478a3f05a10d5e60b846b0c42188c95289e083f3040c25592eb20a22fcc330858704260ce419e838702a64552079c03d03f6040c25584e90312127c099822f005e162418f85470bc20fe432d84810c56301c7658d7d03ee07e407983570e521b4a240c46b0812157a1fcc10325d63b7c82880110cc206b4a0d862b180e3ccc76593931af906b62c281ac87e711e46d4403d805e040c25584e9250900be107802f007a3702017c03d005e1a0c0088870807b00bc01e820f100100f601e802f00220fe424088350ff201740308cb502d61f9c41f93971d1a138441d866907620fca240c05d09ce1fe40308cb502d61f9c9cb8e8c87f300bc42383f90847145c41a43f9805e0ebe16a936721850d4610d91c88097246c291804a85a318543b041e3944e288435f8a14805f083c017835103c60b441d3c6832a4e458c290851f288643dc26d8815128e210c0848edf25e90b46017868303c6549c1a8803d0a42147c28a944321ee54a4332925b0d0a1e943b5877f09f6228c16886130d761a7c6bf94770f350b462c485b508d6186c5b393c10aa215647fb93de83c700bc16890f703c60d44341851d0a22510ca9486b510aa184a1aac81509b6064c016862d1b310b46017868306a2078c33294ad074a205407e84db007a496c1f98d99003a210c16894430a2654a20f1c351005e0e9c87b85112a521a0c28e9443007a496c3328c910f4a0d5427f877f007a496c51c81e30c260fcc2b5825f074a17cc71283f527ce35fa0f1c7530ed61a0c01e91630812078c1d4c67f0afa30b4161435597160d521d3c03d005e496c1a8868322c632443d287a31fce0ebca2184fb074e003c34f864d1afe214c81b87b524c648521d3c02f007a496c64887a509f6291434187a30eae3f9c3329163074e54a4429849924e61ed425d860706ee044c9b9833704361b642ff919c874f00bc01e925b19221e9427d8a390d060ebca21877f0ed6199424f818906a215248b184f90752184c1f9856b04be0e9c2f983f90bdd0ea65c382a9081211ac30d837715da0ea49e09373066e12043a643af805e144ca9483af20d239721d7c03d005e496c64887a509f6) (ReplayFast.packedGroup 6 0x143c014c2d51109002603a869d00120294014802f1636492c28f851d127e2c2c0e680732691029603a869f014a002403a8029005e1a7458d851d0a3e2c2c925893f001e0aa40bd873f2a8e2f32052c0750d3e002418080a5235e0e041bb867f04364e2c03a844b0d3a00a401780e107ae147c0758c47064629ec4c48e2112c619bc26540eb9ed646a40bd8ac1093a4a4c362882081c32f145cd866f01c2311c2658bc281c32d847b591a908ea05ec744849d1785029603a869f005e00a403a869d0896086c00491af1636472c1c0830101c20ddc08980a50646144428f8b3501d6124c1998f4912c503ae1bb8113014a147c075820b11fe07dc4b1851f06ee054433787bf259614942358e208417003c5f3916e82a3262445a87be81d705440a68e27127d02961d98f6b2352124c96187be801301d434f8009014a00bc03a869d002203ac4b291c681d72ca41d884930cde03ac529818304161ddc7f48af684170bd41058569169903ae54a8af901d63022052c0750d3a00a4052400980ea1a7c01780750d3a0044529802f005201d400486cd07621a7422582630a3e09a45ec83b317ae13fc4b142698762124c3378ae105ea4c745a84263805e00a403a80090d9a086c03a844b0cfe1a74014802f04c6311c1d942638a3a144403a844b0cfe086c456860707621a74017849303061ee433786930a4a2cd42358b0a83071dac3a9859106261292075c56905ea082a004c0750d3a0044017800914a503860089118801300bc03a869d0b1200a4099822f063e038458d800912ca1a7420b86b080132b843ac8b2909260bd41d8820b0ada15bc2b480091451038601780750d3a112c594802f005201d434e8b1b026608bc18f8ae101c20bd433784930762082c28f856d0ade002447f40e185ea00bc01480750d3a124c3378133045e162418f83b1263a082c28e85110ada15bc00489f3145a280c20482a914d60c8c614400989261f3c3b487710e561d547a284a501d603841ac885f001101d603a869b030600bc8e241e396e247720c1c02900ea1a6c052c02f163501d603a80a50052060c0f1831107e60ec427183a50022098c13483ad0c56148c5d5852f08ce0f9c21986cf1f75148e27185470a45098e2a78a651756281c0fb866d0c1a14bc1f382628a9f2c542a3c4790a5f52ec9f44311830601d4052802906220fcc1d88b11074a148c2b4850f0a3611e49268953172201cc8f98d5b07ea2e5c1d6908c8a47256c5d0847900e647cc6ad83f517760eb42b5908c87e701d41d8802916310c4603a83b1005201d40c1831100220fcc5328bab140e2e4c1e681f70ce6183413143f386220d6e58a924d161906b60d6929c83db356c0f68c2f20810cd629694d086230ec458c41e3830601d4014802f03c60c441d8802f17622efc23c93e90a4a35bc7df431183c616242f083a5076213b45d88b9b177e0f3423c87191f721e447e74183814a19fc10d938b0d4249842eb818283c70ec45e241998cf6086c19a407580521a84052807506b60fcc18882690332145c29185c90ed23f9c0f1452392b62fd427fc07309774224233921883330cfcb0780730332219a188c0a50d4201d41ad83110a2e2ce41fcc039163d0c4605286a100ea0d6c0088517179e2fdc54284930ce615a42e4831104150fce00883f309c612ec28b83f90ed23f9c59c81e3a06e078c1d144bb8a2e14445118bf7150a2f7c3e78d6f0cda1da429282571fce0abc34943f380220fcc28b83f90ed21d8c28b83fd0ad2202c210c3cd163d0ff628b8b3887f317242c8961b03ee287a1f9c0110a2e288c5e78bf7150a124c33985c903ee1b9c188c77106221d54252435b8cf6086c93083358bae4e2c0c142d18d8a35c421c4183849e3b6cadf926b0b8e19241cb94de80eb00a403a818284d3138c12bc12504ae46fc9f986cf0abd095e2c19000848b1f4c8ee83990785060e58c8b1107e62c5203ac029162200a405286a1048a086c2eb925f030646ac2eb925f043601cc5dc80752871091658c92610cf604cc017831f04ae00441178a43048a1da43b8876b1fce1d943c6835910662c34417872308f214b4337852f21f218fc5d2854e84af175c92f821b0305091612287cf140909163e78d850b1a282c2b384091929085e2e291292851078e2928d6e814b00a464e80a4835b4a640e4419989c64cb4a1a824704920a849f581992765060e8e5811982a6094a052c0a50052060c5af8b5b023236a20c1c5d7090e16241e28b5f1f3e046623c847516010296014802f16fd01d68888337029a05440d1404b8c4a1f32014c0290d3e00a401780a50096139c4218edf2afe4dbc19f85890d3a29a43158c070bc23f72025c02f00520294025869d09ce16249a985e11a5a060c97f8119049e227410b84e7095210a49b183010a7242b404e833500e9060e8c384a88233162444e93630a723042052c029014a16249a986a90d3a139cabf821300221aca052c02f0052012c34e8d2d26a600442c484e70bc222749b180a50a72046412b821715e502962738011085212a49b18301078214e48568119066a091444c8162809734b407c8edb0d3a4d4c2c484e7113a1e848be8428807b11e49d2402983c609a434d803d014a012c0d686e301f200a4017878305be004448b82d103063e641db860f26410b460088e130426))) (q (ReplayFast.packedGroup 6 0x1c843c68315090e11e464a863b1d7a506c52785eb1d15127624e80092a4a10d423c83d709735494173834d008a278c1668e9b279231321ebc58907ae143c28c88bf014a22e224ec0092a4a10d42c4803d0a1e26dc28c89af014a26a223dc00908df0fe421ac9b114920d3446043f98766146c1f9c88f069a240a1d9c51b11e50e4e00484f086a3002410784f0828b051424343218c0e54e2188c3a5225507ce2c4899f03e608f412081f513ca14ac63a42cf8cf6518419b420b9d3e090c62b40ed9d2a090c6274087811a315a014c029193e03b46254029847a08cc1208c5a80130044004802910e21a740148093001250bc04383870415021e34d80090052004c04581db1942162404a806300ba005c00a8e09091e021c1e184351281021e014809505aa021c2a190b88417086c92f85d7066e4304a2f94288237364497540eb89ea3f62023c30326dd00a6014820b008e046c34e84b30d3603ac1578aeb07460ecc58a8b1707260a4e2b493e92b6e4232075c69d0cf61a6c00480110b1213749388945074a085c07583c10b920e5c3b48d531fce149481b8b3d0a322c2210bc843173e3b7c1098c51067247bc14082ce82371a7433d869b0b12086c92f85d709ba046c1f984c9042d046e10d8301235e472c1c084c90b8a385c9f0909702360c845aa413f8ef20722023c0290d3a00a402380878526002404340478052011c09f426987fa0fca09fc69b001213bc92f831104d1011e0148351041600241fe846f0d3619ec61680110b120fe409f8183008e2ce458f8b3b1fd21ddc3bc878f09b111be2eb83f2827f19ec0048c2d0d36162492f84a903060edc5cf89170b0e1982023c5890022002434d867b185a0fe41fe868b07e618ac237860b008e376409f9017196111be5a4924d16490ff69e0904287f32cf428c851b161224f45cf83a91b2a49540bc904287e7086c08fd1cb2392047c19b435180521a6c004820b06a20f5e46388c106c622f21d4c4af01fa1fa21b1c52d08f219bc52e435180122322105c0290d36082c34e84b300120d8c1aa83a906a20ece1d8851107fa15a42e487691fce1d8c28b866d0c1a36a47cb90370b4a11bc23d8845108206dc158853487532c5458c860d0ad24e8c5888afb08f24fa489c83a2872711e458843638052082c33d821b24be175c2be93690b86131c26486290602307a1aac4dd159a12a49688d9902de18b41cb855f1aa5082e014869d041600a434d8009010e0c461fe83510a2e0c421a8c51716790c461d883f8841700a434e80090052021c34d826904160a4e34d826385260c445958b3d04c62c7a188c50f163a493459942938b4e2ce2134cb1516322c349268b108417002401480870d3619ec2c480a5030703ac0c185192a7a1dac3c6939d1679060e5808b09249a2bf2075cb390a322c12052c29308d6186c32f92a52782403c19d8b6720c1021e2eb8086805300bc0528029163603ac34f802f16a6060c5a8860b005e2d448e3856b005a0fd42f691b90f01060e01780110012471c35a88ee81d7029434f802f002203ac5a98029169a2c6c594849307623fa452981830eed03ae0178b53005219fc10d80eb16a200bc0048b1b1652362c3b48fe70cde082c36e40eb81d615f4004867f04360c04a8c420b86ee082a075c57d005e004400480291636029428e85112886147c59a8409182e549c53583a90c4e0d7c5c14029814a1a7c01780eb014a09a40c98b3516a252b41d2881509b62d4c0148b4d0b9235243b484fd26f500a6017801100122d4c305856b005204249d19443060b3e345cf4269814a1a7c05280eb295a0e9426d802f16a609a45a685690b921da47f38763206e202c29294ea84d300bc008800901d6029440a84db00522bb41aa8843166a144ca2140eb814a1a7c05280eb062200bc5948305005e2d4c1348b4c862300bc0048b290cde0c0433f821b235e472c33083770fb215f42578b51074a0c44199c60b1c5e1a52075c02f165202940758b4d06661a7c182c02f16a22d345948b530c560c14017801100122d4c5a68615165202942c483512886104c2f083e32ac90d4630a856927450cce017826906231a7c5a94269805e09a4182cb3504c714c4131426980120044306856904d24e8ca21426988d61494131c3cd29a103ae34f802f002200240758b510ad62d4c30593a3288600240178b5116a619fc10d8b290cde190c105cf9b02560cda075c67f185a00442be923701d62cd428a85132a4e510c57684e5076e054620391f281d715f410d867f0f8e0cdc5498387079e398caa58b7a814b00bc989802f014a2d343508011001200bc59f8519288603ac28d95270a1e2cd4336815116a21854529820b0eee1ee4a6a869523ce08041bb852528da141c2029132841715a43b5877f06c616348cc89fc82a32dcc25c40eb801200440178b3f0a1e2cd428d95270a32510c27a928d173e0e9461685c90cb61da41498fe70eea2de45a840e1967e146c28792dd2a4d029635080090baa021a014c30501a20d42004c0290d3a0024017886480eb138470493f280530024014869b10ba21a2014c02f001201d40528009005e2224008887f110e2034a178569104e0bd43ae8028814b221c00b8013002a3824a7d851710e501d604a809300c6005c030821b00ea1a6c93085d707ba0e4c2e24075910e) (q (ReplayFast.packedGroup 6 0xa540fd82e905d7060c21a42e9a4e2254496841fb835a10d40fd81838a2e060c4d541fb801206b4a8a81fb0aea033484741fb801206b4a8a84350d360a5433d850f0a3207ec1fe94bf0cc23b7c18183bb07520e4a0e9c59311d506b634d8295035a17740e99521050207d41ca859683eb006c093836920f5074e34d8295035a074c33d85dd25ad074e33d85dd0d1a07d447583bd2986074c17541ad801206b492f82e909ba582a174c5d7001209a492141ad8012582c0d680090d362cdc14a867b09ba0d5410b82ad8a322c0a0d6c0092c1619ec004869b014b2d1459b80a516822c840d68b42814b002459b8519248602945814295811a4f1404681d7052a10d459c85dd286a2cf430682ad09ba0444a90862b1cea35f40a188c0855b0a5421a808d0bba50d42778b3d1672183421a85dd03ea15dc03e862b08423f0214ac3f9011a177414a82ad28690a5604685dd286a13bc14a8301011a19ec0fa8577186e430c0be8394852b02342ee9435052a0ab626e91aa852b02342ee943509de07d486183fd26e64e1c92841f58bba03342ca408d80122cdc28d8936810f021c0468fde83db11d462940ed87723b7a066c67b077653fa01ec62b007900261078008807b301c7ad402f8822157c5d44009807a00bc432802f007a294c066869f019a03b40fa8009007a00bc9a98b1b02ae00bc004803d01da07d406681ed26a62c6c5a980730a222cd44b2870f15023df433784930ad6363490c874108ce0c3c9d241f5819a1a7c0178009007a24fc2c48b530bd207d4105c51f163507d606680ed007a002401781f5055a2d3410582638a422872105c4e70a520ffa0f6c9970b120b9c44f81ec83eb002401e802f1375033601e802f019a294a0f1c7c121f103360668009007a338413180ed005e0ba40f18f7d052a0c040fa877523c605ec1ba84490a1907d63b487e51b0a07d41d2924504150a56004803d19c200bc7be856b13762b840fa871f0a32037c1708a1c83c70ba4004803d19c20334131802f0a32143c50e8b350812078a066c03d005e294c01e82e9005e03341788280819b002401e80ed19c20ba401789fd132e04cc1828f7d0a2e143c0668a8120a24c4a066c7e50ed21cac7f3856b21f22b8412f871f296e0df40668294860b00f401782f1a626098c004803d01da3384174802f132e16248288519143a187c2f285bd0c360fb41ab42e9805e002401e922319c1098e01e86a08417276428b89cc83db17a475040ed801200f48b140a38c16358a01ec20f0d3600f405181ed03e6098c004869d0962487c07641f38d3a0254031805f09c645948df403d8d36098c2c48009014607b434e809301160bb425887950fda00f2076c0950a7e162400b83c30116013c17481f301da082c67983b110dd098e051869d075d07b6107869d03da028c04a80090b120b540fd869b0a86024c045806300ba0184258952505da0bc43f68447059a33ac2818e9e83db028c00487f281471a74051418394860d3445d40a3841e1a6c0c180a3001207b41828b110a3a46ac5808073167a2c443878263149e48641d884672111098e0fa826316750c1600488f9139626f403989c90e1e0ec425d89d483db0c1433d80090b1213a434681ed060a4b1c86143058306002421a4263960e48620c1c69b030507ee1f989ae8307145c28c80a30012060c58c91ab08f22bec58c870f162e15ac3059089290a42320c1c1830a364b1c3ee41ed86a2178a0c1c5170a361464004818303da098c1eb8363060a07ea1f9ca47069a22fa1ebc9a9060a26aa1c9c9a906c756f418ac34d117107b628b800903da26ac521834d2bf507b600495250a1e146433d84dd062a07b45228a47148216240528363149d0c56004851b04c6143c28c80a30cf616244d792bf1352029440141838cf600242c481830621098e1f988f28307145c28d8009062a060c0fd89aa830719ec2c4800901461374131818307fa0294a5f920b10050c561f983148623178c34642ad8cda1834572878f0c7a08f437541fba3c20d34afc41ed869a0f5a0b9c9ab0a2e26c20adc69b0bc5028e10782ad0726127434d803d8012162433d831f01460494271868d0bc600f417389bd1166272c0ad89c9252e144491989d10c0e182ca9c89d482b7145c94f84d508f23a6c3839588814716240ad868d0bc605cc01ec03d014505ce0b989b082b70b9c0f689b102b6028e58883a3268a2cf41d8851d059a028c58086070c1654e459d41ed82e600f628b8519074646ac9a28b1915f60b3401e81fb08f22c5c18881ec82e70b9c45985171396271494f84790a5a3a6c3078e9e82b716242f18a3518e23a841218c592236054c0ac815b19de34046cd8d5902e638aa24ec2ad0cf600242c484e90d1a1a6c2f1847b055a162433d84e90d1a002434d85e306a20e4c24e854105ce26c459e89f5163e2cac16685311d3d127615685890cf613a434680090d36178c1a883930a1e15041738e9d1d86343494d8a1088f73e34986435189d255f425484ab209e3e34905959127f10ab610782ac862b0ecc4d842ad8d360ab2178d1bd13c5025e1bb8096855b00241a882ad05e2549421a8479097257ea178c4350a2e26aa156c0092a4a162421a83510cf611ec24e84dd24e24b4434683a501be03f42f185911c2a3b6c1568f8d0ee61dac1788b9f1c62) (ReplayFast.packedGroup 6 0x46600489370232059e28f8b12823300f40048b2100fe1a0c06784e70d52210c5a085e107c20f347dc407f807a1a0c004913f00fe0b6c01e8d7f007a1a0c8b18009227e099490a811911ea510a08cc03d0d0632443d18fe70f561dec3d2877f019e002489f816706c643dc92d9163045e0c7c8529037036e046430986b50445059e03f803d0d06002489f82db007a1a0c0b3944319221eac3568d7f001244fc3419163273a340ca78921482cf01fc01e8009227e1a0c16d803d0d06002489f916302ce43dc27982f1039e088e2889528839f00f492d8d7f001244fc3418c910f463f9c3d586ad0ef61e943bf80cf00fe458c117831f242a1834852903724de18f41bb8525036e119c1658e5d267a04642b283950c26073c3a6935e82cf00f4004913f175a01fe01e8683081600f406784c1007a002489f80cf0d06549c3329163074e145428f952921ee0ef408d932b0826184c1ee8fb504460ddc90a85d1285100f6131807f019e00f434e916312ca4144925403d84c601fc06781670d3a00f42fa8de3143900f603f80cf02ce1a74182826305b600f423d847d09062d4c2248b1b1652119c2888b3509023df43378a5d0a4a4cf48ff80ed0e7112062ba89ea88f7033c0b3869d00fe0c14131844916360b6c01e85750cfe144459a88af29fd112608183bd27e100f644f82e70bce0cac01e416780fe059c067431593520c54520434da30604948ff87ad01da44bc2dc955a84c70d34182918300fe033c34e893f04c601fc06783050d3a24fc8ff83bd04150f5e270812512de0f5a223c125125d0d3603f80cf060a059c34e893f0d3e098c49f85e72b42082a0b3c69d22c501fe1828265069a033c182807f02ce106619f84e1125a2b3420c44219dda2f840cf4419824a138400f83fdaab60e5c2cd43a9867e2f6a0b3c0cf060a1a7403f868102ce510c1b2cde309b625fca56416796a62d3430689fd06c62c6c28f95270a222cd495486b526aa2b84a0d862b16a2059c2b8825f06ca294c1878e9086c7136c958407f869a0c1413283fd06c6033c182869d16a61a745a6869d16521a7403f8ebe86b31c5c8bb850680ff1a742a48419039a0fb40c48133045e0c7c58d8359079a1c9430686ed0a2201fc59a83a91cbd106658d83ff8a3e24fa1fec0cf060a1a741b18b2916a62c6c5a6860d0a222cd427983cd11de0ff41f6d177196e0fb21fecfbb075318ac1bfc57709010d8e067869f060a0994067869d060a0d8c27392b10bea2c2c290893e86c7033c34e8b4d060a2d4c3068b290cde0d8c5d68b0b0a2611d49ce8b3524ee2fec3c7852506ee1de499e94910256518a1b1cb4d16a619bca9385150a422cd4a21829516a247441c987770a4a1dfc9518506869b1a7c06743058012033c12ec69d168d038e27980e30222097214ac57711b90976603862b1af10466a6a899d023245ac7f942238d0a1eac35685b0823352a44ce825d06fd033e067822302323382111c119052a033c59e8009166e0b6c8d5811906c600240678b37052a2cf416d85db12e2568490b40cf8446033c1b1811922c60d349854223819e088c182811905b60ff490b85db0602165c2bb857923060fe4093867511b60ea486143fd819e088c182811905b607d490b83f98bb60f421f9c5771f91088e06783630a2e088a0fcc5111659033e1b1830503f20fcc8c186650d0a1eac3d1877b1fce1d5c984861121f20f342968377019e31a21f9c1f906c600241a7c9b3069e292a0fcc305023207e416d91ab02320c140fc83630bb60a8cad084f5256107e6004958b060a07e41b18009227e146c28c89370c622c0a0fcc0092b160024156800906c60c141f9913f0a3624dc95f81f887e70d8c33286850f461d5c0048b411642419459643eda5b610ca1c9c66f07d90d8e08c839306c60b6c86b43f1ab3210da1f6d1e7273e47421ebcacd075f043c2c543a99b6a5664992841886fb13dc1be4393852a04645a9438d87c63eda1bec1d701c604440408d5086d31744971436382320d6e0048b4686af30ac6cc431199221e943bf872d06210d3623d86e286233f9430585250be10c1608c86a08447002489f822316250bc62e8857526824e0a14ac1190c6e1a82147c28f1e0506b62bb8c168233046494a8119035a1a6c56e41ad823206b433d800909d21a6c1788b44823304640d68009052a2cdc9e28305162205cc5248b39268a46ac1d181f10cda1834947878d0f1e1e2c38e87430ef23f9c81b852507ca35bc56b8b1f29820f34a4884a304760fc2182c009060a2cda14ac295023206b418285170c6e0b9c0b9934514860b340f8831109c63a72188d3c506b50c160d6867b09d20bc625483bb1dbe2a6214ac637023206b4004850f165a582c33d84e906a20c4208cc1ad0d36046492e85dd278a0a5473c8b3d16722c7c30683cd1f820cac3154295835a04642ee8fcb278a497434d8add0a2e0d6a08cc009166e06b408c92610dc61a6c00492b70a2e35bc5db8bb30a4a126208cc009035a0a5459b869b0012145c5ca8bb70cde14b408c8479023f49dc5d941198bae497c10d8119023d0a560048b37035a07ee07980090a3613a434d8295095207ec96392db0c5625ec4b08979100e413214ac50f09d221342a08bc717c6479489883cd25b63eda0fdc4e909564b1c1c68068835b00240d695150d36))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4725807f005e00ec49282b51632147c2098081127901f603b803d00fe01a4725802f0fae00ec49286850f561dec02382b500fa2c5428f84130446020636382d7186501f60588080808f01dc01e8069005e00ec492807f1c96011c2bb932b0772007c06f80070d5500be03f869d00d2392c067802f16521a74603862b0d3a2d341e6807d0226166a03ec75900fa0442089c75925b60f34088cebb14a62d4458d830f0ae2124c0de402f819e01dc03f869d007a01a47258047265615dc08891a91ed600bc1df41118aee0ee400f80df000e1ac206fc1cd28fd033e03b803d00fe1a7403484e7036e033c25483bb060a3b7c9b8827126a634b422d889c819f011c182408183922c5a03fc6a100d2392c03b867b0bba424ca9085971f964ebc34692df0af2159c1d28e7907a204849b983772716080401e807f01022f3c28b8b98810319bc06780810ea23f9c87c91cd0d29033e3378baf075a2ef446b90f9273e16aa040c493094a583c06f8ac7100501fe1bb938b040201fc591866d299101fe1bb938b0402048404087b90f761d4c3bc82af0cde18ac03f8ecb0b4a145c24984a506262a0a040c66f21f23e5c36e8bf480ff19bc31583ad0d2a3f047658dd90f721eec25a87970ef20c3c2d28a6680d301a403f800916261474581406980d201dc03f9353001231da034c07f00122d640048b4500fe00f403b80cf090e31ec034800916422cdc3e180810cfe086c61f80090cde14b452e85191701033e004807f1291020659085e116820f347d991770e2e141c7e98527165901a603f807709d24b1c0048069090e2d142a091310f863f3203fc08100ee00f403f81cd0e1203d403982d100121a745909353168a033c337867f04363b6c2e5860701c61a1483b87ab06ee1ab487d863b0606119c53d40e380120972040c0090102059c49b40cf80122d145a08b2100122d1c58980b18926025a040c07700fe29a401e807700fe139cabf82130606210c34e85e105c6094c69682b30296196c19b81ef04e20e1a03fc009168a00f403f8cbd00122c840048b3700fe01dc96381990a5a19bc00484790a2e047a03fc6a10012249c33d803d00ee13a4abf8303042612ac19c84a918a20a6c14f9111085e4a24283852500fe0024590407f8cf60ce41bb80f300121ec434b87bb0eb60cf408984bf03f60f345f6407780ee00f403f8e4b0d3a020401d80b1011a360ca218b290eb2183423a863b09221e3c29285310ef22cd48e8933d16a2011c51740b1810201dc052c69d0815020603b807f0d3a00f4725808d1b0602041f686c7059618345d684f3014a18ac7dd83cd16521e6c30940a597de158c5c1408180ee01fc34e803d010204442798e4b011a360c30680a501c618ac30980b11af234ac52240a59c9615dc00386b12a52144487b408180ee1a746c18e4b011a0ef435285732656197c32d808106ee3e5c85287bb165204fc5a8408da42a2d32040d03b067501fe03b80090d3a544a03bc6a1007a020403b867b0bba424c03f8c2d0b2e1a341718579298613bc98a9373094e0e1a040c0092a26002404082ad166d0206004803d00ee2cdc03982d10cf60234040958a811b0024590867b0436175c1348f0d2ada2cb2040c009014901de067808d007a00ec0eb848700ee13d414380811cd101de2438e4b0cf617748499521185a165c315918b0af20b7403b801f10ce367c53195810a8225f2067c08d00fe13d4958855506f901fe33d85dd21261a341de84ee807b0024067803d0d0601fc08c84e1024a05ac1a7803b069a4ac4566844705b60eba0b5c0cf023201fc270896504c605ac0e693b3270246fc21093f282d7098c0b5803c84c7033c08c807f067e4c34225896509c200f43418009159a073c20b891c839f24b41d44119819e1a7c01e81190936283c984866900fe033c34287ab0d5a073c8c284750a3a18fc82a82cd0bea148447941cf807a0464004834f00fe033c0e783812612415450786690d061a143d18fe70f561ab43d2877f0e5a126c004834f0a22441c32c8f7d0c163f9436e928f0a4a0ddc4cd85f11cba26920e7c03d0232283c98486690d061a1424d8009069e01fc49290550a02098c2ba81cf0c0e182c60b8f7c839f1eac356928f07f50466067869f023200f4151803d019e01fc08c82650702324417881cf08260dfc1888a4f0f561dec3d2877f0fae45241bb8e5d08f62c9c8e88a8c88f728e452694a913c50c4601e811905e201fc13280cf0702073c209837f19221e8c7f387ab0d5a1dec3eb8311164e2d2c8e88b4e862307341889037214a18348ef852506ee18f4233933d0aca0b2c457801f042645a2188c9f916923ed418883771cba2b6a209c51116661254597809716390e0622485f484cb00f4132816a860b139c4b695ac84cb046403f803d019e0bc40db81cf04c732443d5877b0a3e1aac14a893d044724e456181c91275073e58c8b15161a2b4c32a8096836f139c958411980fe033c0048b45023206dc58185f50a1506de01e81b700122c8458984930a22025c5a0867f04362cb40e78301235e0ddc1c08b871e91073e5968b210cd21a143d586ad13ee073c5258ad906222d0a0e7c8ad0fa2181c31d846718522cb204bc6690d0a1e8c3ab87ab0ef60f34852860d097a025c2d441b780fe4d4c0674119801224dc08c85211605) (ReplayFast.packedGroup 6 0x212c026812500fa086c93c91cb2252475a03ec02f0026005c00a8e09024a00bc04a809301162784351403d805e00f434e804d0012212c00b836900ef011c01e8077005e1a74432806300ba1f5c41d88350d0a1eac3a2851d105a344c21c8467074a0fbc4284077805e002442582d510d632d4482404d9002219201ec03d005e108c423403d805e00f44358869005d011e107802f10e21a74943921f218500f60178009109500d67358e750c72390a017c20f006a011c34e802f007a01f4004804d00ee020406e815712d20734039819f01be02348fc87d3003e1574ac494d9030d01de0178035008e1a74004804d007a01f416d81cd0bce01dc03f815701b901f601a869f005e00d434e807d0012013404b87ac814b09c44b34097805e00d434e807d1c8e002401a869d005e013404080dd0a3a2874046c575077248a2040c009006a011c34e802f009a15d4182801d245101f60048035008e1a74017804d07ae01f434f803480fb00bc01a869d00fa0374064808d0162124c04b83fe80fb002401a80470d3a00bc026869f00ef179c91c8f78809b0d3c5a34047805e458c34e803580fa00d49c7802f009a011c340868d09c610d403b8034809b011c03e869b0d0200f401785cf009a138c09294bf01024ca41fe8ede80ef01f41748182809b01f401a804705d200bc175404780fa011c3d6804d00fa011c2e686a0809b01f49e2804780fa00d49c780a500fa00bc34d804d00ee011c15d82ed15260e0c9054047807a01f402380a50cf61a3427495e9006901de026807d008e19ec9d78338809b00f4017869b0439011e03e8035005e0334052867b005e01dc01e807d006a011c8fc932727164bca023c593008e0aec4a540478d8e0a6c1608387060209c4023804c80ef01f401a802f00ee033616d85e680ef00f403e802f00ee01f434d867b014a00f401a802f043a28f4860833906061a2c6ee867b0d36087419c8303258e3c9c06693bd091a3ddc9739043074503360148172814b01f401791630cf602942ba908f24f6033427740a5805e10d48b1867b00fa02943468519062a2adc27740a5805e458c34d867b007a01f401a82eb03a647f41dd821d1dbe546203fd47f07a101f601a802f00120d3c59b9515168e4b1cac54035805e01fc34d803500f9011e1dd8046811b4c245944035806a01fc34d802f19c2089c492916281031a0418192390b9e023203fc03d00fe0c0c052867f044202044b340a580fe0c0c01e8035247200bc2f3867b011b087491a8081867209c4135407f806a029433f8081005e0234092807f24f633840678487261a2874070890d0b15033e33f927b069901fe046808109c601fc26f8035007625da03fc035014a00bc046808109c6338403f801b22fa384c28780ce81c329f406ed0551635033e8838b34811b00bc01a80a50cfe033c93d808d00f9033e0468035014a4f14276408d806a023404040c98c222d32052c0a50d4102c65078b52814b020401a808d128200bc01a80810cf6029499180479dbe011a052c3b901da011a046c6a109d24b1425483bb25fd0206017846e80ff15d476f923080fb199c4bb4077a3f2261a034c74912e9011e00f812127164c9c19d4035805e002401a834f237500d60178009069e0d6c004802f0cf600d4a8a804706a2249a023c009109900d6a8a85e30d1a13a4493402f808e1a7c023869b005e0b6c03b402f806a00f402382df005e01dc725934f1216176c01d82a10af2502c1fc825b00d101de0048b37055a0024023869b006a00f4017951328462d0483587a31fce049434086e3162607e45b98d690a4a4ea45a14035808e1a6c03b82db006901de01e804705be00bc01a8e4b269e242c2ed82a10af215eca05825b003e01a6328901d08c6235201ac035008f00bc01e804700fe01a40408e4b00fa00ec6bf921500ee47bc0ff861281030204034c03d008e01fc017869d00d201f40468d8280fb392c2708125039a3ba403e8596811b011c017869d011a510c0348e4b06c9023601780470d3a00f40348e4b00fe023430680770d8e47bc5a882cb04b218f4867899c80ff011c017807f014a392c20c83a6814b01fc040c02f008e002489f8b4509c2112c5a0860d29763b4203fc02f008e01a4725841900fe0294023407f80d2392c01780470d3a0d8c03f84e1159a073a03fc20b2a4d01a60718047805e01a4023925d0d4101de2bb95b12655011e0178069008e1a8434085dd2126165c346857909ba0efa023c6a1007a00bc03486d70bba011c1e89341024e07d483d958103b636d45c1895480d301a403b407da766092c124829b225e475c12b836680ef002458180090a322cda034c6a1005e011c004960a80b71b5c0a240478d021374968925f159a1b8c1aa8217021100be017869f008e00f401782df0d360c7c02d890b0bb6465c9bc82a100761b5c363824f12b2502c1fc83bd09da194406483311eae07640068dd51cde3d3408b405b808e00bc34d803d001244fc59b85170a32146c5898b03191224da023c02f0d3e00f401782df0d36011c9a785db232e4de432f85790af6093c7a7801f06624dcc1b580dd26264bfc0704047805e00d634d835a805f08bc01e828900d2392c01787d7008e1a143d287ab0f461dfc3bd86ad1fce01dc03e8b2516461824a6a805b006a110a03bc03d00ee)) (q (ReplayFast.packedGroup 6 0x99c974823c844b09441138027057e08f41288227004e0afc9748229044a446c14d8e8d131908a615f84ce844b094411382bf044a08a4047809b0d36406409285b90d3a0a6c24780cd1e3d094652b8027057e088c13392e9049e08f6982829b1319009e0138a57047a093e9fa8fea847b0afc0138a570446099c127823d01ba295c754825125a6222c6e14251a33e3aa40e292d2849f0afc52b822304ce037479d92d3233e234201ec1c51b85009e11380270079089e15c869b26321adc173403d857e093c128823d1eae1ccc7a382530ba6049488d869d05423a347fe8f5107ce00f41138d13086e0e64aff80cc84a30afc762910d1d8e0944129c22b011e013a128ce9d1d8a174c88d82a119fe3ff4760863913f5093e639823d18a9009e020824304823a7478d82b91d8a16e40138f1e844f089c64682411d65089e759823d1f463d0c78d85d32785088e8158384844348a46f2421b9dee3f5c2d08fb2842f183430589da8423023c15e89e6841f1e745d28714841717e47f841ff89f2106a0dfc0ad037d079e7908564837303440a587850022043200dc01b03fe079c18f800b0d364c4a00dd1ab00360a240ff8281098a2bac0f382f72356006c14481ff050249640dc805a83ff4ff400d8289235607fc07183a283ff0e8c0f393fd098a072e204837b0396181c23586010a4a096482d910f27d9079e0048a5880b7097c3058361294a1cc432987c10db9006e9fe801b00b64c4a00dc01b0a2e016c00491a30022233200dc05b268a46ac0049313001649b41ae86a12bfe007400d85f680b7016c9a240e38c9a0a0202dc3a30d3646ac02d93fd01c61a6c1d191ab27fa016c03981510e1e47bc3638f7700ea0adc6e8801d20fa0f0c83640e382f6418ca4c405b80b6038c5af41b986f6131202dc05b2355038e8d580e300b701cc0dc81e70c1e016c215850683cf054412241b9a356487c6da8c110d8d038e071820f055e0024008843f16b6079c5ac820b0526149423c850716ae06e20f3c5dd25bd038e2eb8e4b0cee083c00480112356079c0ff8f4f042216042bf94d3011e026c071854524c2076c5c1919a81c7141c40180e28423170c2e384611ced07fe8d583e504b246ac29281ff087e2d645af83d5156107fe0bd81fe83cf487c2eb8677041e00248d581e702f60dcc10b8185110630442868d2f22f5079e2eb820f001200448d58211267a086ca12830b0a0e079c8f780e2843746ac004820f0422487c33b8661267a3b6a108c211245e487c33b86610afe085c0bc801e842f4a4c2868d2f08023042108d21f0cee004432f8211061605e48588d3f1101084632f85d70cee079c2e1802f07a630442a2825124c2428a107c0092356548490f820f0cee175c2be84590422149410b94750bfe2d7c55886070ce21a4c3de86ad2901085e008826f04ea09cc330830b01b638448588ef121a9084690f91ab0422086a107c0112356083c10b821b8b820a6a10bd21f0423141c2078c10841f46ac292820b00e610246ad855f0b060f0a105cb5916be2ac452a8b5b0ce20bcc2b493e9206e1ee43b587970b9212842138afa83ff1b1c36b90c91ba1072e338837b0d2a1ee4396845321e5068606488c882a347bc0d087092932034c02f8151072a072a0a8c6c7056e0684a4c870901a607fc0a8817b28ad08060048ffe83ff02340d087092932034c02f865b23de1b1c1e8859b056e1a1c1dc81ff0402100460885e724524a2c52b4201a3ba369c28341ffa3de0684a4c805f0e12034c32d81cb8b360ee4408801e82a30544a0a8bf9003d05461dc81508343068404681cb0d4106860d0941500e6158c3228d4f04de0d7a0e5c1a1011a548483141a18402072c108820f03fe01cc0d0843723de1b1c1708dd120c61004418886702ee29ea0ffc2010422083c68980f507a207fc10081cb00e6084410784371a2603d48f786c71ba210040e6820b001249b4287817084230404809420f8402083c10b82110bb2418a108c201039a086c91c821107a1086ea18864f10b9084610080730421085e03985dd1a3a48e41e882119eee03d48a6420f801208040e682db10ba2eb487a4201811a080400890628403080434e808084170f442ee90628403533436341ff8bb20b6a0fdd339053507e64218ed683eb09c413e800e83e709b414e41f1855609d432f8fc883a709d41f941cf8012370a0e4c42b0df2461c9e58de0837b18ac16386c31f9106ee00880dc833300248d14183801222920b5c00915d22ca20b3c21103ce481a0abc81d0e15051627c8540827f18343388fe70ec63e5c1928598824f041496241258cee49ea090c4e31225047e2bb861d04ea4cac3c494752825046626e8679022f49c425583bb02273604a65411180120e12076c0090f4d038e20a845d2c09038634d80df8012295a06ec0091155033e0998050819b13c440c8a4b03e227da064c93d03762cf2058c60b1f1d025e1408282811b1a6c16d40818012408203fcbe90796326203ec0091579001e00388dc80ef392c2bb9475182e1024003826f036a477203ac09b22750136a6681a2808f4efc0d1403d807a11cc23a8a22807b0d2c500402f88c6455a004c02f008e00f400489290d1d0026017803d0012212c17c873700ed00f6023803d00fa00bc0f9804d0896005c009801500e901f6017800903e6) (q (ReplayFast.packedGroup 6 0x2426d92b1032603f4005889c80bb1a7c07e810528962054a5684db00ba523c2158061036240f40f3406180ba018c26d8105108603f4a258815295a0024030867d0afa275c1b190b1204a3fb41854061a95a041402e842b00c6136c07e944b102a002436781e7021606ec45b95dc80bb041440a84db01fa0024030805d00e202ac29d809d01ca470c535810b8cbe196c2c28fa7069a0cf2072c00901fa0414a25881500c202aca5084db1086017497e81f90a7601c404e800b25a61b44072957d0375039633e8815216249f408c8c1120720842055c105295a10c426d884301fa512c40a80090aca079c16984d506ca4e9c80d867d083e061448f83a10215018600480fd020a512c40a94ad09b610dc2ab80e500c23c5c055800a80c3041421b80fd28962054a5684db0012039478b909d015609cc03080930792014a139c10510860024151835b070a4b4c368867d056502ae1b580ab00a6180c13982a2820b0d3c0dd810501c60da428c82c486d751ec32f87fa86d30d3c0dd810501c652b4915802d0a2605c21b2c4d3195613521a7d48903750b8e0c182e3151103f682880fd03750466004867d2462563418540fda4e2414496880090cf21374a65839701fa41741b2869d250e0d3c1ad8c5123de451c9e2811886cb4144004805f266a0d9407e819706c2137433c927109ae0e5c159801e86cb4b441b043638b0a22da1b0d05103750d760168537179245ec0f3430f849a0c3a1adc01f1db24fda1aac397099212a21a8c06317810d3e00f928702110d362c180ff015616fc814869f0a8508d611a8280869719f45ee433f811e447a19ed4cb1b22360219dd2db09590ce662f92db17d10a9619282a4866f3ec47e885a11de90cd61f083e3003a0e72198cc31195212dc649409580220bb2017c0951db600ba190c8c9068e2ab211dc321046e08ec61243219846090c6ce4315a52e26420fdc57703f60fca0bbc177159605bc4a690990bfd0c4e1688f9686230024a99430fa7be00a444b4305879a3ec208cd27112fe046217cc69d1b2d06fe0d481be81f7002486e403d801200f2009c01301f50bde0048b5c85e350b431a42ed80125552175c00927690ba60048fa885c700247ba42e1801240ca16ec00924090b6e00491a685b3189ca3342d7802226b20b8c00902e108e603088f0815715f4055400584720012168c5690c1a1ee43dd87bd0ed61de435685c910160f9c31d4045808a014463342c5801249b215ac9b100124f1c55241f385b207ca03ac07527a10ace628829e855f12a400d42ada40a43741a38a3084f715cc01d425b84b6124452786070afa11642b08e0b07b909863068fe9253218ea01fc60b007d05f66ad84af01a6186a071c0092a35019615e80650d3612bc130869f243e019413d817d01c60abca384261820a06ea032d02b01c205f434f921f057a0edc1de8b6f056a3b6407180111f320abc03292c104c1019634f921f057a0edc1de8b6f00220abc0be80e31db20e9434d82ad0c9610dca9f8065011e0024005920704b245c43fb92bd0fa90ab615e869f243e0edc1de8b6f00220abc0be80e3056a007c34d82b32b3209dc90d82ac856705f434f80e32a7e37b415942bd8d3e006a15ac019157d0abe34f817d089e487c20082af0a890ace24291c1086d0abe204840520463b6461b86810db50ab600590d68557176406f42a58d7a26644c581f713450a8e421801e853b577408d417da05605f416f80e082fb0a6c14e869f243e14340be827104da007cacc9321076e006a14ec40100c60e3c14e840500c60a1e143829a853b0a7420284010a0a018c00c8309158a0dd439e838f28190a7666285070802101414e838f12ba0dac14d429d96c6113c17d840523020dd4143c271003d0a0e7258009247909be0048aae84d704cc0dd426984a200247d4825114920944460801104ae094496c425784a2002412b8aa484cb18349d14263801228c212fc009153d095e12880090a32146c00d8257121e002454e825da5da0ef443588ea84af06ec12e82510036095c287851900122a745518aa10a5a19bc12f869b155a11e412d849106422aaa12fcaa115520f3419a869b155909760048aa684b711e452e425789ba5392129c0091151094634e81bb83760202112c0091815051e5e98c1681a7034c0cb8108827b0f344b140dd82b61792054d02b044a009c09e92e91dba094c6408147212202a43578f3b01ba09420a3d02b027a4ba411282531902393c0a382510202225a129c13d044a009c8b986f7019e22540808251827a23cc44b8105146d00f6341803c815302a41529091004636e46098e02848303dc3e540dd8202037411ec69d299904f6013813d047a318c1208e7e847b08cc11d8c54827b457c112802722e61bdc822823d1c66368c09e88a902020414afa423d846e08cc74e4225870a40ac1124229955a18345544217842e2772112c225044f1e9c027422587120aec160829b070a0e2416082bb004e20a4112822721ba024c16487a7131a3a348638079039a2a5c7058280844f0e2415d82c10536037c1c48027057620a486e82c1059258347d7869d070a1e9c140898d218e3a32112c02707120aec41482c905822684338899b0032037c1bb869d0d3626c47d79033136e11e47444027804e0b141c4402784a2089c01382bf044a) (ReplayFast.packedGroup 6 0x1bda06cc087007a036407e92ad159e035c085c03d255a2b3c34e822f01b60024190803d068e2304a4b847918a503f6020808701b203f4345816281fb021c01e80d901a603f40af84e909d6467c2c740fd82b21bda06cc0db007a0d241a3822f1196037c080815d22361b8206bc087007a08ec194832701f9021e0438009025203640a680d7001208bc05440fd98ba090c76740d9863a035e11780d301fa292404380090a2e290c098803d0692034c5298a4901b6294423c822f00124b448b98029292e314a043c0d701b20dc401e834701a6034418d88a3024608bc07e8a492086150453680871ffa43bc0a98a7324fd03f634e80de808300f402083250466036c1178a35293e3ab415d8d20808303f40208cfc81fb00f41a380d3045e002463380fd1146037c95d869d148a29242968eff020a055c0a98efa820b06142a240fd807a002407e810518ce00f41a4800922e64cd4393905725760e149698ee0820b319c01e8349068e08bc0048deb020a43bc8b98e3520ae357c1c2818b1dc23c24969837902a604543464105807a002407ec22302ad036e34d80db057a00f41a48347199a232a06dc03d01a60d24882403d81b61a7401e822f01bd00f611780fd037609bc8cf888b007903f634e80db81b603f411780df111609ba07ec22f01b6073c06a826e81b7002455280fd01b60024085825300e2145c12f851b041a243a06dc0db0209042e0048aa4820b00240938a3081fb00244ff40d381a6036e06d8341001208bc16e8517062213a4827861681b70c34117869d0569034e11782da8157042c8c7408982b64aea022c203063e3cfc0224085851a0a4474340838c561d7c16481d315e101666a6855301a6142202bc27503f50006000800900ae204c3ff834900221fc202bc00100120d14409404d802201c2000c001009a146c3ed4055a7f21a92026c8630d3a211201ad35303750006431869d009a00041408845006a20f43268118806b143c42240018012000402b881f108a204c1bd90f30e621f04287905b107a1494283400180ae00042928009103e204c879910f2a09000640f80350002002402c838510260dec7884035806a066c02a8211032e00040ca805900120e1471b8d61070a01640a187c909c63c3a02ac00100aa016401a811119f100d601a8009102500d61bd881e8003066c02680550db2082c1e7800101fa05e4a0d86790cf619dc0989177109e00d408280830d2233c42d08d108107346c6948cc9096e074201ac04d012e023c0cb9465095e006a000c19b009a082c36c85fb000208dc422803501064cfc42786cf102d020e2fd868727b2023c13c94650cc2036c0558118806b000411b869b108a015469a847910b50006026819b000200d4041869b08a2021433b882327b102162fd83cf0416121c60b81870e76198433c869122ee051a041c69b006a00042fd804d108a020c99b81eb0cc219e433b812103c5020e1e780550106021442d86390d16342a042c055010607e4684408380aa1a4468a4035800217ec026820b0336065c0ca81930d36211461a8085010600d40ca819725ce057c9c08c17030d00d6271868b0069020e0ca86d901121a2c0418035806a078a044ce6903f24a02042c5fb04161a6c61a86d90a9a02140f18089278205046b98dd3026a1f220a0c68b0d125154090c60d109d0226044868b0d125154362821b109d02260af80090e4d02162a6808509c604841c28e44810b15340418d730f9205040448ca281071a2c04486630f6e0954427860d137100062fd804d04161b640cd818900020214422821104b6065c0ca81930d3630d4114854d1aea3d4c7e884e30112329c041814308d908a6114885a84b7066c1088679009a21142fd820b00aa08dc69b854d1a7633942719365270908de0cd804d08a217ec105869b091e121c0478c171e0108a601a868b1ce1078e296887c833701340f1820b009a078c0cd8097050a026c00e8c1c8423211429688388337078c026805700aa17ec0cd8cdb1c46064c70d869b186a37e40fcc63910b5066e0f1804d0db207e40cd82b7018a50f20cdc18900ae01541088193199e334c665819b19b20004042805700aa526c60682370f5d064e228819284231a6c5c241f983f2015c00483851026207c1bd8e0083f3078c2fd869b108a216c23b882b0a56305c41e41e380ae01646f7868b1be1064e21680b90911051e02a8d191a2232fc25b887b0a5621da026c14700364b1c150804d020e01c43e44147908a01cc08cc5191055042e39881e2820b33dc69e85a11a4d03f6891907081cb09d489e8c6e81ab006c00481c5041a00240e286830376414400582c502d649a4303851905d6143c0b8921f028d02ae1a8843280e309ac34d80fd01aa02ac1a18a5100e209ac0048133020a292c28b8a4308f219c40728a4d24be19dc2eb84dd148a14b412d41059c9629349268499148a1494295867910b2291a07ec0d501560d0cadd40e58c1a04fc1fb40d581560d0c381826a815704cc055826b04c6095c00482dd0bae2aa2055c26b0d3a0024552813304ae09ac03885df0bba167c0048aad154e08a423c924d1a462a84a5e801a80e3002409982ac80c30f04607840927f1017607e84db295a205402e92b107761a7c030857700e20cbc06a80f924621e7c5044071a82a1c0400f406180ba)))) (q (q (ReplayFast.packedGroup 6 0x2c20b2c9810a362fd208dc46b0089002e004800a81eb100c310847f08c9016602c84a88143141c02240818a120112030c11b02fa01845ba407d93be3f0a006c30d010200349a98198801b0c34006849f00fa06242ae824480fb003405082db061a020465a81cd00fa5264530807302f603d423e83231822255a07ac1b122dd01f6186869f044a2d1c07183b500fa038c24f83c508ea3e7203ec0a1001a0b6c1868b4701c60ed434f8225001202042338da900fa25cc24f80f509160f140c2845508ae3e8207accb5039a3ffc8b083d90aae42f2050c30d01024d4c0cc8009155e00249698ae1061a19c45a383b10d3e08941998b51001f144428e80450396038a006c0a1061a02045a3800d09ce003c0cc851d0a22038c3268044801b0c3416d800901ea07345d38cb5034606740af81650e4e01249c0800f02ee05bc5da81f50e2200340b440f58206066407a80450a3a003c32680e281eb040c288819881430c340408cb5039a00245a3869f25a60e14112818126a606640bc80f503060284288804483070c340048081168e1a7c112818126a606641c292d31592060a050c1990a6e00b42b286c10142062628e80e2814300b429b869f04d62d1c20e86b5080a120c215950f0da2007c1d881b90cfa31446878c79043202847514179839a1b84a39819d02be05e49bf81308307127c1868b47076214747b183330a22038c1e1804505522d420c0c00925a60c3427384e103322b2428e83b101c60ccc2888aaf008a2b840e58b5080b3139c1d5805882d7073c00882e282430c04138923526ea0872074c9e901d2283206ad0ad0781025604a869d163e035445e80950a2e03f4274904f0a3624c204ac09502d5035601e82d700e100ee1c2812103a2365c76a8527102d002e00580d50076060406a86830306061e0db81ba8307035433286850f463f9c32c81870089060600d80d50aee09ea06ac18101aa07143418035030203540c181c500161a0c07e83b1007a06ec0e6851d19221e943b58753031219345c392e900222e3435a81d10f9e124c4f790d30949062634180e300220bda0c1c0450306061e28880fc8307060406a81c50d0600d20b6c4e702da55fa0c0c68311a6060a0b8cc491589013601e92e8808b06240c388bf02e21a2c0268195165e061c45f818b00122a8c02289ae82e306240c5869b1666065459781711656493458e86790d1a17740c0419583124f140c541878312061c34e8b2a830f061c28b80fc830f06240c5869b166600240c3905109d2479453b8103163a0ef49e2833b090e540c1828b2e831706240c5869d165611e4840418b832a062c5994195832a22fc0268180832b2cb40ca8b2f03020624079869d23e203f20cac18904c2064c6d481951639065e1689036832b0e9493880fc83270ec46d4418b8d3606220b0c2fb02c1061e0c58171830e1a740b8418b9656146c499418982e2061e0088181807a26ba0b6c585003209f40a09475030105a634f81cd09c2159423e89011c162b2ca5990e682c31b940dd415d802226ea0a9c61502a5056e600860b18050566306898482a71834602407580ea29220a1c60b0285051e0818ab482871e043dd91b71c4904760888c7d02390506183956a824758344c740fb807a03ea090d55716462ddc7c7411d8506037a070c00902220384725939882330e24559411580ca447422741118222347494585db0555044601d85db0bb200f44dd410b8a564fa2080c4eb003503f601e89ab0022066407bc69d003502c60d482a7037e1bbc05840018002083a065c0010195036e00090fc81b3000475840d780021ea2069c001023902c600086c8810f00043b340418592191c0da403d807a0d2406c80b101b601041638009010e223411782bf0446099c06994050536035a06cc087008208bc00493fe816300240208087111a08bc15f822304ce036c01e8347011e0b1c10f80d906423c24338831705fe02c495390951186427c07b83a51bba0ccc0b488c681ef1a2c30240b18b72501405888c681b3021c18b80db00120104043888d0d3a026c047848f043e024c11782232a9e036407b85b919160e7a07bd2a70d1616ea06cc0090082021c093822f057e088c133910b0a2e0be206bcb5325a62b844fe870d16a1034e0438041045e00241274087845e037c01e80d3068e228c04384e9008200241178026810f034c01e834914a61a74088407588f2297a020c0410012088c020822f0012089c069803d01b629441a48a530082002434e8a4908f206143d3848f18a5010601e8349068e034c11780750082228c52980d9010e411406b869d0222040c3cc40d981a6010401e834914a60d1c45184e909d60442043c03d01a601041a388a3010e058403a822f1ef5010603a822f01b2010411e82e501ad010604380f7008205847a5807481ef036403a822f208a035c07b81010d3a1e6207bc075045e411406b810b01b10106020868b01b308bc02080db0bd200f41a4822f068e232c03a80d91ef601d404380db045e035c0b082e70ffa040412040d9807a0d241a388cb289e01d602080db007a0d241a3822f01b203f446580df16a617a408a811901ae0b9c07b8b0b00ea07b208cc03d069224fc11780df068e232c004911b02b2415c9698dab02d9045601e80870ded0446069858e81fb0104043803d0d16) (q (ReplayFast.packedGroup 6 0xdcc32f911481c7004c140806d0282038c0cf819d231a3b6400f837502a603445d3873d254a011410f80b30bf642c426193de81c73bc40dd406d81c60112009c01300da056417d80de82b301b4009831701bf002c0d1401382b201b40b581690336004c05286a101be08d41b98e0f06e20964136865d0cbe011404083f522f6149490081d504361df40ca91fb0f7a19c435341698026029413a837301be1a82009c6a1002607b20acc0130d4101b603681510a2606da070c37505de0dca036c0e1286e029400686a10152156c0cf806d013a09b40be8375072a0c1c0228ddd0b3504560ac8980802701cc34d80df03e650dc4768235022a004cacc8a7a822b1a6c06f88ed022a50dc03981f307e1059e436804482b70edc243414f8d3606920a1c7a7030a123a09ec11d0586011400c817e824313e42a1411f89f241c2022c50d0089047620480448223103c02240e38822011206cc405008902a629c8044814b05ec02240a3802202a2020c1e5008102162c181c280ef029409040678d360472013c009004d005e00b823280cb00f437d40618462077a02ec67d2925016611094608083084c0b3403f80e2232201cd42d16c900b601e80d8804b17d40dd4007800e060c29080e3000e060c290803e800f06ec020819b005a01dc01280070416139c958816b0ad6017402282d528f234b49fd80391f1a0fd456486df0a12149434f80a3044901060168077041606ec273887900c100b603b8007041600b4102816d037500b6105869f00ee082c1138077005a08f40b5402d844a01dc0cd856b0416060c28a804505aa00940048ac9283200b41d2858d1db21db40a1403989ce55fa016c059095d009603b820b00ca0094003867d00ee082ca5684db102a083c48a82d5005a10442be90b11c7e10a2012c077041652b426d8007077a0eec107879f05aa274a003c0770416001c10782d50072205426d94ad26aa00b429b835d273638e434f80252a3e1b3c76c827d03ce05c402093908073001c01c81b680ab08dc02a8cfb0516341202ac085051d00e6003820b00721a7c033821b0a4205a49ce878f0e861de402a85670b360e944704055843604f4405403f8022044201cc20b0d3e009610d816b0ad2001c10780770416019c30693a30071001e03b820b00ca082c34f821b023e05ac0ad8007008a145410e8196800f056c03b821b023e05ac003802504160d640a7819b03f601541e6817903a60a4c1f3803e82b7047c0038077004a086c10581b103c614541e6804506b201540a7c87908d610242a883e880ab07ec3158054823f08f403b400780ee08f403b820b000e0196a258061808a017628a8182800f01dc10d816b004a082c003819b00ba0194113835903f618ac02a83cd03c605e40e7819703ee14949e786ca80bb011428a821d072605a2003c16b0436001c022851502d2011428a820b0a62065c0ad400780ee082c16a806516ea089c0308fa7000d0096012807704161a7c113822480ab17847e04025823e01dc105805500ba086c012816b0626065c1bb814f008a145410e414fa832257208fc20b00aa1a7c10d820f0cda019c306814f08ea4e74248878d0a4a1dac3bf85072a7a0fd40b591b1023e066a0a7c20b0d3e019c03b820f029e00e60b5821b0bc2065c292850726c61b3c27384db0071053e105869f1142038a033c1b10a4206d202ac055029e019c45080ef8306148407140678416083c10d807702d61784214856909ce136c1ac80390a4209940d84039843606d40dc80670c1a00e41308fc1074a03bc31290a2829f1a7c10540558416015402285150302053c0adc69f0361053e0228515043600940b582d10cd6053a02ac1cd04161a7c03b8009070a07e410d815b0336083490683f500a9056e0e58194829f00240ad407781fa147c0c14025841608f410185890c6e086c0dd8133048208bc0d68077033618ac2b8814f04320fb433685a30eee1de43bf878f133a34c4a43863d04b20fd423382cb086e3aec0128c97053643a2012c02527a60a2c0f081fc843315c401683f50cda473c698414f843615c4101820b078e08649aa802d0a6e3d64270950f07ea423423383eb0aca053c65642198432086a03bc077052906b630381ad03f509060dd823d0c6e179c19581fb0c6e179c10d820b040618ac120802d07da3f0410cc2190a3e04f2120c21b0c6e179c3678fc1079a3f7427082ec847b061c105423b9e6e37cc2818f3c83130bd41798188846f3a1c674828d1d2d05f61848bea81bf037c0aec03d02b9037e0be919701bd07b627c81ec82fb0b040048388822300f40be40e18222454c0704233803a0a72114c5190389089ea3c81ba801b0f94022400b801600320aec00b02b9087e00588ca827b002c09e421d8016558210dc00b16990866005874e80cf002c033421180162c6a107c00b1139083600586d08417002c86b420380161ac20fdc00b180d07e600592d283eb002c53c41ed801640420f1c00b17b1074e0058aee839f002c53a41cd80162b820e2c00b167d06fe0058b528373002c5b541b780162c2a0dac00b171d06c600589888347002c529419b80162d420cac00b155d062e00589fc8313002c54d4183801624fa0c0c00b125505f600589c282f3002c50b41698016258a0adc00b1241054e99e80448163054c0ad40ad815a) (ReplayFast.packedGroup 6 0x237a010c385004100be026927e805b4064003400f827609fa005c69d000f003c005802d040e00bc0078035000e03ba017c02d0016019c350402d82ba00b40db80078016003c1de8187001e000c9468006805b14840c185190016003c0dd83810589002e00581b7045200b4003400b800e002c007961f034500b601a800e8017002c036800f000602540e2802f031600b40b5800f21f213ec3dc402f838a01b40e6800f00060254039800903f202ac0dd82db04b2040c37082df1a5d005e16c80138006151408d400f800e00240098017061a066415e8017031207340fc802f061a06fc0ca818b00b6003c0cd402f802e00bc28e81b6805f054400582bd0d4100b600481f8804b143c08e401f8aee047408d91130586157c0f594ce802f05740d140038006001c1b08003a5a2007c33c84dd0012000ca6592712202000c01280fb09ba002433c80031a66137442180090cf2000ca65925f203d000e34e869b009603e4963801f0cf21374004800301e612c401690bd29ae00bc938801722ca3774a4782b2802f3b6c012867901e2433471f80170f9500b626e804b000603cc25880f9258e19e41ec802d2a8638fc938402d8cf2137401684d5003e012c00180f309620f6497f83db18a24594938948f053d00b626e801f004a012c00180f309620f6497f80f91db619e40048149099a53948068c511db20a6c1c2949700430134049400380960a2407c92c7004a007c33c84dd0012008400b94b9268e21740a4814b05460224a7281dd18a21b5c14f829b03d23994a058c1125aa10f44a686df008a00b4299945b00a6000c0188e191c06377c70e854d05f1000e001807d205a3f1a018c0310a0639b47ed8f871e5a3be40d580a7056232ea029cc391936140c6358c6500ca320a016c67909ba00246608705005a014c6498f1d1f763dbc7738e0d1f5617ac09b405387d632046568c630b423b52016cf7f066e3b52010c01f0112121c025828901f24b1c0998025003e19e426e8009045e08249388ddd220203548a393db01ca135c315814902961f2c029836d0d860d9c14b8c11087a0c6402c80211cb6070464940218042328c6408cad18c6311405781af0b4200b2010c3eb0042063473440599c3238341f58c3880a735043e5404ba58e007c33c84dd0012014c34d869d24c249c41d2804b00ba44041e0922b1982135c1cd8525029609340de85fd00b1017602584dd004a19e402992610d3a1a6c07c92c7002e21749a382a3029607a4126404b80a649c41d284dd0cf2498434e869b258e009407c801f00120b2c9cb8bd125aa012c02e80170546509c6288cc11f5e2534a1f843707ea017c03191511279018e031860b23660452031c63d1a8e1e343b585c902c9017ea2080b11f15017602992610cf21a6c0259271074a1a74963801f001244041e0922b19820e6c2fe852500b32df44a4917f21a22462029c05309ba539434e803d004a007c07c92c70cf2137400492710d36017c1d285e3137243a40a5804f0b5e017426a808b011e02443d383c125fe016471f852502423144974813d00c6268406687f50e5d017e34e803d004a007c963867909ba0024938869b074a178c4dc805f09aa13440a4835507b6516c44985b7011a314418385ff070a21b49748c1d010208ec18a927f0a56502c65c806280bf137400f8025258e1a6c2f192710d3a03e433c800900be00bca15812100f24b0403d842f10920c1c0b3402f81363794017407989ba535c0a48525007a0094963869b137249c41d2869d003e03e433c80092856048476d92c1010a38fc0ad8399018e459404e836d14d601e2042c3a5228e0c2c09e8c5100f33a34031c993131643444ca405f89ba007c01e8025258e1a6c4dc85e30d3a49c400484cd08be0e5c2db816328563b64212814f21e20e1c97482b508f23ce468a8ea705222242029c69b05cd009601284dd001219e409392d1299649c41cb8112804b49c426e80090cf2049c96894cb07b60d2c07f96212c46017c031805309aa1a748b2401f804a007c33c84dd0012045a012c4dd0249007e9e292c72a6219e49389489077603e400f84dd00f2002493883bb024e4b1ca448679268e53942c98661011a49743f5814b02921a6ca9882e700f600940148084812749fc15a408da91203e400495db0616024c08c4085802a152c97e92e919ad01e693883bb258e19e426e805f2bb6152caa14025a4ba4b1c01e88f2803f3474104801e802701e400985110421004e0368013011a1a84012806d011a1a8422481ba80db029403680850422144403c4085814a1a840099437050202140688647015230ac1ab801922850346705914304723052042c0a50d4201e40098281028a03441f680f5014a01e40fa81450d42004ca1b8281010a00642c2814104fa00e40bb921b05e21904037814701d5021600980a50502034404294372285034605286a1002650dc140934b27ca09f4203914280db006c009828103da21a403640a582c2037a036c0a500da0504aa49290815330ac8a1823902ee050203cc0a5286e038c03c806d0282004c04080450aa6156c08e819f033a4e0400f80d1174e4f7c10f4079808a038c05480130102156c0cf811106ea038476c808f01b201e2088cf412092036439e8ed6815302a404040e380260a040a980e3022201120a9d39506ea))) (q (ReplayFast.packedGroup 6 0xf7407a8019025612a405980bd011e15143d3800d014200bcabd80130d8e025c01c88e700aa27ba01cd55724fe3a14509402f81560cac5f2400f800e003c255802f020601440559238805f12ac00380b3017e003c9a8800b00ba4f74024809300ea00f403282e08053023c54980e5005e0162010c06908e611e44a7400f8122007400380bf0952461c059843703fe002c00183dd0042003c2554021802a00640b780911d26023c01680a90c663f2406a803903ca04c401d400f8952005400c8091003a001c05f9187016610dc0ff816f011e003c76c827d008216b47e4400f8952001c05f80150032024400e9187016610dc0ff816f0046002c0018e9300ba003a00fc071007e228c23c82e8801f006408f80bf001602cc029819f0cc24f7418180490041001e02f800f000e09f400a801902de02140478fc8800f017c00a800701da003c00e807d005201bc011800b00fd001e076800f0052000c81580230032007c7ff8007021212aa003c01d002a01f4003401f803e02142f1806f0426093203fc2812562121caca402980be00a2020c019002a05bc47b4029801e0214014801f0bc601bc020824c805347e400a8019072a007c055806f001e40ac0428023012200745ce8029090610ac1439211050201da014c01f173a02ac007902b004600a403bc12301f501be0078091003a02141ef80c5016e5114037880900da017c89282e680df017c042801f001e005403785e305ce01dc3d3808880df008c00580030122007c007902b002a091c6088af5050212ac10093dc803f021402f801d00fe007c5ce800301f20ce200fc019003e00541e8401f810a007403f800f012220248c380030672002c06280b90856151405082a101c6007400a8ed9011e006436d920727ae09f404b400f801e008c037801f01c63ffa007c01f00de2a4c011801902560024007406f803a007c042807f000637a200fc0090016008c00f80ab019a01bc0018fff003204c4047838b0122007404283df0a8a4f7c78480f280df024400e808507be2024a22800b01ed007e00880910046002c00f806f0a8a0082037c0cf0122007404283df003e511400880190046000c06884d7173a04a4091802980be054403782e7018d007e067805f0022002c0428091011e0064115801d07160f7c01180c50172121c06e800301a2135c09482a10246067c08f801f012e030c0148e85131903760088019004604c40b180fa819f0374042c01500323b6c067801d29fe00b4058801900be033c011808f03d2314405181310109030e41492e8810b4c6c0b182e7061d008e0488085003a008c766802d07bd02d64dc84791361008e00e8091010a0f7400183df00be008c05a80c30176030407f85b9015e2024005843b012600a44e040ff803a0244042903107be006400a81e92b7d0216005808500be008c00480110176030c060808f045600a404980fd937211e415a4085818602eca228023016a0304047801d00320054067805f1f1a31446f28e3f010a1e9c414809313724ba423c8e8500162642011c0c30176007404880fd00060f74a2280f5067202ac1e080cd016a189400584370a8a002405d80c101221e9c6a0801d00323ebc4a681ff0956008c04040fd818602ec0608091003a01b4404944507be02c410a40f781fa03dc02981e901e103f603680f710120074005848f017e038403f406d815601b207bc0f701f3002c24340f788fa006a07ac0cf01624bba079d557012903c624795452a2101661c28d9700b1001e24b800681df539400340eb824a001a072c2cf000d038ea1a800681c3497c00340df89d6001a06cc4e3000d035633d800681a319e400340cf8cee001a066c5df000d02c62eb8006815f173c00340ab8bba001a054c68d000d029e2748006814b001c027808f2a9e08ac2e78808813b240411a4093800e024c04e84e902010276003805f007a002404e925f134226e401386711dea0c9429e8f7f1d12181c3d38185136e1cf4a02409d8012016c001807b012a3ec41e68aa9014a3bd404e8fce814b000c00483290722374a04ec09d0012018c3618249048e3cac6518ec1047e3d42051c007000603da04ec05f007a00244da89a11372009c3068ef51fa20c9484c8f7e8127001c34d8007002203ec04e85d7007e018c04988c3118a028c0c980fc8147001c031801101f602742eb88c5000602541e680a300f63ec2051c0070d1602760318011007e005e128826904ae19c428c850f003622e400180950a5a29749f488c7002e2312049c0070022018c07d85dd04a209a428c801b0a3622e412e888e811b4f14003408b81620ec41d64089803a01f2042cc51053101f676c827106dd019e048809b08aa019a03dc00325b612a203cc071119d01ce336866f164500c6116803080db37a42264067a16a0282018c07104ae00c4647406588f226fa031c0710023002400580450446004202fc69b000d0046008805f063a0534051405f80be0042026c03d001626c2008c0070016004401e804d112e049c0b9404d8022033c026800b02661abc09c8c2703ae041c27740318a6200c202fc12d27722f5202ecacf000e049c02dc0f7000d0166aab803d139d0136815800900220132029c687000d012e3458006808b000c00d4035806a00440389283111d00d601e898d059a0ecc94b40318a56) (q (ReplayFast.packedGroup 6 0x373c082955c801b000405380630022002c0018013001e007c01f8093067e183c00680150142019c0e484af27ba08b4078401591460ba408588c4801b0004053806300260044451800b05d2001400f803f0126000c30780151e12050c19f8039001a012c0184015800601cc5fd8e890a1e046c4744013801e02c402f800b0026006c00080a7002a00440388016802b0004053801c80270004008801b014e007a007c00b0002004407d8007814e006a002c001014e121c46780928003001c00280a300120004008800b012a00641e6803d196e0ad42968027001e3dbc00a8ee6800b001c00280a30002004402f80eb0012002c15a8143012a14b430780271f0e3be41528ec2800f004c04940058012017c00080050032001c0518095007a26e430683e3079a3ee47dd85e3010618ac7b7805725d1006601e89b4800f000401e80050032026c0c2800700be07c43158217007a00047c58efd002b0c944d0400780be00f400092e9030a024400580110146000404a82b5002a14b4049900f1f0d0016000801100be002c003800b00be167c00c8289014600040088071012a013400a852d01263ff43078ca91df200147aa40198002006400482bf05360ae402f93188033002400086b68027002c02f80010051001ea4b80150125000600480a30002024c00380e100be004404a800b0286183c0098b39155214b47ec8f8700e20c944628ef904923ffa009c0010126017c005809501c232dc00983cd0c1a00940118018804b004c04a83cd0c1a017c00080930016038465b80071e0a008e05f848f08ae3eea00cc09500260004003801901c23ffc9ef88c504c2230a009c00b00be03845a5800101262cf40228cb7012a183c009400181460002010c07111890076008803e8003000400582ae801f0614082838c8003038402f800b000200745a5847916710006117805f01c2006400483a5000e002c96d80111cb6000400f8fff00863ee2000c0011f76003c7db854d16722cdc59e8aa50b9204fc3b4400fa0be1b52000cf4708ce1114aac8b3d10ae15340008fb7020a3dba003c00b0036001c007800b209e400a007c00b2b2d001e00580e100b601ec0018009001e017c84d85450126008c7db8021010202848278e39000e0762011c02300f6000c1f5809506620554255402380060e4200ec3cd0129004e1e6852d1f6d003e004805f001e002c84d809326ca075c0708003002608b401190911e51004e00e83df0025008e01680110dee01c41a9803e801f016c0058009004a4d9401180e107c6017c015800f018202eca04402b9d3215149b28a6f0102428c2dd8fd50a620742012c02300be00940058009005600b63d381da805750dc049801100562e7c03c402b8072133c13b835e804b002c0eb402380be002c84d40218a62025200cc0ab235a02a200ac03d01f9004e00e801500423b640038013101201b400c83950046531c0c2873d03dd008e815800700da013c005803903b201da010c0131012001c036804f01260e1401e92e90819004e00394451bf6013c03682490126004c57a8385005a002c6cb847305fa00942194013a88a37ec0498249019a092c3158013106e3e947c88ee50b422d2a009c62b07ce022c7dd400780be002400380bf0126023c01080330056023c01180070042003c0178033003a004c04883df0162057c0284033803a005476c8019026203446289206805f0064003800b00ba043c3d38038805700bc00380bf00561e9c016402b805e00cc00c80070042007400a8ed90016004c00780b3017a017404f8091011e07741e18b9d0b120e5403680af083a0144052813315ea07bc31782710502043c01b80351a4a00ac75b40379ace3cec6848191031e071c88b8df6806b110401a8d3b19da33d466385a1034e035a01ac02b1d8e39fc6aa85a10c724f32015c291005627d411888fb08f203a46ae403380461e9c727402f805e003c00380b3017a008c04f8e5b1c82363c671803707ce110415381b31cae021c5ce86b9083a01ac714402f8032003c003805d00420ddc011801d002a002c01c810f00fa004c05e804108f22924588802f0266039c01a8d66805f001c05e80b30032008c05f8021003a002c1bb8039001e0174087801300660f9c04f803b078601b40174041817a02cc01983e7017e027c0d080c9009200ec017c0a5005d00ce6e58d251ada3d1c0198135032202b449e8471126900e600e8015013900be0178d45198e372c01c8db0805f00cc0208ed31aba33d40178ee6808306a4158832d008234946b6817508d2032a020c32d056206a422080db01a6032c84383cd1aaa01846b3403b9f3a35ac7c88f431cae347c01cc037005f11040c880ac805b3dbc7bf83e71ec500860108007017e024c0058029807a02d2010c007017e024c005800f01660174011801d003201b402483c3021a011c21d817f0fbe0082009c00f000e02fc0118091011e007400c80ef001600b405483dd0a8a197406a8dfb02620f0c03690af240e00a2007c007017a02fc02e808f001612ac00993dd0092024c00780e3005a08ac51a80b4801f007400a8019000e003c2558013000602440058545010205fc76c805d27ba012405084a9011e00bc1ca8be501d62e8a017c019002a178c76d900c8027003c25581030006001c05f802300160144004801d0122) (ReplayFast.packedGroup 2 0x480a30002000c06f8006800704bc0058001000e000c259800b000213bc005800d00be003c05595a500c60012001c00d012a0234007800d0156000c036800101b20262006c00b0036004400080a700c6228c0018013001e002c174800d019a008412b80950a5a0f3400a833507c606140ab40159f7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37986 : (runProg 6 (evenMask 217) (s37986,get4 s37986 0) p37986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h63 h64 h66 h79 h82 h94 h96 h100 h105 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s37986 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4264 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5265,Z917,Z917⟩,⟨Z1899,Z5853,Z1899,Z1899⟩,⟨(R (R Z2769 u118 118) u125 125),Z7365,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4624,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1072,Z5397,Z1072,Z1072⟩,⟨Z2070,(R Z6852 u44 44),Z2070,Z2070⟩,⟨(R u121 Z3060 121),(R Z7498 u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z478,Z4937,Z478,Z478⟩,⟨(R u121 Z1274 121),(R (R Z5601 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2304 46),(R Z6980 u52 52),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3503,Z7634,Z3503,Z3503⟩⟩,⟨⟨(R Z647 u79 79),Z5047,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1590,Z5739,Z1590,Z1590⟩,⟨(R u121 Z2548 121),Z7176,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3805,Z7788,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4372 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,Z5294,Z958,Z958⟩,⟨Z1928,Z6749,Z1928,Z1928⟩,⟨Z2854,(R Z7394 u44 44),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z335 7),Z4782,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5434 u32 32) u96 96),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u46 Z2141 46),Z6873,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),(R (R Z7520 u52 52) u82 82),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨Z522,Z4964,Z522,Z522⟩,⟨(R u28 Z1343 28),(R (R Z5619 u32 32) u96 96),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7014 u52 52),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3570,Z7673,Z3570,Z3570⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5089 u32 32) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z5763,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z7221,Z2632,Z2632⟩,⟨Z3854,(R Z7812 u44 44),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4441 u32 32) u96 96),Z141,Z141⟩,⟨(R u28 Z984 28),(R (R Z5341 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1984 7),Z6787,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u128 Z2909 128),(R Z7440 u44 44),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4831 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),Z5467,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2220,Z6909,Z2220,Z2220⟩,⟨Z3378,(R (R Z7557 u44 44) u82 82),Z3378,Z3378⟩⟩,⟨⟨Z557,Z5002,Z557,Z557⟩,⟨(R u28 Z1396 28),(R (R Z5638 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2450 u79 79) u127 127),Z7044,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3627,Z7706,Z3627,Z3627⟩⟩,⟨⟨Z780,Z5145,Z780,Z780⟩,⟨(R (R Z1761 u66 66) u100 100),Z5783,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2660,Z7265,Z2660,Z2660⟩,⟨Z3886,(R Z7832 u52 52),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4462 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5371,Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z6813,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z7474,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨Z450,Z4876,Z450,Z450⟩,⟨Z1224,(R (R Z5519 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2275,Z6940,Z2275,Z2275⟩,⟨Z3443,(R Z7603 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R Z596 u92 92),Z5023,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5715,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u128 Z2499 128),Z7109,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3754,Z7771,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z817 1),Z5193,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u100 100),Z5821,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2713 u100 100),(R Z7308 u82 82),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4288,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,Z5271,Z938,Z938⟩,⟨Z1905,Z5866,Z1905,Z1905⟩,⟨Z2826,Z7371,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z317 7),Z4704,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,Z5406,Z1076,Z1076⟩,⟨(R Z2078 u100 100),Z6857,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u128 Z3103 128),(R Z7506 u82 82),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R Z487 u66 66),Z4945,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u121 Z1280 121),(R (R Z5605 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z6988 u44 44),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3519,(R Z7641 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z652,Z5054,Z652,Z652⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5745,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2560,Z7194,Z2560,Z2560⟩,⟨Z3825,(R (R Z7792 u44 44) u52 52),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4426 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z967,Z5305,Z967,Z967⟩,⟨Z1937,Z6756,Z1937,Z1937⟩,⟨Z2864,(R (R Z7407 u44 44) u82 82),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4800 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R (R Z5438 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),(R Z6878 u44 44),(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,⟨Z3325,(R (R Z7535 u44 44) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R Z540 u79 79),Z4975,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u28 Z1349 28),(R (R Z5623 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2403,Z7021,Z2403,Z2403⟩,⟨Z3586,Z7677,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5116 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1717,Z5768,Z1717,Z1717⟩,⟨(R Z2638 u52 52),Z7227,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3861,Z7818,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z184,(R (R Z4446 u32 32) u96 96),Z184,Z184⟩,⟨Z1006,(R (R Z5345 u32 32) u96 96),Z1006,Z1006⟩,⟨(R u7 Z1993 7),(R Z6791 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2914,Z7454,Z2914,Z2914⟩⟩,⟨⟨Z387,(R (R Z4835 u32 32) u96 96),Z387,Z387⟩,⟨(R u71 Z1175 71),Z5479,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2224,Z6916,Z2224,Z2224⟩,⟨Z3386,(R (R Z7564 u52 52) u82 82),Z3386,Z3386⟩⟩,⟨⟨Z573,Z5006,Z573,Z573⟩,⟨(R u28 Z1403 28),(R (R Z5643 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2454,Z7062,Z2454,Z2454⟩,⟨Z3661,Z7718,Z3661,Z3661⟩⟩,⟨⟨(R Z784 u32 32),Z5150,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u36 Z1768 36),Z5792,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2664,Z7273,Z2664,Z2664⟩,⟨(R (R Z3999 u32 32) u96 96),(R Z7840 u52 52),(R (R Z3999 u32 32) u96 96),(R (R Z3999 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z269,Z4524,Z269,Z269⟩,⟨Z1049,Z5379,Z1049,Z1049⟩,⟨(R u36 Z2031 36),Z6823,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z3021 57),(R Z7479 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z459,Z4894,Z459,Z459⟩,⟨Z1231,Z5545,Z1231,Z1231⟩,⟨Z2284,(R Z6952 u82 82),Z2284,Z2284⟩,⟨Z3469,Z7615,Z3469,Z3469⟩⟩,⟨⟨Z602,Z5031,Z602,Z602⟩,⟨Z1485,Z5722,Z1485,Z1485⟩,⟨(R u57 Z2509 57),Z7139,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3775,Z7775,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z853 65),Z5205,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1822 36),Z5833,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2718 u100 100),(R Z7328 u44 44),(R Z2718 u100 100),(R Z2718 u100 100)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4318 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z944,Z5277,Z944,Z944⟩,⟨Z1914,Z6725,Z1914,Z1914⟩,⟨(R u63 Z2833 63),(R Z7384 u44 44),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4743,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5412,Z1088,Z1088⟩,⟨(R Z2082 u100 100),Z6863,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u63 Z3231 63),(R Z7511 u82 82),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z492 u66 66),Z4955,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u28 Z1291 28),(R (R Z5610 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7002,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3531,Z7657,Z3531,Z3531⟩⟩,⟨⟨Z663,Z5066,Z663,Z663⟩,⟨(R u1 Z1674 1),Z5753,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7199,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3829,(R Z7799 u44 44),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4430 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R (R Z5314 u32 32) u96 96),Z971,Z971⟩,⟨Z1963,(R Z6760 u44 44),Z1963,Z1963⟩,⟨(R Z2875 u127 127),Z7417,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4807,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z5454,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6883 u52 52),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3352,(R Z7540 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4982 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1384,(R (R Z5628 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u63 Z2413 63),Z7026,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3596,(R Z7685 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5120 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1726 36),Z5772,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2644,(R Z7244 u44 44),Z2644,Z2644⟩,⟨Z3868,(R Z7823 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R (R Z4452 u32 32) u96 96),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R Z1019 u82 82),(R (R Z5349 u32 32) u96 96),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R u71 Z2007 71),(R Z6800 u82 82),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2927 u118 118),Z7458,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u65 Z415 65),Z4853,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u32 32),(R (R Z5510 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2236 u105 105),Z6920,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3415,Z7582,Z3415,Z3415⟩⟩,⟨⟨Z579,Z5010,Z579,Z579⟩,⟨(R u28 Z1410 28),(R (R Z5648 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2485,(R Z7078 u44 44),Z2485,Z2485⟩,⟨Z3707,(R Z7723 u44 44),Z3707,Z3707⟩⟩,⟨⟨Z802,Z5165,Z802,Z802⟩,⟨Z1777,Z5800,Z1777,Z1777⟩,⟨Z2696,Z7278,Z2696,Z2696⟩,⟨Z4024,(R Z7845 u44 44),Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z289,Z4560,Z289,Z289⟩,⟨Z1054,Z5386,Z1054,Z1054⟩,⟨Z2038,Z6833,Z2038,Z2038⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7485 u44 44),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z464,Z4904,Z464,Z464⟩,⟨Z1235,Z5559,Z1235,Z1235⟩,⟨Z2291,Z6962,Z2291,Z2291⟩,⟨Z3473,(R Z7621 u52 52),Z3473,Z3473⟩⟩,⟨⟨Z621,Z5036,Z621,Z621⟩,⟨(R (R Z1496 u94 94) u125 125),Z5728,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z7162,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3782,(R Z7780 u52 52),Z3782,Z3782⟩⟩,⟨⟨Z875,(R (R Z5237 u32 32) u96 96),Z875,Z875⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z5840,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7341 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4139 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4342,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,Z5285,Z950,Z950⟩,⟨Z1922,Z6733,Z1922,Z1922⟩,⟨(R u63 Z2839 63),(R Z7388 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4764,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5427,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u57 Z2095 57),Z6869,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7516 u82 82),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z515,Z4959,Z515,Z515⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5614 u32 32) u96 96),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7006,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3547,(R Z7665 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z689,Z5073,Z689,Z689⟩,⟨(R u65 Z1692 65),Z5758,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7209 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3837,(R Z7806 u52 52),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4435 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R (R Z5327 u32 32) u96 96),Z976,Z976⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6775 u44 44),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2888,Z7428,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4827 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),Z5458,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2210 u44 44),(R Z6903 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3372,(R (R Z7550 u52 52) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4986 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1389 u92 92),(R (R Z5633 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2429,(R (R Z7032 u44 44) u52 52),Z2429,Z2429⟩,⟨Z3610,Z7700,Z3610,Z3610⟩⟩,⟨⟨Z758,(R (R Z5124 u32 32) u96 96),Z758,Z758⟩,⟨Z1744,Z5777,Z1744,Z1744⟩,⟨Z2649,(R Z7261 u44 44),Z2649,Z2649⟩,⟨Z3882,(R (R Z7828 u44 44) u52 52),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4458 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z5366,Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R (R Z6804 u52 52) u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7468,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4862,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R (R Z5515 u32 32) u96 96),Z1212,Z1212⟩,⟨(R Z2241 u105 105),(R Z6928 u44 44),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3425,Z7598,Z3425,Z3425⟩⟩,⟨⟨Z587,Z5015,Z587,Z587⟩,⟨(R (R u28 Z1419 28) u32 32),Z5711,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2489,(R (R Z7093 u52 52) u82 82),Z2489,Z2489⟩,⟨Z3718,(R Z7729 u44 44),Z3718,Z3718⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5176,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1805,Z5814,Z1805,Z1805⟩,⟨Z2703,(R Z7292 u52 52),Z2703,Z2703⟩,⟨(R (R Z4070 u32 32) u96 96),(R (R Z7849 u44 44) u52 52),(R (R Z4070 u32 32) u96 96),(R (R Z4070 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4594,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1062,Z5392,Z1062,Z1062⟩,⟨(R u36 Z2047 36),Z6848,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3047 121),(R Z7490 u82 82),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z470,Z4914,Z470,Z470⟩,⟨(R u121 Z1265 121),Z5584,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2295,Z6973,Z2295,Z2295⟩,⟨Z3495,(R Z7627 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z632,Z5042,Z632,Z632⟩,⟨Z1565,Z5733,Z1565,Z1565⟩,⟨(R u121 Z2541 121),(R Z7169 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3787,Z7784,Z3787,Z3787⟩⟩,⟨⟨Z883,(R (R Z5242 u32 32) u96 96),Z883,Z883⟩,⟨Z1893,Z5845,Z1893,Z1893⟩,⟨Z2761,Z7350,Z2761,Z2761⟩,(R (R Z4204 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4270,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5266,Z926,Z926⟩,⟨Z1900,Z5854,Z1900,Z1900⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7366 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4638,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1073,Z5398,Z1073,Z1073⟩,⟨Z2071,Z6853,Z2071,Z2071⟩,⟨Z3071,(R (R Z7499 u52 52) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z479,(R (R Z4939 u32 32) u96 96),Z479,Z479⟩,⟨(R u121 Z1276 121),(R (R Z5602 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z6983,Z2310,Z2310⟩,⟨Z3505,Z7636,Z3505,Z3505⟩⟩,⟨⟨(R Z649 u79 79),Z5048,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5741,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 Z2550 121),Z7179,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3806,(R Z7789 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4392,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,Z5295,Z961,Z961⟩,⟨(R u46 Z1929 46),Z6751,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2855,Z7396,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4786 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R (R Z5435 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2154 46),(R Z6874 u44 44),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3317,(R Z7531 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z523,(R (R Z4966 u32 32) u96 96),Z523,Z523⟩,⟨(R u28 Z1344 28),(R (R Z5620 u32 32) u96 96),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u46 Z2370 46),Z7016,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3581,(R Z7674 u44 44),Z3581,Z3581⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5096,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1706 u105 105),Z5764,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R Z2634 u52 52),(R Z7223 u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3858,(R (R Z7813 u44 44) u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4442 u32 32) u96 96),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u28 Z987 28),(R (R Z5342 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1986 7),Z6788,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2910,(R Z7442 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4832 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z5469,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2221,Z6911,Z2221,Z2221⟩,⟨Z3382,(R (R Z7561 u44 44) u82 82),Z3382,Z3382⟩⟩,⟨⟨(R u28 Z558 28),Z5003,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1397 28),(R (R Z5639 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2451 u79 79) u127 127),Z7047,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3654,(R Z7708 u44 44),Z3654,Z3654⟩⟩,⟨⟨(R Z781 u32 32),Z5146,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R (R Z1762 u66 66) u100 100),Z5784,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2661,Z7266,Z2661,Z2661⟩,⟨Z3976,(R Z7833 u44 44),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4463 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,Z5374,Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R Z6814 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7475 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z452,Z4881,Z452,Z452⟩,⟨Z1227,Z5540,Z1227,Z1227⟩,⟨Z2278,(R Z6942 u44 44),Z2278,Z2278⟩,⟨Z3445,Z7604,Z3445,Z3445⟩⟩,⟨⟨(R Z597 u92 92),Z5027,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5717,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u128 Z2500 128),Z7112,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3756,(R Z7772 u44 44),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5195 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u100 100),Z5823,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2715 u100 100),(R Z7309 u82 82),(R Z2715 u100 100),(R Z2715 u100 100)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4292,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,Z5273,Z940,Z940⟩,⟨Z1908,Z5869,Z1908,Z1908⟩,⟨(R u63 Z2827 63),Z7377,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4716,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,Z5408,Z1077,Z1077⟩,⟨(R Z2079 u100 100),Z6858,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u128 Z3114 128),(R Z7507 u82 82),(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨(R Z488 u66 66),Z4947,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1282,(R (R Z5606 u32 32) u96 96),Z1282,Z1282⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6990 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3521,Z7652,Z3521,Z3521⟩⟩,⟨⟨Z653,Z5058,Z653,Z653⟩,⟨(R (R Z1605 u79 79) u127 127),Z5747,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2570,Z7196,Z2570,Z2570⟩,⟨Z3826,(R Z7793 u44 44),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4427 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z968,Z5307,Z968,Z968⟩,⟨Z1951,Z6757,Z1951,Z1951⟩,⟨(R Z2872 u127 127),(R (R Z7409 u52 52) u82 82),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4804,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R (R Z5439 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R Z6879 u44 44) u52 52),(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,⟨Z3326,(R Z7536 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R Z541 u79 79),Z4977,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u28 Z1350 28),(R (R Z5625 u32 32) u96 96),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u63 Z2404 63),Z7022,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3589,(R Z7678 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5117 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,Z5769,Z1720,Z1720⟩,⟨Z2639,Z7232,Z2639,Z2639⟩,⟨Z3862,(R Z7819 u44 44),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4448 u32 32) u96 96),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1015,(R (R Z5346 u32 32) u96 96),Z1015,Z1015⟩,⟨(R u7 Z1995 7),(R Z6793 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 Z2921 128),Z7455,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4836 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5488,Z1182,Z1182⟩,⟨Z2232,Z6917,Z2232,Z2232⟩,⟨Z3388,(R (R Z7566 u52 52) u82 82),Z3388,Z3388⟩⟩,⟨⟨Z574,Z5007,Z574,Z574⟩,⟨(R u28 Z1404 28),(R (R Z5644 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u46 Z2458 46),(R Z7064 u44 44),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3663,(R Z7719 u44 44),Z3663,Z3663⟩⟩,⟨⟨Z795,Z5154,Z795,Z795⟩,⟨(R u36 Z1771 36),Z5794,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2665,(R Z7274 u44 44),Z2665,Z2665⟩,⟨(R (R Z4000 u32 32) u96 96),Z7841,(R (R Z4000 u32 32) u96 96),(R (R Z4000 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z270,Z4528,Z270,Z270⟩,⟨Z1050,Z5380,Z1050,Z1050⟩,⟨Z2032,Z6826,Z2032,Z2032⟩,⟨(R u57 Z3022 57),(R Z7481 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z460,Z4896,Z460,Z460⟩,⟨(R Z1232 u96 96),Z5547,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2287,(R Z6953 u82 82),Z2287,Z2287⟩,⟨Z3470,Z7618,Z3470,Z3470⟩⟩,⟨⟨Z609,Z5032,Z609,Z609⟩,⟨Z1487,Z5723,Z1487,Z1487⟩,⟨(R u57 Z2512 57),(R Z7148 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3776,Z7776,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5209 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1825 36),Z5835,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2735,(R Z7330 u52 52),Z2735,Z2735⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4319 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z945,Z5278,Z945,Z945⟩,⟨Z1919,Z6726,Z1919,Z1919⟩,⟨(R u63 Z2834 63),Z7385,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4749,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5413,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z6865 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7513 u82 82),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,Z4956,Z493,Z493⟩,⟨(R u28 Z1302 28),(R (R Z5611 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7003,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3534,(R Z7658 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z679,Z5067,Z679,Z679⟩,⟨(R u1 Z1675 1),Z5754,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2589,(R Z7200 u52 52),Z2589,Z2589⟩,⟨Z3830,(R Z7801 u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4431 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z972 28),Z5318,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6761,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2876 u127 127),(R Z7419 u44 44),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4811,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z5455,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z6892,Z2189,Z2189⟩,⟨Z3353,(R (R Z7542 u44 44) u82 82),Z3353,Z3353⟩⟩,⟨⟨Z546,(R (R Z4983 u32 32) u96 96),Z546,Z546⟩,⟨Z1386,(R (R Z5629 u32 32) u96 96),Z1386,Z1386⟩,⟨(R u63 Z2415 63),(R Z7027 u44 44),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3606,(R Z7687 u52 52),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5121 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1728 36),Z5774,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2645,Z7258,Z2645,Z2645⟩,⟨Z3875,(R Z7825 u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4454 u32 32) u96 96),Z194,Z194⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z5350 u32 32) u96 96),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u71 Z2010 71),(R Z6801 u82 82),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),(R Z7459 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4855,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,(R (R Z5511 u32 32) u96 96),Z1205,Z1205⟩,⟨(R Z2237 u105 105),Z6921,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3418,(R Z7584 u44 44),Z3418,Z3418⟩⟩,⟨⟨Z581,Z5012,Z581,Z581⟩,⟨(R u28 Z1414 28),(R (R Z5650 u32 32) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u128 Z2486 128),(R Z7089 u82 82),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3708,Z7726,Z3708,Z3708⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5172,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1782,Z5802,Z1782,Z1782⟩,⟨Z2697,(R Z7283 u44 44),Z2697,Z2697⟩,⟨Z4038,(R Z7846 u52 52),Z4038,Z4038⟩⟩⟩,⟨⟨⟨Z293,Z4584,Z293,Z293⟩,⟨Z1056,Z5387,Z1056,Z1056⟩,⟨(R u36 Z2041 36),(R Z6835 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3032 57),(R Z7486 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z466,(R (R Z4908 u32 32) u96 96),Z466,Z466⟩,⟨(R u57 Z1239 57),Z5566,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2292 u100 100),Z6965,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3489,Z7622,Z3489,Z3489⟩⟩,⟨⟨Z623,Z5037,Z623,Z623⟩,⟨(R (R Z1497 u94 94) u125 125),Z5729,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2521 57),(R Z7163 u44 44),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3783,Z7781,Z3783,Z3783⟩⟩,⟨⟨Z877,(R (R Z5239 u32 32) u96 96),Z877,Z877⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5841,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7344,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4140 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4344,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z5290,Z952,Z952⟩,⟨Z1923,Z6739,Z1923,Z1923⟩,⟨(R u63 Z2842 63),Z7389,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4771 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5429,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2099 57),(R Z6870 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7517 u82 82),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z517,Z4961,Z517,Z517⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5615 u32 32) u96 96),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7008,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3550,Z7667,Z3550,Z3550⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5075 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1695 65),Z5759,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R Z7213 u52 52) u82 82),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨Z3839,Z7807,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4436 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z978 28),Z5330,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6784,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7433,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4828 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z5462,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2212 u44 44),Z6905,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3373,(R Z7551 u82 82),Z3373,Z3373⟩⟩,⟨⟨Z551,(R (R Z4987 u32 32) u96 96),Z551,Z551⟩,⟨(R Z1390 u92 92),(R (R Z5634 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2432,(R Z7033 u44 44),Z2432,Z2432⟩,⟨Z3611,(R Z7701 u44 44),Z3611,Z3611⟩⟩,⟨⟨Z771,(R (R Z5125 u32 32) u96 96),Z771,Z771⟩,⟨Z1746,Z5779,Z1746,Z1746⟩,⟨Z2655,Z7262,Z2655,Z2655⟩,⟨Z3883,(R Z7829 u44 44),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4459 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,Z5368,Z1025,Z1025⟩,⟨(R u71 Z2018 71),Z6807,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z7470 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4866,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1215,(R (R Z5516 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2269,Z6929,Z2269,Z2269⟩,⟨Z3427,Z7599,Z3427,Z3427⟩⟩,⟨⟨Z590,Z5016,Z590,Z590⟩,⟨Z1447,Z5712,Z1447,Z1447⟩,⟨(R u128 Z2490 128),Z7101,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3719,(R Z7732 u52 52),Z3719,Z3719⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5183,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1808,Z5817,Z1808,Z1808⟩,⟨Z2705,Z7298,Z2705,Z2705⟩,⟨(R (R Z4071 u32 32) u96 96),(R Z7850 u44 44),(R (R Z4071 u32 32) u96 96),(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4595,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1064,Z5393,Z1064,Z1064⟩,⟨(R u36 Z2049 36),Z6849,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z3048 121),(R Z7495 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z472,(R (R Z4924 u32 32) u96 96),Z472,Z472⟩,⟨(R u121 Z1268 121),(R (R Z5598 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2296 46),Z6975,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3498,(R (R Z7628 u44 44) u52 52),Z3498,Z3498⟩⟩,⟨⟨Z635,Z5043,Z635,Z635⟩,⟨(R u63 Z1566 63),Z5734,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2542 121),(R Z7170 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3789,(R Z7785 u52 52),Z3789,Z3789⟩⟩,⟨⟨Z885,(R (R Z5244 u32 32) u96 96),Z885,Z885⟩,⟨Z1894,Z5847,Z1894,Z1894⟩,⟨Z2764,Z7352,Z2764,Z2764⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4272,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,Z5269,Z932,Z932⟩,⟨Z1902,Z5857,Z1902,Z1902⟩,⟨(R Z2771 u125 125),Z7367,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4644,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1074,Z5400,Z1074,Z1074⟩,⟨Z2072,(R Z6854 u52 52),Z2072,Z2072⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7503 u82 82),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z482,Z4942,Z482,Z482⟩,⟨(R u121 Z1277 121),(R (R Z5603 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z6985,Z2336,Z2336⟩,⟨Z3506,Z7637,Z3506,Z3506⟩⟩,⟨⟨Z650,Z5051,Z650,Z650⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5743,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2551 121),Z7182,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3818,Z7790,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4396,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,Z5296,Z964,Z964⟩,⟨Z1931,Z6753,Z1931,Z1931⟩,⟨Z2858,(R Z7398 u82 82),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),Z4795,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R (R Z5436 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6876 u52 52),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3319,(R Z7533 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z529,Z4969,Z529,Z529⟩,⟨(R u28 Z1346 28),(R (R Z5621 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2401,(R Z7018 u44 44),Z2401,Z2401⟩,⟨Z3583,Z7675,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5102 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z5765,Z1712,Z1712⟩,⟨(R Z2635 u52 52),Z7224,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3859,(R Z7814 u44 44),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4443 u32 32) u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1002,(R (R Z5343 u32 32) u96 96),Z1002,Z1002⟩,⟨(R u7 Z1987 7),(R Z6789 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2911,Z7443,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4833 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z5474,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2222,Z6912,Z2222,Z2222⟩,⟨Z3384,(R (R (R Z7562 u44 44) u52 52) u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u28 Z560 28),Z5004,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1398 28),(R (R Z5640 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7049 u44 44),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3656,Z7712,Z3656,Z3656⟩⟩,⟨⟨(R Z782 u32 32),Z5148,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R Z1764 u66 66) u100 100),Z5786,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2662,Z7267,Z2662,Z2662⟩,⟨Z3996,(R Z7837 u44 44),Z3996,Z3996⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4464 u32 32) u96 96),Z247,Z247⟩,⟨Z1047,Z5375,Z1047,Z1047⟩,⟨Z2024,Z6815,Z2024,Z2024⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7476,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z453,Z4886,Z453,Z453⟩,⟨(R Z1229 u96 96),Z5543,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2280,Z6945,Z2280,Z2280⟩,⟨Z3446,(R Z7608 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R Z598 u92 92),Z5029,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5719,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2502 u110 110),Z7122,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3762,Z7773,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),Z5200,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z5828,Z1817,Z1817⟩,⟨(R Z2716 u100 100),(R Z7314 u82 82),(R Z2716 u100 100),(R Z2716 u100 100)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4308,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z5274,Z942,Z942⟩,⟨Z1909,Z6715,Z1909,Z1909⟩,⟨(R u63 Z2830 63),(R Z7379 u44 44),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4724,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,Z5409,Z1079,Z1079⟩,⟨Z2080,(R Z6859 u44 44),Z2080,Z2080⟩,⟨(R (R Z3121 u92 92) u122 122),(R (R Z7508 u44 44) u82 82),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R Z490 u66 66),Z4950,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1288,(R (R Z5608 u32 32) u96 96),Z1288,Z1288⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z6991,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3522,Z7654,Z3522,Z3522⟩⟩,⟨⟨Z654,(R (R Z5060 u32 32) u96 96),Z654,Z654⟩,⟨Z1659,Z5748,Z1659,Z1659⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7197,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3827,Z7795,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4428 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,Z5308,Z969,Z969⟩,⟨Z1954,Z6758,Z1954,Z1954⟩,⟨(R Z2873 u127 127),(R Z7410 u82 82),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4805,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R (R Z5440 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2186 u105 105) u122 122),(R Z6880 u44 44),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3335,(R (R Z7537 u52 52) u82 82),Z3335,Z3335⟩⟩,⟨⟨Z543,(R (R Z4980 u32 32) u96 96),Z543,Z543⟩,⟨Z1358,(R (R Z5626 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u63 Z2407 63),(R Z7023 u44 44),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3591,(R Z7682 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5118 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1723 36),Z5770,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2640,Z7239,Z2640,Z2640⟩,⟨Z3863,Z7820,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z4450 u32 32) u96 96),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z5347 u32 32) u96 96),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u7 Z1996 7),(R Z6795 u82 82),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2923,Z7456,Z2923,Z2923⟩⟩,⟨⟨(R u1 Z392 1),Z4849,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,Z5504,Z1195,Z1195⟩,⟨Z2233,(R Z6918 u82 82),Z2233,Z2233⟩,⟨Z3412,Z7572,Z3412,Z3412⟩⟩,⟨⟨Z576,Z5008,Z576,Z576⟩,⟨(R u28 Z1408 28),(R (R Z5645 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2463,Z7073,Z2463,Z2463⟩,⟨Z3665,Z7720,Z3665,Z3665⟩⟩,⟨⟨Z797,Z5155,Z797,Z797⟩,⟨(R u36 Z1773 36),Z5796,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2693,Z7275,Z2693,Z2693⟩,⟨Z4020,(R Z7843 u44 44),Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z287,Z4554,Z287,Z287⟩,⟨Z1051,Z5382,Z1051,Z1051⟩,⟨Z2033,(R Z6827 u52 52),Z2033,Z2033⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7483 u44 44),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z461,Z4899,Z461,Z461⟩,⟨(R Z1233 u96 96),Z5549,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2289 u100 100),(R (R Z6955 u44 44) u82 82),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3471,(R Z7619 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z615,Z5033,Z615,Z615⟩,⟨Z1490,Z5725,Z1490,Z1490⟩,⟨(R u57 Z2515 57),(R Z7154 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3778,Z7777,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z856 65),Z5216,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1831 36),Z5838,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7337,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4320 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z947,Z5281,Z947,Z947⟩,⟨Z1920,(R Z6727 u44 44),Z1920,Z1920⟩,⟨(R u63 Z2836 63),(R Z7386 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4753,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5415,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z6867 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7514 u82 82),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z503,Z4957,Z503,Z503⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5612 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7004,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3545,Z7659,Z3545,Z3545⟩⟩,⟨⟨Z680,Z5069,Z680,Z680⟩,⟨Z1680,Z5755,Z1680,Z1680⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7203 u82 82),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3833,Z7803,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4432 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z5321,Z973,Z973⟩,⟨(R Z1973 u118 118),(R Z6762 u52 52),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2877 u127 127),(R Z7421 u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4813 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z5456,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,Z6895,Z2204,Z2204⟩,⟨Z3355,(R Z7546 u82 82),Z3355,Z3355⟩⟩,⟨⟨Z547,(R (R Z4984 u32 32) u96 96),Z547,Z547⟩,⟨Z1387,(R (R Z5630 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2423,Z7028,Z2423,Z2423⟩,⟨Z3608,Z7697,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5122 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5775,Z1729,Z1729⟩,⟨Z2646,Z7259,Z2646,Z2646⟩,⟨Z3880,Z7826,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4456 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1021 u92 92),Z5363,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2012 71),(R (R Z6802 u44 44) u82 82),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z7460,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4856,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u32 32),(R (R Z5512 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2238 u105 105),Z6923,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3422,(R Z7586 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z583,Z5013,Z583,Z583⟩,⟨(R (R u28 Z1415 28) u32 32),Z5709,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2487,(R (R Z7091 u44 44) u82 82),Z2487,Z2487⟩,⟨Z3713,(R Z7727 u44 44),Z3713,Z3713⟩⟩,⟨⟨(R Z806 u79 79),Z5174,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1802,Z5809,Z1802,Z1802⟩,⟨Z2699,(R (R Z7288 u44 44) u52 52),Z2699,Z2699⟩,⟨Z4044,Z7847,Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4590,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1058,Z5388,Z1058,Z1058⟩,⟨(R u36 Z2042 36),Z6836,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3033 57),(R Z7488 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z467,Z4911,Z467,Z467⟩,⟨(R u57 Z1242 57),Z5569,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2293 u100 100),(R Z6967 u44 44),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3491,(R Z7623 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z625,Z5039,Z625,Z625⟩,⟨(R (R Z1498 u94 94) u125 125),Z5730,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z7166,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3784,Z7782,Z3784,Z3784⟩⟩,⟨⟨Z879,(R (R Z5240 u32 32) u96 96),Z879,Z879⟩,⟨Z1871,Z5843,Z1871,Z1871⟩,⟨Z2757,Z7347,Z2757,Z2757⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4370 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z5292,Z954,Z954⟩,⟨Z1924,Z6742,Z1924,Z1924⟩,⟨Z2848,(R Z7392 u44 44),Z2848,Z2848⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4776,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5432 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2100 57),Z6871,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R (R Z7518 u44 44) u82 82),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z518,Z4962,Z518,Z518⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R Z5617 u32 32) u96 96),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7010,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3564,(R Z7669 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5080,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z5761,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),Z7216,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,⟨Z3840,(R Z7808 u44 44),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4439 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z981 28),Z5333,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1977,Z6785,Z1977,Z1977⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7435,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4829 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5465,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2213 u44 44),Z6906,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3375,(R Z7552 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4988 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1391 u92 92),(R (R Z5635 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2438,Z7035,Z2438,Z2438⟩,⟨Z3613,Z7702,Z3613,Z3613⟩⟩,⟨⟨Z776,Z5138,Z776,Z776⟩,⟨Z1755,Z5780,Z1755,Z1755⟩,⟨Z2658,(R Z7263 u52 52),Z2658,Z2658⟩,⟨Z3884,(R Z7830 u52 52),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4460 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1027,Z5369,Z1027,Z1027⟩,⟨(R u71 Z2019 71),Z6809,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z7472 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z436 u105 105),Z4868,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1220,(R (R Z5517 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2271,Z6933,Z2271,Z2271⟩,⟨Z3428,(R Z7601 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R Z593 u92 92),Z5018,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1461,Z5713,Z1461,Z1461⟩,⟨(R u128 Z2497 128),(R Z7103 u44 44),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3722,Z7769,Z3722,Z3722⟩⟩,⟨⟨Z811,Z5184,Z811,Z811⟩,⟨(R Z1813 u100 100),Z5819,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2707,Z7301,Z2707,Z2707⟩,⟨(R (R Z4072 u32 32) u96 96),(R (R Z7851 u44 44) u52 52),(R (R Z4072 u32 32) u96 96),(R (R Z4072 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4611,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1067,Z5394,Z1067,Z1067⟩,⟨Z2058,Z6850,Z2058,Z2058⟩,⟨(R u121 Z3058 121),(R Z7496 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z473,Z4932,Z473,Z473⟩,⟨(R u121 Z1270 121),(R (R Z5599 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2297 46),Z6976,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3500,(R Z7629 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z644,Z5044,Z644,Z644⟩,⟨(R u63 Z1569 63),Z5735,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2544 121),(R Z7172 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3801,Z7786,Z3801,Z3801⟩⟩,⟨⟨Z887,(R (R Z5245 u32 32) u96 96),Z887,Z887⟩,⟨Z1895,Z5848,Z1895,Z1895⟩,⟨(R (R Z2766 u118 118) u125 125),Z7362,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4262 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4284,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z5270,Z935,Z935⟩,⟨Z1903,Z5864,Z1903,Z1903⟩,⟨Z2825,Z7369,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),Z4668,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1075,Z5401,Z1075,Z1075⟩,⟨(R Z2077 u100 100),Z6855,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u128 Z3102 128),(R Z7505 u82 82),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z485,Z4944,Z485,Z485⟩,⟨(R u121 Z1279 121),(R (R Z5604 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z6986,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3517,(R Z7639 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R Z651 u79 79),Z5052,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z5744,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2556,Z7193,Z2556,Z2556⟩,⟨Z3823,(R Z7791 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4416,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z966,Z5303,Z966,Z966⟩,⟨(R u46 Z1935 46),Z6755,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2863,(R Z7405 u82 82),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z339 7),Z4797,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R (R Z5437 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,Z6877,Z2177,Z2177⟩,⟨Z3321,(R Z7534 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z535,Z4971,Z535,Z535⟩,⟨(R u28 Z1347 28),(R (R Z5622 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2402,Z7019,Z2402,Z2402⟩,⟨Z3585,(R Z7676 u52 52),Z3585,Z3585⟩⟩,⟨⟨(R u7 Z710 7),Z5111,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1715 36),Z5766,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2637 u52 52),(R Z7225 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3860,(R Z7817 u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4444 u32 32) u96 96),Z162,Z162⟩,⟨Z1003,(R (R Z5344 u32 32) u96 96),Z1003,Z1003⟩,⟨(R u7 Z1990 7),Z6790,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u128 Z2912 128),Z7453,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z386,(R (R Z4834 u32 32) u96 96),Z386,Z386⟩,⟨(R u71 Z1174 71),Z5476,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2223,(R Z6913 u44 44),Z2223,Z2223⟩,⟨Z3385,(R (R Z7563 u44 44) u82 82),Z3385,Z3385⟩⟩,⟨⟨(R u28 Z563 28),Z5005,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1402 28),(R (R Z5641 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2453 u79 79) u127 127),Z7059,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3658,(R Z7714 u44 44),Z3658,Z3658⟩⟩,⟨⟨(R Z783 u32 32),Z5149,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,Z5790,Z1765,Z1765⟩,⟨Z2663,Z7269,Z2663,Z2663⟩,⟨(R (R Z3998 u32 32) u96 96),(R Z7839 u44 44),(R (R Z3998 u32 32) u96 96),(R (R Z3998 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z268,Z4516,Z268,Z268⟩,⟨Z1048,Z5377,Z1048,Z1048⟩,⟨Z2030,(R Z6816 u52 52),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z7478,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z456,Z4892,Z456,Z456⟩,⟨(R Z1230 u96 96),Z5544,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2281,(R Z6950 u82 82),Z2281,Z2281⟩,⟨Z3447,(R Z7614 u44 44),Z3447,Z3447⟩⟩,⟨⟨Z599,Z5030,Z599,Z599⟩,⟨Z1484,Z5721,Z1484,Z1484⟩,⟨Z2507,(R Z7124 u44 44),Z2507,Z2507⟩,⟨Z3763,(R Z7774 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),Z5201,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1819 36),Z5832,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2717 u100 100),Z7326,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4317 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z5275,Z943,Z943⟩,⟨Z1911,Z6723,Z1911,Z1911⟩,⟨Z2831,Z7383,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4738 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z5410,Z1082,Z1082⟩,⟨(R Z2081 u100 100),(R Z6861 u52 52),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3228 63),(R (R Z7510 u52 52) u82 82),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z491 u66 66),(R (R Z4953 u32 32) u96 96),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u28 Z1290 28),(R (R Z5609 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7001,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3524,(R Z7656 u44 44),Z3524,Z3524⟩⟩,⟨⟨Z657,Z5063,Z657,Z657⟩,⟨(R u1 Z1663 1),Z5750,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7198 u44 44),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3828,(R Z7796 u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4429 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,Z5310,Z970,Z970⟩,⟨Z1957,Z6759,Z1957,Z1957⟩,⟨Z2874,Z7411,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z343 7),Z4806,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R (R Z5441 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z6881 u52 52),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3351,(R Z7538 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4981 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1379,(R (R Z5627 u32 32) u96 96),Z1379,Z1379⟩,⟨(R u63 Z2409 63),(R Z7025 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3594,(R (R Z7683 u44 44) u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5119 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1724 36),Z5771,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2642,Z7242,Z2642,Z2642⟩,⟨Z3866,(R Z7821 u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z4451 u32 32) u96 96),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R (R Z1018 u82 82) u92 92),(R (R Z5348 u32 32) u96 96),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R u7 Z1997 7),(R Z6798 u82 82),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 Z2924 128),(R Z7457 u44 44),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4852,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,Z5506,Z1198,Z1198⟩,⟨Z2234,Z6919,Z2234,Z2234⟩,⟨Z3413,Z7579,Z3413,Z3413⟩⟩,⟨⟨Z577,Z5009,Z577,Z577⟩,⟨(R u28 Z1409 28),(R (R Z5647 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7076,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3668,Z7722,Z3668,Z3668⟩⟩,⟨⟨Z799,Z5158,Z799,Z799⟩,⟨Z1776,Z5799,Z1776,Z1776⟩,⟨Z2694,(R Z7276 u52 52),Z2694,Z2694⟩,⟨Z4022,(R (R Z7844 u44 44) u52 52),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z288,Z4556,Z288,Z288⟩,⟨Z1053,Z5383,Z1053,Z1053⟩,⟨(R u36 Z2036 36),Z6832,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7484 u44 44) u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z462,Z4901,Z462,Z462⟩,⟨(R Z1234 u96 96),Z5557,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2290 u100 100),(R (R Z6957 u52 52) u82 82),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3472,Z7620,Z3472,Z3472⟩⟩,⟨⟨Z620,Z5034,Z620,Z620⟩,⟨(R (R Z1495 u94 94) u125 125),Z5727,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2516 57),(R Z7159 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3780,(R Z7778 u44 44),Z3780,Z3780⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z5222 u32 32) u96 96),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5839,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7339 u44 44),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4138 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4330,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z948,Z5283,Z948,Z948⟩,⟨Z1921,Z6731,Z1921,Z1921⟩,⟨Z2838,Z7387,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4755 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R (R Z5418 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u57 Z2091 57),Z6868,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7515 u82 82),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z514,Z4958,Z514,Z514⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R Z5613 u32 32) u96 96),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7005 u44 44),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3546,Z7661,Z3546,Z3546⟩⟩,⟨⟨Z683,Z5071,Z683,Z683⟩,⟨(R u65 Z1689 65),Z5757,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z7204 u82 82),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,⟨Z3835,(R Z7804 u44 44),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4434 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z975 28),Z5323,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6773,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2878,Z7425,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),Z4824,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5457,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z6897 u44 44),Z2207,Z2207⟩,⟨Z3357,(R (R Z7548 u44 44) u82 82),Z3357,Z3357⟩⟩,⟨⟨Z548,(R (R Z4985 u32 32) u96 96),Z548,Z548⟩,⟨(R Z1388 u92 92),(R (R Z5632 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2428,Z7030,Z2428,Z2428⟩,⟨Z3609,Z7699,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5123 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z5776,Z1743,Z1743⟩,⟨Z2647,Z7260,Z2647,Z2647⟩,⟨Z3881,(R Z7827 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4457 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1022 u82 82) u92 92),Z5365,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u71 Z2013 71),(R Z6803 u82 82),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),(R Z7464 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4857,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1209,(R (R Z5514 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2239 u105 105),Z6926,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3424,Z7597,Z3424,Z3424⟩⟩,⟨⟨Z585,Z5014,Z585,Z585⟩,⟨(R u28 Z1418 28),Z5710,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u128 Z2488 128),(R Z7092 u82 82),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3716,(R (R Z7728 u44 44) u52 52),Z3716,Z3716⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5175,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1803,Z5812,Z1803,Z1803⟩,⟨Z2701,(R Z7290 u52 52),Z2701,Z2701⟩,⟨Z4064,(R Z7848 u52 52),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4591,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1060,Z5390,Z1060,Z1060⟩,⟨Z2044,(R Z6837 u52 52),Z2044,Z2044⟩,⟨(R u121 Z3046 121),(R Z7489 u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z469,Z4913,Z469,Z469⟩,⟨(R u57 Z1248 57),Z5579,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2294 u100 100),Z6968,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3493,(R Z7625 u52 52),Z3493,Z3493⟩⟩,⟨⟨Z631,Z5040,Z631,Z631⟩,⟨Z1553,Z5732,Z1553,Z1553⟩,⟨(R u121 Z2538 121),(R Z7167 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3786,(R Z7783 u44 44),Z3786,Z3786⟩⟩,⟨⟨Z882,(R (R Z5241 u32 32) u96 96),Z882,Z882⟩,⟨Z1879,Z5844,Z1879,Z1879⟩,⟨Z2758,(R Z7349 u44 44),Z2758,Z2758⟩,(R (R Z4201 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4371 u32 32) u96 96),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z956,Z5293,Z956,Z956⟩,⟨Z1925,(R Z6744 u44 44),Z1925,Z1925⟩,⟨Z2852,(R (R Z7393 u44 44) u52 52),Z2852,Z2852⟩⟩,⟨⟨Z334,Z4777,Z334,Z334⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5433 u32 32) u96 96),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2136,(R Z6872 u52 52),Z2136,Z2136⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7519 u82 82),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z519,Z4963,Z519,Z519⟩,⟨Z1341,(R (R Z5618 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7012 u44 44),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3568,(R Z7671 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5081,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z5762,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z7218,Z2613,Z2613⟩,⟨Z3841,(R Z7810 u52 52),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4440 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z5338,Z982,Z982⟩,⟨(R u7 Z1981 7),Z6786,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7438,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4830 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),Z5466,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2214 u44 44),Z6908,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3376,(R (R Z7553 u44 44) u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4989 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1392 u92 92),(R (R Z5636 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2449 u79 79),Z7038,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3620,Z7704,Z3620,Z3620⟩⟩,⟨⟨(R Z779 u32 32),Z5141,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1760 u66 66) u100 100),Z5781,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2659,Z7264,Z2659,Z2659⟩,⟨Z3885,Z7831,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4461 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z5370,Z1032,Z1032⟩,⟨(R u71 Z2021 71),Z6812,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z7473,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z4869,Z440,Z440⟩,⟨Z1221,(R (R Z5518 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2272,Z6937,Z2272,Z2272⟩,⟨Z3441,Z7602,Z3441,Z3441⟩⟩,⟨⟨(R Z595 u92 92),Z5019,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1464,Z5714,Z1464,Z1464⟩,⟨Z2498,(R Z7105 u52 52),Z2498,Z2498⟩,⟨Z3742,Z7770,Z3742,Z3742⟩⟩,⟨⟨(R u1 Z814 1),Z5187,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),Z5820,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2710,(R Z7303 u44 44),Z2710,Z2710⟩,⟨Z4080,(R Z7852 u52 52),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4616,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1070,Z5395,Z1070,Z1070⟩,⟨Z2059,Z6851,Z2059,Z2059⟩,⟨(R u121 Z3059 121),(R (R Z7497 u44 44) u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z476,Z4935,Z476,Z476⟩,⟨(R u121 Z1271 121),(R (R Z5600 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2299 46),(R Z6978 u44 44),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3501,(R Z7630 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z646 u79 79),Z5045,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1574 u32 32),Z5736,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2547 121),Z7173,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3803,(R Z7787 u44 44),Z3803,Z3803⟩⟩,⟨⟨Z888,Z5261,Z888,Z888⟩,⟨Z1898,Z5850,Z1898,Z1898⟩,⟨(R (R Z2767 u118 118) u125 125),Z7364,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4263 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37986 ok37986)
