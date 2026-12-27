import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s41664 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260711) (lf 8191102043237306908684) (lf 155653)) (node (lf 121506572230797) (lf 123154631229530) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 9150593961442522431532) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 1117018059967381604) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 221195) (lf 3293535) (lf 1071953478404145174) (lf 221195)) (node (lf 3557138469) (lf 112160387203096) (lf 3557138469) (lf 3557138469)) (node (lf 58829979639883) (lf 1008905279691817012) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835916005) (lf 1130507970141470742) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1543675923) (lf 10201686040) (lf 130853024432166) (lf 1543675923)) (node (lf 33538393350187) (lf 7896017197248293535772) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430134419) (lf 136354877866086) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 1130531061228175402) (lf 974931) (lf 974931))) (node (node (lf 48930482233367) (lf 12483354682) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550824083) (lf 9150620974244193681436) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 1080980466318393428) (lf 15101272277) (lf 15101272277)) (node (lf 2007277) (lf 6493992579054663139336) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1138823) (lf 3391803) (lf 7969669061156398088212) (lf 1138823)) (node (lf 6375596055) (lf 1080987063388209163) (lf 6375596055) (lf 6375596055)) (node (lf 13758931139) (lf 123157382692916) (lf 13758931139) (lf 13758931139)) (node (lf 15504007363) (lf 1130493675550572552) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 7969714100451206758426) (lf 81000834017446539126980612)) (node (lf 1026919682631049348) (lf 9150503878454858579992) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 42336231399437) (lf 12482986042) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630361895557480490) (lf 1130512368456482842) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 29139004497941) (lf 85769020735499) (lf 1071978770258968644) (lf 29139004497941)) (node (lf 130303739125901) (lf 10469851164) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002017000365523092) (lf 1080966172667232314) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056371) (lf 1130531062570352702) (lf 2056371) (lf 2056371))) (node (node (lf 119307817394327) (lf 15033524320) (lf 119307817394327) (lf 119307817394327)) (node (lf 991285) (lf 112161729380396) (lf 991285) (lf 991285)) (node (lf 12765570287955625001034) (lf 9150666041026793046100) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3187075) (lf 1071953477464621064) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 7231862348601457147924) (lf 1409392645)) (node (lf 10625473221738958618640) (lf 136348502524010) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630279) (lf 7822338320538517733428) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 1130494775330652172) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1187979) (lf 3424627) (lf 7969876233336327274528) (lf 1187979)) (node (lf 7046832167) (lf 1008889885857890328) (lf 7046832167) (lf 7046832167)) (node (lf 1062970472097464460) (lf 117661971955796) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906676909) (lf 137999447359520) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190661) (lf 1026915279751708683) (lf 8560289168072744091736) (lf 99516071190661)) (node (lf 4228243495) (lf 8412634117704157593628) (lf 4228243495) (lf 4228243495)) (node (lf 122609976533143) (lf 963882476483821644) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 122053643190352) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 16643981323) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 8855274919476792344620) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 1035945569153761366) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765)))) (node (node (node (lf 73735) (lf 3473749) (lf 972858889278717972) (lf 73735)) (node (lf 8264866511433774596240) (lf 8264916047727113371672) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13356277897) (lf 9150539922645040398388) (lf 13356277897) (lf 13356277897)) (node (lf 9076843046387410583718) (lf 1130496974890811412) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140957193) (lf 3473789) (lf 8191237164420267802660) (lf 1140957193)) (node (lf 58827026571307) (lf 9150666008041444212760) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978770998051014) (lf 15301640282) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657386792527724592) (lf 1130507971215212582) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10256777031044749778950) (lf 963869282075574283) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16174686383) (lf 1026906483659063324) (lf 16174686383) (lf 16174686383)) (node (lf 53332287332377) (lf 1035940071595622476) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153058410315284712) (lf 666607517010395144) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143888236557) (lf 1117004866834595916) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 9150539918246993887276) (lf 12819325103) (lf 12819325103)) (node (lf 1008928926440472734) (lf 131948912394330) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277079) (lf 6272586616372495335436) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3375405) (lf 765688907835981836) (lf 155659)) (node (lf 990879889489084556) (lf 7114276875) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624729795) (lf 9150611975841031946284) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764448) (lf 9150666050922397696102) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1269899) (lf 3440993) (lf 8191264178321450680342) (lf 1269899)) (node (lf 99517413499043) (lf 123155503644696) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385788735498) (lf 1026919678201331764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016103) (lf 1130522263792844822) (lf 16712016103) (lf 16712016103))) (node (node (lf 5570256915) (lf 83569997447179) (lf 1071984265803923494) (lf 5570256915)) (node (lf 33538124898317) (lf 8486313007608072929308) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933972254741) (lf 918836584605384762) (lf 48933972254741) (lf 48933972254741)) (node (lf 13651122103079349665842) (lf 1130512369932877872) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18143619751945) (lf 14227767303) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187605) (lf 98967589650476) (lf 3557187605) (lf 3557187605)) (node (lf 14564368537) (lf 1008922871877861460) (lf 14564368537) (lf 14564368537)) (node (lf 7986733119) (lf 1071946880394756104) (lf 7986733119) (lf 7986733119)))) (node (node (node (lf 1204363) (lf 3522875) (lf 6125012668180596998164) (lf 1204363)) (node (lf 12819112095) (lf 1117015862219309152) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 131953475846196) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 1130512367248523272) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479093893) (lf 3457387) (lf 8191102050933888303130) (lf 112710479093893)) (node (lf 127005338427555) (lf 8412670144302153367576) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939109294114947140) (lf 12483117114) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742797) (lf 1130522264061280282) (lf 7315742797) (lf 7315742797))) (node (node (lf 83417800140907063963435012) (lf 11543085067) (lf 1071975471858253894) (lf 83417800140907063963435012)) (node (lf 130303739076749) (lf 7822257242551085383708) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 1026922976736215098) (lf 52232775721031) (lf 52232775721031)) (node (lf 9224480056518695862450) (lf 138004682801220) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 119307280490633) (lf 15436144742) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638710399027) (lf 123156845821996) (lf 34638710399027) (lf 34638710399027)) (node (lf 12765570287405265141786) (lf 117654858448982) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3252619) (lf 8191246156226359771144) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 7969732111551181389844) (lf 4630814725)) (node (lf 123705863954589) (lf 6862891440528599253016) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504384708614) (lf 8412634130898297126964) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 1130511268005314572) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 3375481) (lf 8560262115688654241824) (lf 1695889)) (node (lf 401445) (lf 1116976278525394968) (lf 401445) (lf 401445)) (node (lf 5436465227) (lf 126458065109076) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058031) (lf 1130494776941264932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670533) (lf 1080958477897957420) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040468655) (lf 954848888949997596) (lf 16040468655) (lf 16040468655)) (node (lf 9076798002144061571222) (lf 1008918473160212556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 16846274640) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957988797898440714) (lf 102263910252602) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004372998013082) (lf 918828888023990316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832803997) (lf 1117010363385987158) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 7231790286609372577804) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122439) (lf 3424599) (lf 8560262109091584475156) (lf 1122439)) (node (lf 3422904355) (lf 98966247473176) (lf 3422904355) (lf 3422904355)) (node (lf 15638143173) (lf 8486466143189543338036) (lf 15638143173) (lf 15638143173)) (node (lf 62129454243941) (lf 1130512368053829652) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473609) (lf 3383707) (lf 1071978768111484964) (lf 3288473609)) (node (lf 90067113590792198824411146) (lf 7527046286976412385308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461298487312) (lf 16643981402) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192074417) (lf 1130522264866586662) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 711652314142883974) (lf 1008905279020367883) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16174686353) (lf 1116978477548650524) (lf 16174686353) (lf 16174686353)) (node (lf 12691900403601495457816) (lf 1117004865827848268) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2056379) (lf 6124994647185017716744) (lf 2056379) (lf 2056379))) (node (node (lf 18143888187405) (lf 1008922871206674443) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248542897) (lf 963864885371519020) (lf 17248542897) (lf 17248542897)) (node (lf 122609909481630) (lf 1026943867457142880) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244315) (lf 6051252709085342334988) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548883) (lf 3522861) (lf 8560081960708442816524) (lf 548883)) (node (lf 2214846491) (lf 136347495645195) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 1080958476085968940) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214430691488) (lf 138000521404464) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 24740152582149) (lf 3391845) (lf 8560262110191096102934) (lf 24740152582149)) (node (lf 125906229502117) (lf 131951596797976) (lf 125906229502117) (lf 125906229502117)) (node (lf 113263389532298) (lf 8855473082258443518004) (lf 113263389532298) (lf 113263389532298)) (node (lf 16712081641) (lf 1130491477735243802) (lf 16712081641) (lf 16712081641))) (node (node (lf 14161191059) (lf 774704907143184412) (lf 8191264189316566958122) (lf 14161191059)) (node (lf 90673421238059478307651620) (lf 102265050841116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726246480931749908) (lf 8855392020763685584954) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007251) (lf 1130531061630828592) (lf 2007251) (lf 2007251))) (node (node (lf 5972893717) (lf 14362402902) (lf 5972893717) (lf 5972893717)) (node (lf 33538661720085) (lf 7896017206044386557996) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930329) (lf 1026937270387376212) (lf 136904298930329) (lf 136904298930329)) (node (lf 25636356158) (lf 7969741112153366380552) (lf 25636356158) (lf 25636356158)))) (node (node (node (lf 1597587) (lf 3309887) (lf 6051252713483388846100) (lf 1597587)) (node (lf 14966579355) (lf 1080989264223535204) (lf 14966579355) (lf 14966579355)) (node (lf 15369674949) (lf 7896044232040197341236) (lf 15369674949) (lf 15369674949)) (node (lf 107598678076771388835266596) (lf 1130525561388253192) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 7969903251635556663322) (lf 7527046280383705464964)) (node (lf 126455515504774) (lf 9150539907251877609496) (lf 126455515504774) (lf 126455515504774)) (node (lf 121509793849541) (lf 117661435084876) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194605) (lf 138004682457114) (lf 7584194605) (lf 7584194605))) (node (node (lf 99516071190675) (lf 954857684640038923) (lf 8191327257303536304202) (lf 99516071190675)) (node (lf 1062944631225090188) (lf 8486340029205837201436) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151174) (lf 9150666026733141884986) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958549) (lf 1130525565549002822) (lf 958549) (lf 958549))) (node (node (lf 972865490711134356) (lf 1106026) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 33539064422427) (lf 131952938975276) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869901) (lf 8486511197877514797142) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 8191327221019652587528) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 8191102047635353419796) (lf 13221568645)) (node (lf 123705863938201) (lf 8486204919017992585240) (lf 123705863938201) (lf 123705863938201)) (node (lf 15503777987) (lf 9150503893848021368884) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643239) (lf 137998105182220) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302663) (lf 3473785) (lf 8191102056431446442020) (lf 1302663)) (node (lf 860197) (lf 8855446045267516456984) (lf 860197) (lf 860197)) (node (lf 6375989323) (lf 14362034262) (lf 6375989323) (lf 6375989323)) (node (lf 131957436039342) (lf 1130512369127571492) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7822122132367603810436) (lf 12080701492) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 954848890023739420) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 1117004865827717196) (lf 1777753) (lf 1777753)) (node (lf 136356019618006) (lf 130856782831710) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 102814874558611) (lf 1008918475777507404) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124061) (lf 8855355984270085161004) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 1080987063388209242) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 7969660049559096819724) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3359067) (lf 6272586621870053474326) (lf 1122313)) (node (lf 15235063971) (lf 810731501850624024) (lf 15235063971) (lf 15235063971)) (node (lf 127557845958852) (lf 1008905279020679220) (lf 127557845958852) (lf 127557845958852)) (node (lf 7584161895) (lf 1130525562193559572) (lf 7584161895) (lf 7584161895))) (node (node (lf 9731940489) (lf 3506559) (lf 7453277330577507614758) (lf 9731940489)) (node (lf 102815948431523) (lf 8486276978811053899804) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 131956428636256) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464107210014896) (lf 1130500274902138922) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 963857191810515078) (lf 98963160465415) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3557187619) (lf 8855446047466539712540) (lf 3557187619) (lf 3557187619)) (node (lf 136903762043093) (lf 8412679184486756958292) (lf 136903762043093) (lf 136903762043093)) (node (lf 761917) (lf 8559964864919107715080) (lf 761917) (lf 761917))) (node (node (lf 85837127663781805736280076) (lf 1117009265149542484) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17181425840) (lf 1035922479141044268) (lf 17181425840) (lf 17181425840)) (node (lf 53332690018337) (lf 8855473106447699329120) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440925) (lf 6272631652368769122316) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1071967771384430604) (lf 1138821)) (node (lf 2080595991) (lf 1035951068658057312) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 112162266251316) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 1130484879457419272) (lf 7181492323) (lf 7181492323))) (node (node (lf 42334217674757) (lf 3359079) (lf 1071984264730181654) (lf 42334217674757)) (node (lf 1026919682631049378) (lf 7896125281440327368728) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388921925) (lf 9150666023434607001652) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630362445917470794) (lf 1130496975293464602) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 12013756563) (lf 10470121500) (lf 1071975470381858864) (lf 12013756563)) (node (lf 97318390292645) (lf 10469720092) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330671253) (lf 8855401027962940342330) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023635) (lf 1130514569895690302) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929301) (lf 737291) (lf 88520954929301) (lf 88520954929301)) (node (lf 134152566751380) (lf 8486313016404165951532) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133398212635) (lf 8855473099850629562452) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248952545) (lf 7453277314084833198088) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 872488965) (lf 3195205) (lf 7969714097152671875092) (lf 872488965)) (node (lf 8191210140627843104918) (lf 1117019160754192486) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 8486340042399976734772) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132901) (lf 1130485979237498892) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 253963) (lf 3482023) (lf 6494001599448057430048) (lf 253963)) (node (lf 2617548809) (lf 8486466127796380549144) (lf 2617548809) (lf 2617548809)) (node (lf 121509793800333) (lf 126457528238156) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177957) (lf 1130500274231050272) (lf 16175177957) (lf 16175177957))) (node (node (lf 117110136283283) (lf 94567328858156) (lf 1044953867785797712) (lf 117110136283283)) (node (lf 3288719399) (lf 7822338307344378200092) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631495) (lf 8412670172889455689804) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007253) (lf 1130522267282505802) (lf 2007253) (lf 2007253))) (node (node (lf 1269787) (lf 16107044875) (lf 1269787) (lf 1269787)) (node (lf 11584834534455804051498) (lf 837764094731173932) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510321693) (lf 8486529212276024311894) (lf 6510321693) (lf 6510321693)) (node (lf 3383707) (lf 5534689831825006821388) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 882786896194338836) (lf 11074183301)) (node (lf 10805780625) (lf 6641602569237720039448) (lf 10805780625) (lf 10805780625)) (node (lf 127008023044291) (lf 8412670159695316156468) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 1130488178797658132) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695903) (lf 3375485) (lf 8560054952304818077732) (lf 1695903)) (node (lf 7046832137) (lf 9150611964845915668504) (lf 7046832137) (lf 7046832137)) (node (lf 16040714443) (lf 14362165334) (lf 16040714443) (lf 16040714443)) (node (lf 62129722695761) (lf 1130531060825522212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309060) (lf 918833285130780683) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7583703087) (lf 8486466129995403804700) (lf 7583703087) (lf 7583703087)) (node (lf 66526963769431) (lf 8486529206778466173004) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 5460866824533992112136) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 837755303000948874) (lf 112157300195339) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1564735) (lf 8412670155297269645356) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 1117018059967332442) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227925) (lf 7453160222693544607756) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10268844169) (lf 3490139) (lf 8560009908611962896406) (lf 10268844169)) (node (lf 12013887651) (lf 810731502924365848) (lf 12013887651) (lf 12013887651)) (node (lf 127557845958792) (lf 1080962874132348980) (lf 127557845958792) (lf 127557845958792)) (node (lf 8121032805) (lf 1130493676490096662) (lf 8121032805) (lf 8121032805))) (node (node (lf 11879456905) (lf 810731504870522904) (lf 8560081975002093977638) (lf 11879456905)) (node (lf 837764100167843978) (lf 98966515908636) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14430150867) (lf 131956697071716) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011597586608) (lf 1130514568553513002) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1677910037) (lf 1080962874132037643) (lf 1677910037) (lf 1677910037)) (node (lf 12550840499) (lf 8855464061865049227292) (lf 12550840499) (lf 12550840499)) (node (lf 123709622509721) (lf 1008922871206723668) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056413) (lf 8191075019440519381000) (lf 2056413) (lf 2056413))) (node (node (lf 88521223397517) (lf 117654858416139) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 8412724198492798189612) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 9150666047623862812768) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211553) (lf 8191093036038052151308) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 1071947980174835724) (lf 286725)) (node (lf 88521223348365) (lf 125353654517850) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 8486529189186280128556) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 9150666049822886068324) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 352267) (lf 3318163) (lf 1071964473520586774) (lf 352267)) (node (lf 6778363941) (lf 116558433779736) (lf 6778363941) (lf 6778363941)) (node (lf 58829979607107) (lf 8855446060660679245876) (lf 58829979607107) (lf 58829979607107)) (node (lf 15638257893) (lf 1130512368188047382) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812111379) (lf 963853892201398296) (lf 8191327237512327004198) (lf 1812111379)) (node (lf 26941055131661) (lf 810733700873879580) (lf 26941055131661) (lf 26941055131661)) (node (lf 963886882651390098) (lf 16107044970) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 811091) (lf 130853293170730) (lf 811091) (lf 811091))) (node (node (lf 1677910025) (lf 12483387450) (lf 1677910025) (lf 1677910025)) (node (lf 1482805) (lf 1080949679992946716) (lf 1482805) (lf 1482805)) (node (lf 136904298930389) (lf 1117009263874228308) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007261) (lf 7453223270889304653832) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1204359) (lf 3440955) (lf 1071939184618553364) (lf 1204359)) (node (lf 6375858207) (lf 1080987065200279648) (lf 6375858207) (lf 6375858207)) (node (lf 14295802051) (lf 125356405981236) (lf 14295802051) (lf 14295802051)) (node (lf 15504007331) (lf 1130494775062216712) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293082253) (lf 3359083) (lf 1071944682579427354) (lf 95118293082253)) (node (lf 6912532515) (lf 7896161310237346398232) (lf 6912532515) (lf 6912532515)) (node (lf 51132727140421) (lf 123157785346106) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 1130514567479771162) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 1116978477548142603) (lf 1071984267817189444) (lf 46731190542357)) (node (lf 97318390243469) (lf 131951865233436) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834291348) (lf 1116994970223067194) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1859795) (lf 138004682752062) (lf 1859795) (lf 1859795))) (node (node (lf 119307280507017) (lf 15301927012) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120606745) (lf 116559775957036) (lf 8120606745) (lf 8120606745)) (node (lf 12765570287955625000986) (lf 1008923970718351446) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195139) (lf 882780299124572168) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 7305649324896429572116) (lf 2483134469)) (node (lf 87046200935750735069642768) (lf 136347495776267) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630687883331) (lf 7896125296833490157620) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003056068993060733092) (lf 1130496974353940492) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1187975) (lf 3473779) (lf 8191237162221244547104) (lf 1187975)) (node (lf 319497) (lf 1026904284635807768) (lf 319497) (lf 319497)) (node (lf 8707854107422429315212) (lf 14227816532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 1130525562998865952) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108257235077) (lf 94565113888779) (lf 1071978771601145944) (lf 117108257235077)) (node (lf 11879702699) (lf 8486421093999130017820) (lf 11879702699) (lf 11879702699)) (node (lf 135804653068439) (lf 8265105227498765598796) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147479) (lf 138003608223824) (lf 8121147479) (lf 8121147479))) (node (node (lf 85231410240267290920763402) (lf 16644137080) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 9150422824656682041388) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 8855473100950141190230) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 6272559594774731063308) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3490133) (lf 999880487445594132) (lf 188423)) (node (lf 1335331) (lf 8412490000317058220056) (lf 1335331) (lf 1335331)) (node (lf 15638143175) (lf 963869282344288308) (lf 15638143175) (lf 15638143175)) (node (lf 9076870068535266164902) (lf 1130500273425743892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731789) (lf 3506557) (lf 1071964474460110884) (lf 2214731789)) (node (lf 58826892337187) (lf 6641602571436743295004) (lf 58826892337187) (lf 58826892337187)) (node (lf 62128917192781) (lf 15435874394) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312604388730732592) (lf 1130512369261789222) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10256777031044682629126) (lf 98965106933812) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879686289) (lf 1035913683048022044) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865689) (lf 8855473095452583051340) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315284696) (lf 7969660047360073564168) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 33537319477275) (lf 963886877550231636) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325087) (lf 963864884297777196) (lf 12819325087) (lf 12819325087)) (node (lf 123160269340830) (lf 136347495776346) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326231) (lf 7305604284502109274124) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286731) (lf 3391789) (lf 8191120057635816423436) (lf 286731)) (node (lf 990878240020267148) (lf 131948912263179) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161600707) (lf 1035922479409578028) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397716005191840) (lf 1117024657037197418) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1400971) (lf 3490145) (lf 999881586957221910) (lf 1400971)) (node (lf 125905692565667) (lf 125354526933016) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 8855464075059188760628) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905372803301) (lf 1130525562327777302) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10134659219) (lf 1080947482513244184) (lf 8560081977201117233194) (lf 10134659219)) (node (lf 33538393350181) (lf 810733701947621404) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132995510293) (lf 7896161328929044070458) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023669) (lf 1130514568956166192) (lf 2023669) (lf 2023669))) (node (node (lf 2214797333) (lf 14228185172) (lf 2214797333) (lf 2214797333)) (node (lf 4094074917) (lf 6862999537914772619308) (lf 4094074917) (lf 4094074917)) (node (lf 136903762026649) (lf 8855446078252865290324) (lf 136903762026649) (lf 136903762026649)) (node (lf 25636552798) (lf 6494001586253917896712) (lf 25636552798) (lf 25636552798)))) (node (node (node (lf 1335435) (lf 3211583) (lf 7305604288900155785236) (lf 1335435)) (node (lf 14966595743) (lf 125351439925259) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 136351522422836) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280644) (lf 1130514566271811592) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 112711552966797) (lf 3506539) (lf 7453250302382673575962) (lf 112711552966797)) (node (lf 95668720124038) (lf 8486457120597125791768) (lf 95668720124038) (lf 95668720124038)) (node (lf 100344827939109294114947084) (lf 131953878499386) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742765) (lf 999883787524096026) (lf 7315742765) (lf 7315742765))) (node (node (lf 83418980732527781374738436) (lf 11543863340) (lf 1071978770393186374) (lf 83418980732527781374738436)) (node (lf 792728653582860428) (lf 7896044218846057807900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 8855464078357723643962) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007157) (lf 1130514570432561222) (lf 2007157) (lf 2007157))) (node (node (lf 119307817394313) (lf 15435874315) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638710399019) (lf 125355869110316) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810525) (lf 1080981565830021206) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 1071965572092706824) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 8191093040436098662420) (lf 9463472261)) (node (lf 10805829785) (lf 7822122132363240767512) (lf 10805829785) (lf 10805829785)) (node (lf 12027736550504854511622) (lf 8486421107193269551156) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731273252903) (lf 1130512367516958732) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302667) (lf 3408249) (lf 1071984265401270304) (lf 1302667)) (node (lf 3288637449) (lf 8412724187497681911832) (lf 3288637449) (lf 3288637449)) (node (lf 5436465223) (lf 14227947604) (lf 5436465223) (lf 5436465223)) (node (lf 131957436235982) (lf 1130496975964553252) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 117110136348821) (lf 1116987274648551468) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 8265096193911231774748) (lf 11745452199) (lf 11745452199)) (node (lf 9076770979996205891734) (lf 1035940071327088716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 1130525566756962392) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897410068490) (lf 1008908580441292858) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126002723126591642) (lf 8265060173910305767468) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832738461) (lf 1026943867054456922) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 7305577262904345001996) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3490135) (lf 1071978767037743124) (lf 1237127)) (node (lf 11208532131) (lf 7527082313574408159256) (lf 11208532131) (lf 11208532131)) (node (lf 14564237449) (lf 963869283418030132) (lf 14564237449) (lf 14564237449)) (node (lf 66527500755045) (lf 1130514567077117972) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957257) (lf 3408255) (lf 1071984265669705764) (lf 5435957257)) (node (lf 90068884532267570048622602) (lf 7822194192156302082076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716473473078771728) (lf 125359358771296) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 141303419363505) (lf 1130525563401519142) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7895918115861830975622) (lf 1008905281906409524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026328720) (lf 8412724189696705167388) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691900407449987498008) (lf 9150666036628746534988) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 958525) (lf 675614716265152520) (lf 958525) (lf 958525))) (node (node (lf 33537319477269) (lf 116555346771979) (lf 33537319477269) (lf 33537319477269)) (node (lf 17248542881) (lf 9150548925446248644652) (lf 17248542881) (lf 17248542881)) (node (lf 1843297) (lf 8855464099248444571744) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 6125039685380314759180) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 1071965572361142284) (lf 548899)) (node (lf 2214846487) (lf 136348770959450) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 1116987273641803820) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 138001997799494) (lf 1859683) (lf 1859683))) (node (node (lf 24740957921293) (lf 3424613) (lf 1071975468637028374) (lf 24740957921293)) (node (lf 125905692565637) (lf 136349643374616) (lf 125905692565637) (lf 125905692565637)) (node (lf 112163810721930) (lf 9150620987438333214772) (lf 112163810721930) (lf 112163810721930)) (node (lf 1117024664621465828) (lf 1130493676758532122) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10403111059) (lf 810733704162213916) (lf 999892582073499690) (lf 10403111059)) (node (lf 90673421184014633310388236) (lf 112160655638556) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 102762974726248130400518164) (lf 9150539925943575281722) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007219) (lf 138004682637360) (lf 2007219) (lf 2007219))) (node (node (lf 2214797321) (lf 14362001419) (lf 2214797321) (lf 2214797321)) (node (lf 93091568025196665124454420) (lf 810742496966901804) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711884953) (lf 8855464092651374805076) (lf 16711884953) (lf 16711884953)) (node (lf 17249018097) (lf 8191102041038283653128) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597603) (lf 3350935) (lf 6125039689778361270292) (lf 1597603)) (node (lf 12819095703) (lf 1117018061242564708) (lf 12819095703) (lf 12819095703)) (node (lf 14295801989) (lf 837768492777685044) (lf 14295801989) (lf 14295801989)) (node (lf 107598678076773038304034852) (lf 1130531058946473992) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7527046286980976582794) (lf 3408241) (lf 1071967772323954714) (lf 7527046286980976582794)) (node (lf 1035923583015338118) (lf 963853889181499416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 13690945612) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 1130493677161185312) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108257235091) (lf 963864884028997643) (lf 8560289160376162697290) (lf 117108257235091)) (node (lf 1062946280693858444) (lf 837755299711893532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151126) (lf 7896161338824648720460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958517) (lf 1130531063107223622) (lf 958517) (lf 958517))) (node (node (lf 972861642219094152) (lf 868363) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576115755) (lf 136350985551916) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869853) (lf 1008923971389489238) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 8560262102494514708488) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 7453250299084138692628) (lf 10000375941)) (node (lf 10805813393) (lf 702645111867277336) (lf 10805813393) (lf 10805813393)) (node (lf 14430101703) (lf 7896161325630509187124) (lf 14430101703) (lf 14430101703)) (node (lf 135805726957799) (lf 1130525561656688652) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433735) (lf 3506553) (lf 8560036937906308562980) (lf 1433735)) (node (lf 7046733833) (lf 9150593950447406153752) (lf 7046733833) (lf 7046733833)) (node (lf 6375989319) (lf 123159664394326) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317645164718) (lf 1130514568150859812) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7822230220957885309074) (lf 12080021515) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452263) (lf 8855392004271011168284) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 1008918473831350348) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 134706148130910) (lf 2039929) (lf 2039929))) (node (node (lf 6862900449933387776138) (lf 1026932871938015243) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094074925) (lf 9150503889449974857772) (lf 4094074925) (lf 4094074925)) (node (lf 6510338139) (lf 1117015860944044122) (lf 6510338139) (lf 6510338139)) (node (lf 3326223) (lf 8191020978444014092300) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1677860873) (lf 3391835) (lf 1071941383776059414) (lf 1677860873)) (node (lf 11476983971) (lf 8264952076524132401176) (lf 11476983971) (lf 11476983971)) (node (lf 118760544960648) (lf 1026919677798596660) (lf 118760544960648) (lf 118760544960648)) (node (lf 8121032807) (lf 138004682407956) (lf 8121032807) (lf 8121032807))) (node (node (lf 10805715085) (lf 3539327) (lf 792724799251415078) (lf 10805715085)) (node (lf 102816082649251) (lf 774704904928591900) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107619411) (lf 136354475212896) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587504) (lf 1130507971483648042) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1253401) (lf 98965107064884) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 9150593952646429409308) (lf 3557187603) (lf 3557187603)) (node (lf 119311441764505) (lf 963886875604074580) (lf 119311441764505) (lf 119311441764505)) (node (lf 1711431637323710524) (lf 7969687068957837836296) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85837127663780156267462668) (lf 117656804606038) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17181425824) (lf 94565114265644) (lf 17181425824) (lf 17181425824)) (node (lf 53332689952801) (lf 9150621011627589025888) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490077) (lf 7231862344203410636812) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1071978766500872204) (lf 1204357)) (node (lf 4228112411) (lf 1035951068926492768) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021381) (lf 116560312827956) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 1130485978969063432) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 3408231) (lf 6051252716781923729434) (lf 42334217805837)) (node (lf 1026915284114751620) (lf 918817892907712536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140427) (lf 112162668904506) (lf 51132727140427) (lf 51132727140427)) (node (lf 1630362445917470762) (lf 1130500273828397082) (lf 1630362445917470762) (lf 1630362445917470762))) (node (node (lf 14161240211) (lf 918820094950866972) (lf 1071984266475012144) (lf 14161240211)) (node (lf 97318390292621) (lf 123155772080156) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406084) (lf 1008908577555562554) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023603) (lf 138001460625470) (lf 2023603) (lf 2023603))) (node (node (lf 84122774184073) (lf 1138778) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098977826827436180) (lf 810742498040643628) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909905995) (lf 9150621005030519259220) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105585) (lf 7969786148149640167432) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 8191075026037589147668) (lf 1409359877)) (node (lf 1318945) (lf 131948912394251) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 837768493851426868) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474179749) (lf 1130488178260787212) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 385035) (lf 3506545) (lf 8191102054232423186464) (lf 385035)) (node (lf 7046750245) (lf 963853890255241240) (lf 7046750245) (lf 7046750245)) (node (lf 1062970472097464516) (lf 13691076684) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175177933) (lf 1130507970812559392) (lf 16175177933) (lf 16175177933))) (node (node (lf 86321931657349) (lf 1008900883591462956) (lf 130856379940944) (lf 86321931657349)) (node (lf 4228259887) (lf 7896125283639350624284) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631447) (lf 8486457149184428113996) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007221) (lf 1130525565817438282) (lf 2007221) (lf 2007221))) (node (node (lf 32437673631771) (lf 16107266160) (lf 32437673631771) (lf 32437673631771)) (node (lf 11584834534455804051482) (lf 8264979109117012951084) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241820749) (lf 1026938369899003990) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 5682263784414951669772) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 909808493958610964) (lf 13221666949)) (node (lf 123705863905425) (lf 94568200896536) (lf 123705863905425) (lf 123705863905425)) (node (lf 127008023109831) (lf 8486457135990288580660) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394310) (lf 1130491477332590612) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695919) (lf 3391869) (lf 7453277329477995986980) (lf 1695919)) (node (lf 860169) (lf 1035911484293300248) (lf 860169) (lf 860169)) (node (lf 14966972615) (lf 131955757547606) (lf 14966972615) (lf 14966972615)) (node (lf 62129454063665) (lf 138004682539044) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 954862086109429812) (lf 1237015) (lf 1237015)) (node (lf 7583703085) (lf 963856089278496796) (lf 7583703085) (lf 7583703085)) (node (lf 53332287348761) (lf 1026932872340865100) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775456473) (lf 5534689829625983565832) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 837756402512576650) (lf 112159515033676) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341807) (lf 8486457131592242069548) (lf 4228341807) (lf 4228341807)) (node (lf 123710025162959) (lf 126450951569498) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162391) (lf 7969669056758351577100) (lf 3162391) (lf 3162391)))) (node (node (node (lf 684626317392527492) (lf 3539291) (lf 1071944682310991894) (lf 684626317392527492)) (node (lf 15235113123) (lf 8855247886883911794712) (lf 15235113123) (lf 15235113123)) (node (lf 127557845942408) (lf 1116991671688183860) (lf 127557845942408) (lf 127557845942408)) (node (lf 8121098345) (lf 1130494776001740822) (lf 8121098345) (lf 8121098345))) (node (node (lf 11879587985) (lf 810731505138958360) (lf 1071953479477887014) (lf 11879587985)) (node (lf 837765199679471754) (lf 6862999529118679597084) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916739) (lf 136354743648356) (lf 14295916739) (lf 14295916739)) (node (lf 958563) (lf 138000118448170) (lf 958563) (lf 958563))) (node (node (lf 48929945346069) (lf 1116991672695062580) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148170915) (lf 9150611967044938924060) (lf 12148170915) (lf 12148170915)) (node (lf 16711885015) (lf 1026937269984641108) (lf 16711885015) (lf 16711885015)) (node (lf 2105589) (lf 8560009900915381501960) (lf 2105589) (lf 2105589))) (node (node (lf 121506840682651) (lf 1117010364392734806) (lf 121506840682651) (lf 121506840682651)) (node (lf 4765294659) (lf 8486511174787770613804) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517664) (lf 8855473108646722584676) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244321) (lf 8560027917512914272268) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 7231889365801174908940) (lf 548869)) (node (lf 720662262378037388) (lf 126453166162010) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 1026915280154820652) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961569) (lf 1080990361923174502) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 614411) (lf 3375457) (lf 8191246163922941165590) (lf 614411)) (node (lf 6778429477) (lf 117657945423896) (lf 6778429477) (lf 6778429477)) (node (lf 99739700883462732043010058) (lf 9150593965840568942644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803303) (lf 1130514567211335702) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812127763) (lf 1026904286984699928) (lf 8560289140584953397286) (lf 1812127763)) (node (lf 33538124898341) (lf 8264952078723155656732) (lf 33538124898341) (lf 33538124898341)) (node (lf 1744981) (lf 16643981418) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 138004682588202) (lf 811059) (lf 811059))) (node (node (lf 48929945346057) (lf 13691314252) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074931) (lf 1116978477548781596) (lf 4094074931) (lf 4094074931)) (node (lf 123709622493337) (lf 8412724220483030745172) (lf 123709622493337) (lf 123709622493337)) (node (lf 1941725) (lf 8191093033839028895752) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335431) (lf 3473723) (lf 5903651739295679725588) (lf 1335431)) (node (lf 10805829787) (lf 1117015861950873696) (lf 10805829787) (lf 10805829787)) (node (lf 15369543875) (lf 126455917625396) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 1130496974085505032) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 3391851) (lf 6494001596149522546714) (lf 112710479126669)) (node (lf 6912598055) (lf 954846689926742040) (lf 6912598055) (lf 6912598055)) (node (lf 59928820162629) (lf 125356808634426) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194667) (lf 84670247731226) (lf 7584194667) (lf 7584194667))) (node (node (lf 46732801155093) (lf 1116978478823964700) (lf 1071967775276744774) (lf 46732801155093)) (node (lf 130304007577765) (lf 136349911810076) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 1008908578226700346) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 1130512371275055172) (lf 1859763) (lf 1859763))) (node (node (lf 88520954912905) (lf 15301640203) (lf 88520954912905) (lf 88520954912905)) (node (lf 991257) (lf 117659287601196) (lf 991257) (lf 991257)) (node (lf 12765570287955624935450) (lf 1026938369496268886) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3219847) (lf 891787498379329544) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 7453223277486374420500) (lf 2483200005)) (node (lf 10625756950164884619280) (lf 1117024658312331376) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027664488512300269574) (lf 918833286070501428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003074083391570215076) (lf 1130500272888872972) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302673) (lf 3506547) (lf 7969903254934091546656) (lf 1302673)) (node (lf 860199) (lf 83569997987864) (lf 860199) (lf 860199)) (node (lf 1062970472097415308) (lf 123159530176596) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080994217999302828) (lf 1130531060557086752) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117110136316053) (lf 94567328989228) (lf 1071984269159366744) (lf 117110136316053)) (node (lf 11879702695) (lf 918820093004709916) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061571270) (lf 8412679180088710447180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974951) (lf 138004279394384) (lf 974951) (lf 974951))) (node (node (lf 85232590831888008332066826) (lf 918836587893719098) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004372998078634) (lf 7822338316140471222316) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101304989) (lf 9150621006130030886998) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 6493920523659648335884) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3539285) (lf 130851816472596) (lf 319495)) (node (lf 2885984291) (lf 774702705905336344) (lf 2885984291) (lf 2885984291)) (node (lf 14564253833) (lf 8265105214304626065460) (lf 14564253833) (lf 14564253833)) (node (lf 9076870067985174806694) (lf 1130507970007253012) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 3539325) (lf 8191264186018032074788) (lf 5435957261)) (node (lf 58827831877675) (lf 94568469331996) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502292496) (lf 868442) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192107241) (lf 1130514568285077542) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118207768879251) (lf 98962086723595) (lf 118207768879251) (lf 118207768879251)) (node (lf 16174686381) (lf 85769021243420) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769369) (lf 9150621000632472748108) (lf 66526963769369) (lf 66526963769369)) (node (lf 1121531563521933528) (lf 8191020976244990836744) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15944730714125) (lf 116557292978260) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844126878) (lf 8265105209906579554348) (lf 105015844126878) (lf 105015844126878)) (node (lf 123160269275294) (lf 1117024657037197402) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162395) (lf 7969687071156861091852) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548875) (lf 3457325) (lf 8560054939110678544396) (lf 548875)) (node (lf 990879889489035404) (lf 131950724382810) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235342531) (lf 8855473077860397006892) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564941984) (lf 137997837049864) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1663115) (lf 3514795) (lf 130851950690326) (lf 1663115)) (node (lf 125906229436579) (lf 126454038577176) (lf 125906229436579) (lf 125906229436579)) (node (lf 927853687049044106) (lf 9150611980239078457396) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175145189) (lf 1130531059885998102) (lf 16175145189) (lf 16175145189))) (node (node (lf 10403094675) (lf 1116976279532273688) (lf 909820588586516522) (lf 10403094675)) (node (lf 26941055082509) (lf 8855247889082935050268) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 8412670162993851039802) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056437) (lf 138000521101360) (lf 2056437) (lf 2056437))) (node (node (lf 1677893641) (lf 14227767307) (lf 1677893641) (lf 1677893641)) (node (lf 4094074901) (lf 7527082324569524437036) (lf 4094074901) (lf 4094074901)) (node (lf 16711950553) (lf 9150593983432754987092) (lf 16711950553) (lf 16711950553)) (node (lf 25636552766) (lf 7453232278088559411208) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 1597579) (lf 3244351) (lf 7969687075554907602964) (lf 1597579)) (node (lf 10671579287) (lf 125353654567012) (lf 10671579287) (lf 10671579287)) (node (lf 14295867589) (lf 7527109350565335220276) (lf 14295867589) (lf 14295867589)) (node (lf 107598678076773038304280612) (lf 137997836746760) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 6346382602072256233604) (lf 3539307) (lf 8191120065332397817882) (lf 6346382602072256233604)) (node (lf 1035923583015338118) (lf 954846691000483864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 136351925076026) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194661) (lf 1130525562596212762) (lf 7584194661) (lf 7584194661))) (node (node (lf 83418980840616371454885892) (lf 918828887084204043) (lf 1071984267951407174) (lf 83418980840616371454885892)) (node (lf 1062946280693907620) (lf 837755298638151708) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 1080966172667363386) (lf 48934106488855) (lf 48934106488855)) (node (lf 991349) (lf 138001997496390) (lf 991349) (lf 991349))) (node (node (lf 720660063086346376) (lf 15436177510) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638710399003) (lf 126455380754476) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321755) (lf 1117010363385856086) (lf 6510321755) (lf 6510321755)) (node (lf 3285391) (lf 8191264170624869285896) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 1071946881200062484) (lf 10000343173)) (node (lf 15100813471) (lf 702645110793535512) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768159698950) (lf 918833287144243252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400238713586335814) (lf 1130514566540247052) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 1433739) (lf 3424633) (lf 6494001601647080685604) (lf 1433739)) (node (lf 7046832165) (lf 8486511163792654336024) (lf 7046832165) (lf 7046832165)) (node (lf 6376005711) (lf 131955623329876) (lf 6376005711) (lf 6376005711)) (node (lf 131957436235950) (lf 1130500274499485732) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117110136283269) (lf 1116987273641295883) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226795) (lf 8412670146501176623132) (lf 12819226795) (lf 12819226795)) (node (lf 9076798002144061472918) (lf 112157300310092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 138004682965080) (lf 16712130775) (lf 16712130775))) (node (node (lf 87421711769747) (lf 102263910383674) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124085) (lf 8412634126500250615852) (lf 4094124085) (lf 4094124085)) (node (lf 1008927826794610844) (lf 1035951066443415642) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244303) (lf 7453151215494289850380) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3277145) (lf 1071984264595963924) (lf 1368199)) (node (lf 11476967587) (lf 7822230218754297856024) (lf 11476967587) (lf 11476967587)) (node (lf 15637979273) (lf 8855401024664405458996) (lf 15637979273) (lf 15637979273)) (node (lf 7047274597) (lf 81371712847892) (lf 7047274597) (lf 7047274597))) (node (node (lf 5436088337) (lf 3441023) (lf 8560054953404329705510) (lf 5436088337)) (node (lf 90068884532267569981440010) (lf 774704903854850076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 126458870415456) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 1130531060959739942) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963853893275631750) (lf 1026919677798285323) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1466419) (lf 8486511165991677591580) (lf 1466419) (lf 1466419)) (node (lf 123709622509781) (lf 963886874530332756) (lf 123709622509781) (lf 123709622509781)) (node (lf 893021) (lf 7969669054559328321544) (lf 893021) (lf 893021))) (node (node (lf 33537050976269) (lf 1080980466318344203) (lf 33537050976269) (lf 33537050976269)) (node (lf 17248428193) (lf 1008900880974168108) (lf 17248428193) (lf 17248428193)) (node (lf 53332690051161) (lf 9150612004428334268512) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293467) (lf 6272613637970259607564) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 8191264172823892541452) (lf 77978150488493595035746308)) (node (lf 4228128799) (lf 1026943867054456843) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 9150666019036560490540) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 16845283408) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217707533) (lf 3457381) (lf 8560289131788860375062) (lf 42334217707533)) (node (lf 125906229436549) (lf 837753099614896152) (lf 125906229436549) (lf 125906229436549)) (node (lf 113263322349706) (lf 1080962874132480052) (lf 113263322349706) (lf 113263322349706)) (node (lf 59930564976683) (lf 1130494776270176282) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 12013723795) (lf 10470088732) (lf 1071984266072358954) (lf 12013723795)) (node (lf 90673421238057828838834188) (lf 116558702215196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 117112149942421) (lf 963872580879171642) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056439) (lf 1130511271360757822) (lf 2056439) (lf 2056439))) (node (node (lf 5972959257) (lf 14362435670) (lf 5972959257) (lf 5972959257)) (node (lf 99517816152213) (lf 8264952087519248678956) (lf 99517816152213) (lf 99517816152213)) (node (lf 9150593986187843240088) (lf 9150611997831264501844) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17249018081) (lf 8560036922513145774088) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7305631310497920057364) (lf 7158066364012550996100)) (node (lf 14966579351) (lf 126453166194790) (lf 14966579351) (lf 14966579351)) (node (lf 15369543813) (lf 8264979113515059462196) (lf 15369543813) (lf 15369543813)) (node (lf 125909316706469) (lf 138004682309640) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046286980775231620) (lf 3441009) (lf 1071975468905463834) (lf 7527046286980775231620)) (node (lf 3288653861) (lf 8265105198911463276568) (lf 3288653861) (lf 3288653861)) (node (lf 121509793849485) (lf 123158993305676) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 1130494776672829472) (lf 7315693613) (lf 7315693613))) (node (node (lf 99516339626131) (lf 94564040146951) (lf 1071978770661621834) (lf 99516339626131)) (node (lf 1433647) (lf 8855274910680699322396) (lf 1433647) (lf 1433647)) (node (lf 122610110881991) (lf 954875277229064268) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040053) (lf 138004682817606) (lf 2040053) (lf 2040053))) (node (node (lf 972865490711134344) (lf 1138794) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638576050203) (lf 7822257251347178405932) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 8855446079352376918102) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 8560289124092278980616) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 1071961174851436564) (lf 11074117765)) (node (lf 123705863938193) (lf 8855139800492854706200) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503843527) (lf 954862083089530932) (lf 15503843527) (lf 15503843527)) (node (lf 131407277777095) (lf 138004682342412) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695879) (lf 3187075) (lf 1071947981785448484) (lf 1695879)) (node (lf 401417) (lf 1026904285038542872) (lf 401417) (lf 401417)) (node (lf 13893198023) (lf 125358687682646) (lf 13893198023) (lf 13893198023)) (node (lf 131407076245678) (lf 137999715794980) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7822230218758660702340) (lf 12080734260) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 9150539909450900865052) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 8855446073854818779212) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147497) (lf 138004683014238) (lf 8121147497) (lf 8121147497))) (node (node (lf 711654513434574986) (lf 1026932874555457612) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4094074909) (lf 954857685043019820) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 125351439925338) (lf 6510338135) (lf 6510338135)) (node (lf 3178773) (lf 8559955859918876213260) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9739988966106397196292) (lf 3440987) (lf 7969714098252183502870) (lf 9739988966106397196292)) (node (lf 12013854883) (lf 8412526029114077249560) (lf 12013854883) (lf 12013854883)) (node (lf 127556637982856) (lf 1035926877187555380) (lf 127556637982856) (lf 127556637982856)) (node (lf 66528037642341) (lf 1130488178931875862) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456909) (lf 1138695) (lf 7969786164642314584102) (lf 11879456909)) (node (lf 783720904639398026) (lf 8855211860285916020764) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107586627) (lf 126459138850916) (lf 6107586627) (lf 6107586627)) (node (lf 1153054011731837104) (lf 1130511270018580522) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18143619768341) (lf 98963160465419) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840803) (lf 8486529180390187106332) (lf 3959840803) (lf 3959840803)) (node (lf 15101272279) (lf 8855401042256591503444) (lf 15101272279) (lf 15101272279)) (node (lf 2105595) (lf 6125039683181291503624) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 1008923973335646294) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 140750240481440) (lf 1080958476085837868) (lf 140750240481440) (lf 140750240481440)) (node (lf 53332555800657) (lf 1080987063388291168) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522845) (lf 7453223273088327909388) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1071984264059093004) (lf 1335429)) (node (lf 6375596059) (lf 123154362876000) (lf 6375596059) (lf 6375596059)) (node (lf 11953868503918561476612) (lf 117659824472116) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15369789635) (lf 1130488177992351752) (lf 15369789635) (lf 15369789635))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 6125039693076896153626) (lf 80999653353768227677749252)) (node (lf 1026919682161262724) (lf 8265060162915189489688) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921869) (lf 116560715481146) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630362445917274154) (lf 1130507970409906202) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 7748434236364146507923) (lf 963856091224653852) (lf 999906875724660804) (lf 7748434236364146507923)) (node (lf 95119232770189) (lf 125354795368476) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 1035930175722438714) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056419) (lf 1130522266477199422) (lf 2056419) (lf 2056419))) (node (node (lf 119307280507029) (lf 15033491552) (lf 119307280507029) (lf 119307280507029)) (node (lf 134152566636692) (lf 9150395803058917769260) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232909840411) (lf 1080980466318524500) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105569) (lf 8191147077034557440008) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 1071944682176774164) (lf 2483101701)) (node (lf 53328528777241) (lf 131950724382826) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182341) (lf 8855274923874838855732) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497435301) (lf 1130491476795719692) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 253959) (lf 3359091) (lf 7453250305681208459296) (lf 253959)) (node (lf 401447) (lf 8855401009271242670104) (lf 401447) (lf 401447)) (node (lf 990904631520952460) (lf 131955086458956) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175177901) (lf 1130512368859136032) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339658901) (lf 1008900880973791243) (lf 130856782643280) (lf 99516339658901)) (node (lf 3154468903) (lf 918820091930968092) (lf 3154468903) (lf 3154468903)) (node (lf 118211661586583) (lf 954875278302806092) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1130531063375659082) (lf 2023543) (lf 2023543))) (node (node (lf 50029725442067) (lf 16643981319) (lf 50029725442067) (lf 50029725442067)) (node (lf 11584834534455803985946) (lf 8486340038001930223660) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6241820701) (lf 8855464093750886432854) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 5903624713299868942348) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 8191264177221939052564) (lf 13221798021)) (node (lf 15100813465) (lf 7527046284777389129752) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 954862084163272756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 1130493676355878932) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 8560081973902582349860) (lf 7600842271574581133446)) (node (lf 1400875) (lf 1080947480969691160) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 136353804124246) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792527921232) (lf 1130496976098770982) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10256524826167014998022) (lf 954862082686615563) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11216124826914795126800) (lf 9150548916650155622428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882073) (lf 8855464088253328293964) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956185305) (lf 5903624711100845686792) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1286173) (lf 1080976068271767563) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 954857686116761644) (lf 4228341791) (lf 4228341791)) (node (lf 123710025162911) (lf 1080990361923141722) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211543) (lf 6051225687487578062860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138699) (lf 3211615) (lf 7969741119849947774998) (lf 1138699)) (node (lf 1351717) (lf 9150395792063801491480) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8412724202890844700724) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 1130496975025029142) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 792721505079361672) (lf 10201653272) (lf 8191246172719034187814) (lf 792721505079361672)) (node (lf 1417261) (lf 7527082315773431414812) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 15435907174) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 1130522265135022122) (lf 958547) (lf 958547))) (node (node (lf 18143619768329) (lf 1116991672963498036) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 1035913683316555804) (lf 12148170899) (lf 12148170899)) (node (lf 14564384921) (lf 1035944469373599828) (lf 14564384921) (lf 14564384921)) (node (lf 2105581) (lf 1071944681371467784) (lf 2105581) (lf 2105581))) (node (node (lf 86322065875085) (lf 123154362794074) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1008900881645305900) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738600452128) (lf 9150621013826612281444) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277089) (lf 6494001588452941152268) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 548871) (lf 3260715) (lf 7453250294686092181516) (lf 548871)) (node (lf 990879889489084564) (lf 9060565082) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235326147) (lf 8855464070661142249516) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564942040) (lf 1117019159479009382) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1155211) (lf 3408225) (lf 1071965573032230934) (lf 1155211)) (node (lf 55528894341157) (lf 10201284632) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 8486529193584326639668) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175145191) (lf 137998776270870) (lf 16175145191) (lf 16175145191))) (node (node (lf 3422773267) (lf 1035911486239457304) (lf 1071978768245702694) (lf 3422773267)) (node (lf 24741897609229) (lf 8412526031313100505116) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 136355548954736) (lf 46734814781461) (lf 46734814781461)) (node (lf 679987) (lf 1130507971886301232) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 13691347020) (lf 5972893719) (lf 5972893719)) (node (lf 3557187621) (lf 9150666010240467468316) (lf 3557187621) (lf 3557187621)) (node (lf 16711885013) (lf 8486511196778003169364) (lf 16711885013) (lf 16711885013)) (node (lf 1153058959936815324) (lf 8560027915313891016712) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 1597575) (lf 3506491) (lf 6051225691885624573972) (lf 1597575)) (node (lf 10805829783) (lf 1117015860944044043) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 12080463924) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139264581) (lf 1130507969201946632) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 112711552868493) (lf 3441003) (lf 7969741122048971030554) (lf 112711552868493)) (node (lf 10847144907794593103878) (lf 8265096191712208519192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 126456320278586) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742821) (lf 137999044706330) (lf 7315742821) (lf 7315742821))) (node (node (lf 46732801187861) (lf 810742500255236140) (lf 130855171915846) (lf 46732801187861)) (node (lf 130304007577741) (lf 7527109337371195686940) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775721043) (lf 8855446063959214129210) (lf 52232775721043) (lf 52232775721043)) (node (lf 1728691) (lf 1130525565414785092) (lf 1728691) (lf 1728691))) (node (node (lf 119307817394325) (lf 15301959780) (lf 119307817394325) (lf 119307817394325)) (node (lf 1531963) (lf 11543461932) (lf 1531963) (lf 1531963)) (node (lf 12765561280206010400794) (lf 1035945568885227606) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227907) (lf 7969885227341442498568) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3260747) (lf 738671708118220820) (lf 4630683653)) (node (lf 10805829789) (lf 85772107743256) (lf 10805829789) (lf 10805829789)) (node (lf 12027736546106338197510) (lf 8265060178308352278580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074085041038983332) (lf 1130507969470382092) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1433745) (lf 3252619) (lf 8191264183819008819232) (lf 1433745)) (node (lf 7046750217) (lf 1080947480969560088) (lf 7046750217) (lf 7046750217)) (node (lf 1695823) (lf 125358553464916) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 138004682506272) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516339626117) (lf 1080958476085461003) (lf 1071984269562019934) (lf 99516339626117)) (node (lf 12819243183) (lf 9150503880653881835548) (lf 12819243183) (lf 12819243183)) (node (lf 8191327264458147414166) (lf 963882477557563468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974935) (lf 15972868176) (lf 974935) (lf 974935))) (node (node (lf 85232590957989897477251082) (lf 102263641817146) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004372998078618) (lf 7896125292435443646508) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 1080981565830152278) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 7010429357724455305228) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3359063) (lf 8191327227616722354196) (lf 581639)) (node (lf 2886000675) (lf 8855211858086892765208) (lf 2886000675) (lf 2886000675)) (node (lf 15637995657) (lf 8412679166894570913844) (lf 15637995657) (lf 15637995657)) (node (lf 1908841) (lf 1130511268542185492) (lf 1908841) (lf 1908841))) (node (node (lf 2214731785) (lf 3359103) (lf 999889283538616356) (lf 2214731785)) (node (lf 58827831894059) (lf 6862963500321660567580) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396716465226540220432) (lf 16107044954) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192107185) (lf 137999850012710) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118208171548823) (lf 1008905281637974068) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833297) (lf 1080949679992815644) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691792317210438565912) (lf 1080976068272013388) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1153058410180968664) (lf 5903633718300100444168) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 33537051025429) (lf 1008922873824018516) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819243169) (lf 8412679162496524402732) (lf 12819243169) (lf 12819243169)) (node (lf 1008928926440472734) (lf 8486529217773582450784) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195163) (lf 1071941383104970764) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3506477) (lf 7453277316283856453644) (lf 286739)) (node (lf 1302559) (lf 136348502523994) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 9150620983040286703660) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564909216) (lf 137999045009434) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1155085) (lf 3375461) (lf 8191327228716233981974) (lf 1155085)) (node (lf 99517413499013) (lf 10201415704) (lf 99517413499013) (lf 99517413499013)) (node (lf 927853687049044106) (lf 1035926877456089140) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712016101) (lf 138004682424342) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013707411) (lf 774704900767711243) (lf 7969903260431649685546) (lf 12013707411)) (node (lf 33538124849165) (lf 9150395794262824747036) (lf 33538124849165) (lf 33538124849165)) (node (lf 102762974726248130400632852) (lf 954865382698156090) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007267) (lf 1130525564072607792) (lf 2007267) (lf 2007267))) (node (node (lf 48929945329673) (lf 14228217940) (lf 48929945329673) (lf 48929945329673)) (node (lf 3557072917) (lf 7822230229749414133804) (lf 3557072917) (lf 3557072917)) (node (lf 15101272217) (lf 8486529211176512684116) (lf 15101272217) (lf 15101272217)) (node (lf 210014640521278) (lf 747672310303211528) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1335443) (lf 3277119) (lf 1071941383641841684) (lf 1335443)) (node (lf 12819095707) (lf 1080989262411497483) (lf 12819095707) (lf 12819095707)) (node (lf 15369609413) (lf 7822257255745224917044) (lf 15369609413) (lf 15369609413)) (node (lf 107598678058756990325784612) (lf 1130522262853320712) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 7526974222789667537028) (lf 3285391) (lf 1071950180137648154) (lf 7526974222789667537028)) (node (lf 126455045701766) (lf 8855392002071987912728) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114897932) (lf 116561923440716) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194637) (lf 1130531060154433562) (lf 7584194637) (lf 7584194637))) (node (node (lf 86321931657363) (lf 918828891312324652) (lf 999910174259544138) (lf 86321931657363)) (node (lf 1062946280693907596) (lf 8264979100320919928860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 1116994970223198266) (lf 52232641372183) (lf 52232641372183)) (node (lf 958565) (lf 1130522267014070342) (lf 958565) (lf 958565))) (node (node (lf 7969714099905612644488) (lf 868359) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33539064487963) (lf 11543593004) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241869909) (lf 8412724221582542372950) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 999873890375827464) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 6494001592850987663380) (lf 11074084997)) (node (lf 10805813401) (lf 8412417942723020161048) (lf 10805813401) (lf 10805813401)) (node (lf 14430036163) (lf 8855355988668131672116) (lf 14430036163) (lf 14430036163)) (node (lf 13208400238713586335782) (lf 76973666336780) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 1695883) (lf 3449251) (lf 7453232293481722200100) (lf 1695883)) (node (lf 303113) (lf 1008889886529028120) (lf 303113) (lf 303113)) (node (lf 5302214727) (lf 136353669906516) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317645164718) (lf 1130507971080994852) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 6641530511650192507012) (lf 1116987274916986924) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 8486457122796149047324) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 1080976068271882316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 1130531064717836382) (lf 16577781975) (lf 16577781975))) (node (node (lf 102815008792731) (lf 112159514902604) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124077) (lf 918828889097732140) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 123152416637018) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 666609716033650700) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3342681) (lf 5903651740395191353366) (lf 1630343)) (node (lf 12013838499) (lf 7896017195049270280216) (lf 12013838499) (lf 12013838499)) (node (lf 15638143113) (lf 9150548929844295155764) (lf 15638143113) (lf 15638143113)) (node (lf 66528037642343) (lf 137998642053140) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 3473791) (lf 7231916401692590342182) (lf 5436219409)) (node (lf 102816082665643) (lf 8412490002516081475612) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 15033253984) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837160) (lf 138004682555430) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 963857191877664902) (lf 1026919680415924276) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3959857203) (lf 1008892085552283676) (lf 3959857203) (lf 3959857203)) (node (lf 14564384981) (lf 8265105231896812109908) (lf 14564384981) (lf 14564384981)) (node (lf 892989) (lf 8191029983444245594120) (lf 892989) (lf 892989))) (node (node (lf 85837127663781805736280084) (lf 1117009264881107028) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12752126112) (lf 1026915279752085548) (lf 12752126112) (lf 12752126112)) (node (lf 53332690018385) (lf 1035951066711900256) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375389) (lf 7305631306099873546252) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 8560199054298754662412) (lf 1106053)) (node (lf 6375612447) (lf 1026943869671735392) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 102266661453876) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181475939) (lf 1130480481410842632) (lf 7181475939) (lf 7181475939))) (node (node (lf 24740957888517) (lf 3506533) (lf 1071978767171960854) (lf 24740957888517)) (node (lf 810742502000967812) (lf 7822338305145354944536) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1679437) (lf 1116991671688314932) (lf 1679437) (lf 1679437)) (node (lf 58830516477995) (lf 765696606900404250) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161207443) (lf 10469212171) (lf 1071965574777061424) (lf 14161207443)) (node (lf 90673421238059478307602444) (lf 117658213859356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311307415701) (lf 8412679170193105797178) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023651) (lf 1130512370872401982) (lf 2023651) (lf 2023651))) (node (node (lf 5972893705) (lf 1106010) (lf 5972893705) (lf 5972893705)) (node (lf 134152566751396) (lf 8412526040109193527340) (lf 134152566751396) (lf 134152566751396)) (node (lf 52233044189259) (lf 1035944469642133588) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105593) (lf 1071947979906400264) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1089541) (lf 3178821) (lf 720657309608706068) (lf 1089541)) (node (lf 14966841503) (lf 1080990363735162982) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 8412553066105004310580) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132933) (lf 1130484879725854732) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 253969) (lf 3457393) (lf 1071984264998617114) (lf 253969)) (node (lf 319525) (lf 8412679151501408124952) (lf 319525) (lf 319525)) (node (lf 130305886871693) (lf 125358016593996) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 1130496975696117792) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525670547) (lf 94564040146955) (lf 1071984268219842634) (lf 117108525670547)) (node (lf 3288719403) (lf 9150422815860589019164) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881943) (lf 8265096220299510841420) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007269) (lf 138002265931850) (lf 2007269) (lf 2007269))) (node (node (lf 972865490711117960) (lf 16107233392) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 32439015923739) (lf 7896044227642150830124) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321741) (lf 9150593984532266614870) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 1071984263790657544) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3260753) (lf 7453367392674450538516) (lf 13221601413)) (node (lf 15100813469) (lf 9150287705672744402968) (lf 15100813469) (lf 15100813469)) (node (lf 15503909063) (lf 8265096207105371308084) (lf 15503909063) (lf 15503909063)) (node (lf 131407277777063) (lf 1130485979774369812) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433759) (lf 3219847) (lf 7453250307880231714852) (lf 1433759)) (node (lf 860209) (lf 8855464059666025971736) (lf 860209) (lf 860209)) (node (lf 14966972619) (lf 126458199326806) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 1130525563267301412) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957683957892) (lf 918833289090400308) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 963856088204754972) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 9150593979034708475980) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121032793) (lf 138004683096168) (lf 8121032793) (lf 8121032793))) (node (node (lf 837756402579759242) (lf 1035940073810214988) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094009373) (lf 8265096202707324796972) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 1080989262411497562) (lf 6376087639) (lf 6376087639)) (node (lf 3195157) (lf 1071938084570038284) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10268778629) (lf 3473755) (lf 8191075027137100775446) (lf 10268778629)) (node (lf 15235080355) (lf 8486313005409049673752) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874094915720) (lf 98963160776756) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7584161893) (lf 1130491477466808342) (lf 7584161893) (lf 7584161893))) (node (node (lf 10805715081) (lf 774702701744422923) (lf 8191147093527231856678) (lf 10805715081)) (node (lf 837765199746654346) (lf 9150359765465805717532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6107586579) (lf 15301689444) (lf 6107586579) (lf 6107586579)) (node (lf 1153054011731804336) (lf 1130512369530224682) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 13745439023113) (lf 98965375500340) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840787) (lf 1026906484061798428) (lf 3959840787) (lf 3959840787)) (node (lf 136904298930391) (lf 9150548947436481200212) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056429) (lf 7969714090555602108424) (lf 2056429) (lf 2056429))) (node (node (lf 88521223397525) (lf 117656804737110) (lf 88521223397525) (lf 88521223397525)) (node (lf 17181311136) (lf 1116987273641672748) (lf 17181311136) (lf 17181311136)) (node (lf 53332287299617) (lf 1117015860944126048) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 7969732107153134878732) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 5903633724897170210836) (lf 1597573)) (node (lf 4228112407) (lf 123152416636939) (lf 4228112407) (lf 4228112407)) (node (lf 11953940561512599404548) (lf 12080332852) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789603) (lf 1130491476527284232) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 7305631313796454940698) (lf 81000833945388945089052676)) (node (lf 8412526040113556504708) (lf 8855355973274968883224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551710789) (lf 117660227125306) (lf 59928551710789) (lf 59928551710789)) (node (lf 13355929156955920744490) (lf 1130511268944838682) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1220629) (lf 1026906483658555403) (lf 8191327254005001420868) (lf 1220629)) (node (lf 130303739125925) (lf 126454307012636) (lf 130303739125925) (lf 130303739125925)) (node (lf 9002984002601856041108) (lf 102261695660090) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056403) (lf 1130525565012131902) (lf 2056403) (lf 2056403))) (node (node (lf 88520954929289) (lf 15033171979) (lf 88520954929289) (lf 88520954929289)) (node (lf 434201) (lf 102266124582956) (lf 434201) (lf 434201)) (node (lf 50033349713947) (lf 1117009263874359380) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 8560081958509419560968) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 6493992585651732906004) (lf 4630585349)) (node (lf 53328528777233) (lf 136347495776263) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670172895966150788) (lf 9150422829054728552500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041039229124) (lf 1130493675819008012) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 882793493264105504) (lf 81605370723245044590002182)) (node (lf 3288653833) (lf 9150548914451132366872) (lf 3288653833) (lf 3288653833)) (node (lf 1062962225558880396) (lf 136353133035596) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676941) (lf 1130514567882424352) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525703317) (lf 1008900883859898412) (lf 130857453813840) (lf 117108525703317)) (node (lf 4228243499) (lf 8265060165114212745244) (lf 4228243499) (lf 4228243499)) (node (lf 135804653068487) (lf 9150539935839179931724) (lf 135804653068487) (lf 135804653068487)) (node (lf 991351) (lf 138004682850378) (lf 991351) (lf 991351))) (node (node (lf 50031738724379) (lf 16644104312) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584825526706189451290) (lf 837764095804915756) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241755165) (lf 9150611998930776129622) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 6051198665889813790732) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 8560199058696801173524) (lf 7231862348606289805445)) (node (lf 15100813457) (lf 7895981166252251250712) (lf 15100813457) (lf 15100813457)) (node (lf 15637995717) (lf 8855392017465150701620) (lf 15637995717) (lf 15637995717)) (node (lf 8781695141208057757862) (lf 1130494775867523092) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187857) (lf 3441021) (lf 1071953479343669284) (lf 1187857)) (node (lf 32438747504683) (lf 1116976278525526040) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040845519) (lf 15033172058) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792527921200) (lf 1130500274633703462) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 84023517438318590189256710) (lf 954862086377865268) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702701) (lf 1008892084881145884) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 9150611993433217990732) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854497302812360920) (lf 6051198663690790535176) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 18143888236565) (lf 1080976070084001868) (lf 18143888236565) (lf 18143888236565)) (node (lf 1432179320012783646) (lf 8855392013067104190508) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123160269340878) (lf 1117019159478976602) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227927) (lf 6125012663782550487052) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106507) (lf 3244383) (lf 8191102048734865047574) (lf 106507)) (node (lf 6778298403) (lf 102264782405656) (lf 6778298403) (lf 6778298403)) (node (lf 58829979623499) (lf 8486511179185817124916) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404901) (lf 1130500273559961622) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1204243) (lf 10200743947) (lf 1071967773129261094) (lf 1204243)) (node (lf 26941055131685) (lf 7822230220953321111580) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 131956831289446) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 1130525563669954602) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 12482723847) (lf 2214797335) (lf 2214797335)) (node (lf 12550824099) (lf 8855473069064303984668) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043033) (lf 116555346821204) (lf 136903762043033) (lf 136903762043033)) (node (lf 2105565) (lf 6125057697579801018376) (lf 2105565) (lf 2105565))) (node (node (lf 121506572230805) (lf 123151745499147) (lf 121506572230805) (lf 121506572230805)) (node (lf 5570650179) (lf 8855446056262632734764) (lf 5570650179) (lf 5570650179)) (node (lf 12986944727638820388896) (lf 1080989262411546724) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227943) (lf 7453232280287582666764) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p41664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ac2929186908f235441d41c98996019c10e80bf0f921f343d087a910a220fc27285d10889001e78983031caa080c7398103066e0bfc76d80550106001c79f91bb09663cd47a48067099607247aa821d0fd7071405f87ad8fce121e46b87ca839346ec26b85e504a2180c91040079e260c0c72a82031ce6040c24b8337010e020c7a484c9000e491c7aa8487108e1eb43f581c905ca093c562448781061da4243848505ca0ff454a8f3504a246d2003c1c50fce1fac3d287ad0f96211c05f800709090b8616f83e71e2603bc7a442df816e02f47828ec7249224e40628237046608bc7aa8e8f1d6248ec0bf8bb92482041403180830ed2229405f82df05c2070c68f87e50ba61e843fb8242914b041403188a4a42f03742638241017e490c3fb52158ed2467e04481d6977348fc0f080871ca924e63ba8769126b0f941a383f6914b1f243e587cd0f421e943d487f70fce1f7c12181c50ba2057a400c22f24391f6608581688faf1f8445788008543235c3eb40b7816e1da490a83e4816f0a8449c8935016e02f4782871f0e2a031411b8233045e08a47aa8e8f1d6204145dc8f3f23763cd42a7852f17c51e7e47488bc817b1da404580bc882f02348cf42a18ef21dd438f8715046e08cc11782291eaa3ac42eb85d30b3a3cfc8dd854f0c1a2f9214cc8eb03832374452412d8ed2491205ec34d05ed02de9248ec7016e3ac410c8e8f00d6083c90b8bab025a02f40cc8168817b1c8438680bd073205ee14c801d054102f63b487210e1a02f2096c2191d1e1da4390870d003600bc085829b017b3b6c1cd8285172607045c540b7a4923b1c10780bd017202dc90b8bab0ed202240eb81db03ee07740fc801b005e03fc0898e731caa3a3c020809d0f821f143d087a90f3e1f6414d8edb050a09fc094812d002a05ec0bb84171e9a38d42358f28a493083c3b4821104263ac474780892489491e3b48221043a3a3c75892458226076a921c8d50f912ee67588ec7247e48ec04087690b3a2fcc5dc82e7038a1f9c3d287cb017e49060768f48a47f07740ef81e11ce6395491ec053015948ee26984d1245f3cd48dd8f3ea44b1da406880d307c9485e90a922f24721da41f282290eee1dd438e870d07ee485c1b592250d1a18fa91cc769246f031406383e4a42f1da4390870d07420e944958b9f174e2e2452d8399026204f457281d9242d48d6036923386a248c613582aaa45f1a3c3ba87150e1a1d82916c8ef116f1b7c3dac7b5116d48ae3bb871d0e1a013c0288644a4531cfc3c6915da2ba1d62913c01f00660a5a912c42f084a304c5fb894f17a6124c23f8f3e8f67239c47687b90f6622c444e86df057a193a911c0f906d5487e3bc871f0e1a487a910d17f08e603dc03d521f8862146a90ec769243702240ed521988be3d5a90bc1bf1d6148561a883471e26484e15e8eeea4230974531520f8e7210b42e3851aa41b1ce42b88762a41709d413b8728a3ab172c8ea52098e6a161c344875e8f6f1edc46952078b7208f42fd5205814a1312901c1bf03dd480639f878e902f237440b51f18ee617f48f888daa3ff47cc2fd51fda34200d28fdc5fb0e6213bc444885f0a1d47e609e873506f20e628fbc6910ddd47d62fc91f390ba47c646e8886a3471ce427c85730b9204fc28e48198ee6468c40c51ef8e720de40a28398a3db1d342bd91eb8f2e47a639a87629183230438451e78fe2217e467885ea3cb1cd4342874b0ec1478e43c888d104d478642d887191d221c28efc87111d223228eec2570c21219e4748866a3b71da41e383c906fe0bd28ecc8cf1031475e1b4836101b9475612980a50411474e38e870f22ed47461a582f4906f171c35f84370975107627884f7083a005441b88d50f3d473e3c586dd11ce23a445851cd8eb2472e2fc91c9919a233c44451c78e6e18fc3c2851aa38b09bc13683caa3870f1c1e5808b04da0d3417a51c180d203e403d51bf8efe170c130822907e146f61ca810f029d1236204848ca377023426a8409092946e639d83969acb0664085814e9ab335648dc86690cea35928dccd6b0cd6358a6accd5f1aba19bc6ac47678f2a1d9a8dbc14f005e0a721e5c769079546d626d82350a8217828d9c0c901b209828d8c841235f22bc3f051ad86f20e5a8d5c22b0bc946a606780d50069469e3978633234b1dcc44991a3919e237a8d0c26f04e21ca28cfc4d7092946763a685dea33701bc3af874b0e9a11728ccc6ef0df20d248cbc4df01b946563cb8766a3271d2c3b244e9899213a28c8c0f7044e067c130518f821605428c6c5c30989462e2c68766a3131cd43b35187888a13948c2c83b23072354428518182620a2401a454d86921b4a246c08d09aa12322a3c54d0e32151a8bfc7750ef218422f1ce2b0b3a38c22efc5e301b2177a8bec4ff0a021c9c388839722f70a541468034a2f31c7c38891778b961e1a8bac5b108fe1aa48b9c5a122e31dcc438916f91d223628b6c6a908fe1a728b5c8cb1123237444851698622459e3b9880d117223828b2c71f0e221b0c8b1c5c30f0d45862d8847f0b4d457e2d685a2a2bb23248adc8e911cd456608d81d4a2af1c8c38c86610cb645561a982aaa2a7454c6c585551b69454e2ac855f1ae9454627d84fd0069453e2c48a7aa29b09cc1a582b2a29716b42e8914989e616823acc72d0eb1) (ReplayFast.packedGroup 6 0x6842a241d983b248c44798769135e26cc67289b507b60f747489233256205cc127824b04ba075c6778e590ba600ec75685e5098e3a9c07592c3817e1ea63d48074a56348cc0ec8a8f2562396409681831cad4ac6547818d246748cc4da81d90ed2387470c812d044a386c0eb824f02f22a3a919c9b503b21de438687210ed21c7c07b9233049e092c0d58b2103ae0e6428e8e59184e049c665523393621de438687210e3e2a3c03d804f00a248ac1cd852119ee309c6658285024a3972748d23311e5076647987691d22022408681d903ee48ce3ba92bc9d2323cc1ec877507e223cc1ec8e91246638744d882c3059e3a4c7548e94a4671dd40d283f29d2323cc1ec87751d2239d454781831c3a01a4026807b01f203dc1fa47af818a03443d74e9180d6042c0b4816d044e08d47488ead24663a9c2f98ceea54f0ff422252338ef21dd42ba860aa4631da465447b78f6e218a754c345246123ce3b48ca9256226c438687210e2a1da438f88f3184e0e5c1cc8059253e48cc9538e951d360b0c1a38e1d07ca47040d4819b046e3aa42a48e751d5a14ac66c48f3879a0dbc1dd8829106a23cc1d08d0525860e7c54752c38e1a1c543ba87630afe164466c92b919dd4ac64da87750ed23a7495883f3073e0894547824f03ad4b06475887391ba21ca466c8cf11994afe74e812d1d014af61ec83f290d721ac44688f090bb237442e52bb8eea0fca95cc7470baa1e3a959c0890ed24aca95bc22f07c94ad61a183f0a5670be417b802f01ae4872958c0890e1a1c843ba8769184e0fcc1cc8225021a076a957c77507e104b6116812ca55702243b492aaa55b02243b480390076391c73292ab821a07f40ec51b581e646d2954c17d02ee396c9208e3691cf23a44739200a47f03dc91f52a7857a3a522f1c5e31c394a9619b83391db94a2626984d125114a8e1658ec8a54303c4933529f821a200291ec0c5019648f294ed29d253e38dc0ef8e3aa53f07a40f08e58a53b396c74881e51c794a6e36a86d125331a1c37c52978d9a1b5436b84c706b94a56078807aa5273be48dd8ef6a523231c3ff528f9cfa3984712928d82ee05723dec8c70f794a2e71591bb1c514a2677291bb1dc54a1e03180bf242e058a942c5250a5e17a4775481f91d2207a941c0d907c94a068dd8f2ca4ff235c3e1516f8e121dcc8b788bca4fb49e43c7527b8e5a480493cc77322de239a3dcc7b911ce1e3a93bd15b111d49d6796926f1e851e7e31687090f3e223a939c055015949c612b83f6a4df136c928526d8422078405f809f24d71f2446a87c0a4d3015c0585267810e012c05652658ef2012c026820aa4c7210c3d8c0bf0f621f4a930c7cd017d497e05f84470f9a4976463883ea4b73c043ab8efca4b301940338ee2a4af0ff4223444d87fa14bc2265255805e0bea929d2411d7149462a085e8a49f3c2c8dd8f08825b0224096524da3763cc2924c76924910d761ae80bea497093c03d524984520f923d7c04d00f502de3ba80b70f5d204e40980bea487231c3ef52178fbe231c3e648138f9e46bc0ae47af86a2485a1aec7d106ba1ebc40952138102020c74c51b5810e080c91e47a9a4861eea05bc22907ed001e3bb8769000e1ea404391b50f4a0d4405b832d04e60bea05bd1b50f4a0f9c763924900da3b6c3d480b705a20b3c7ab8e35009601ec0b9846d08ce11bc7a48f291e6a3d3407684cb07f617dc033835100da0ac43248245088e211c3fb47a58f4a46d63d4800706463c4c90991b5248f035c0689230a36b1ea400383231e26484c3d4800706463c4c3ba83f705aa46d471a524584320572920c1f9242948fe0cf807aa36b1ea402a8069010e02dc390871d0e2a1c341a8826b01ba01ec15681a508aa0e6432d8683053922963ba83f68fd701a403d47a98f52032c91f47a99caa001c17083e71d8e038c1a3807f0eee1ea478283310fd648fc0688237046608bc7aa8e8f1d620784452817302fa05d48da48a580c648ec92488a5017e0cf41558eeea47f001c1709221868e485e3b483e4a36b39cc71a805923811fae3bb80070f520cc47828e5505c20f9c76380e324920d1c03f80b7003a0094017826b10023bbc7588065067a07843f5921702e601ec0c98e348fd7395400382e107ce3b1c01788011d6207843d48f050eee0cc41358eef067a019401980e3249201fc06c8237046612547aa8e8f1e7e48ec082859d0fd51ea600382e1068e1da418c82fb04e61e9677782b71db50b863bb8769065e0ccc045834d05bd02de00387770ed203040638363016e0cbc19982df84da0bea05bc00706c61dd407983f6800f02f478280b705be0f9c78983031caa03cc05e8f0505be0f9c78980b70606395404382ff1db6015491280ad040639cc0fc8eb105c2077400342e180aa05cc0c6807b1c69001e05b80bd1e0a0b7c1f38f130606395404382ff1db6015405682031ce602c419b82290106040c17080071d1e018c10c815d0fba1f7c3d287a90fce1f340e280bf230e3cfc3d0c4c91e91001e17080b7017a3c1416f83e71e260c0c72a808705fe3b6c02a80ad0162125c19b8229244a020c00391871e7e16747aa8f49236a14943d085411e691e8626483fd00ce111441d87a110a20d6c27351b584ae177a8c3c497237612cc79a8f291e92019c26583fb03923d5426b85e50bd2)) (q (ReplayFast.packedGroup 6 0x18405f87cb11ae20140df9247265e07743e488d510a203140658e49247a3acc7608e3d015e125c2724eb3a5ea0d749689213263e083c0308eb9264202fc3e488d50f7605f403a426586ba4b4497a92131d724c8498f820f00c202fc3e588d7100a06fc3e688c7248e4cbc0de81dd0fbe4cb411a85df0a4a09947598e771cb64a260bb815e9d67077c9988e5684cb4bd41ae92d12426083c91e93311c7a3adc1328eb2a47b39f471c8e7904cb48f41329288a66301840be815ea65f078475b8eb304ca0c1c174532d9d724c7c97a835d25a2484c1078061264202fc0df9247037a07743e588d7100a1e8c1ec80d901a2032c3bc870d0eee1c7c11c932d03be0784739810b1c924cc499793330a36109c24a80350982098c91e801505fa0ff41748ef8a667042c3868721072e055a998c70d0e42042c0ce8e49072e053a997c0d9018a032c24880af1c9a16747294e4986ba4b4475c9321263e4bd4909820f01ae034402d805326523922996ceb91d8d491e923835ca6574bd41ae92d124264c7c10780611d724c8405f87cd118e20fc06b80d1264d4ca603080bf0f9a231c41f83fb264f111c32482b0a64b00741565323a5ea3ac2990c33f1e094c7e75c84cb1e914c060be93009d7311041ae80d9019601c49748eb9099e132c79b931d892a100c23a4eb981b2035c36886d70daa19241ae92e925ea4b44909820f0196018475c82db1e023d1419f80bf0fa61f3427388c7092e20fc248844707fa3cf2988c0610896111c29283fd0bbe4c423e9c85510b2231c419883f0fa6111c05f83f907fa0cfc939c4951df1460e2f991829d730d7497492f51d720b6c7574eb9905e036406b86d10daa19241ae92e906ae083c16d8f21045208cc11b8eb91d1a3d3c082806102fa14bc939815e905f0d7441780d901ae1dd43bb8f130da24ba437c531b87ae45ba452c33f076a004400981cb09060bb2417c35d01b2035c41786d125d2229298bc2d91e6522963ba87770df120be1ae80b71e460d7496880b70f62229497a835d25a2484c10780611d8e4b841158f55247602fc3e788af105e0f7a988c0d90196018479d91bb092a3cc41fc8446a61746ec79d53078a5e4a1a788cf35099e3cfa76cc7c9017d1ec697b833b1de50d761ae82270f624c1c75a47b18f624c4498582bf058e3c3c96c8f4e9d933c4432a8f088f634c5c06c80d726221b441ae822726164bd415f82b9058e3ae47628ed901ce1ec42668f0c8f634bd49888ec501020d7411380d901ae1b4475c8ec9041e01843d8931a9d8b3a6c96c8eae9d733b1475c531b81b2035c98886d10dae0d74113930b1db24bac7864ed981b2035c36a87790e3a1c543ba876925b2198476c860d1e8a46ec96685f31e7a3c042ce9319876a346a98bd31106ba08cc15f93169d934c441ae82331d920d0419c93179e0e4b641638f209d934c441ae82331dc20cfc19d8edd1dbe4b649668eed05a63b22988c35d04664c4498aceef06823c8a988d31106ba089c119930b01ae032c3b48eef1d8e3c8c7aa93151e0a0bec13682b91db54c5697a8eb10102083c030923b017e1f2c46b88050fce036406280cb076a099c17482fd1772070c0e380110b3a3cfc8dd84911e6a125c0e48f48a49b493479d531384da0ae476b531186ba089c987c0e701d63b02986c0eb1d0d0d761ae82c31cf54c2e1ae82351cf60afc1638e7f1d1a3a3c96cc0d901ae4b62981c82d26050d76161835ca493237445fc8bf0e113b0e78f92491d854c2613383b525130bf4174435da6123ad41158eeb2512035c9248ee125ea3a54040820f01b2032c03087691dde1b4436b930b1dba0bdc17e83651dbe03a419d835ca6174bd474a80d726123ad49248ee1076a1da4125818314fd4c261619307914a3bbc06c80d70da21ba416d8eec914b08ec452530585fa48f2981c3b507bd4c06082808103861fe63f487e7118e235c3ef87f902be090c97fc5250bd6177a97ec6490da94bee78292cd1db54be60308074a5ef0cfc19b8f06a5eb089411792baa5e7036406b84cf1e623d54978c6590da94aae01c803b1c824aac72f403f80c200fc03a52ef8cb24ba476882d31e654bb632482aca5d717cc27552e981b2035c32b86d49d8b3b143748ec6a5cf1da4972c347256d490e92187e8890f005405f84870f453b3637486cc85bf1da47668ef101160b7a971c3490da94b869708eb0a59b09b496652e1876a3c123f6c21b01021fb296fc26d065d4b764198842a5b7021c3b4831b05ed4b6637486d08fdb0f7c0e1883111061fb2935d26b017d4b5e13682968f5b0ed405f87ad0385460e05f84eb23061f2296ac3490ddd4b4e77883b51e0d4b460458820a59f10948bd52cd8ed2022c18c82f8a5970ed40e14e5d80c203849654e37807200ec72e8e372466398a965c09d00ea1ef63de87c4a59304140ae52c7876a0ba2962c5ad09e617442d14ea980da3aa2958c08305d13a4636387750eee1bba0c7c18f030a395a410c7691d211fee46e882083af490c3fd418981121da40eb8779243a0434106808f025a4aa472b81891ced49ce3f088af1082112a3e3c8330f8d48ce04380f5064649ca3d8c7b110b13a46139834b05f5294e5298121024a2d42529caad024e294a72cc70d0e420e624d9c23b07e526be1a282aa91e71dcc46588dd11b50f7638a871f0a9e) (q (ReplayFast.packedGroup 6 0xba2769c59d06ba3b4c04684d9004e1252986c06b037a000c3bc87750eee3b4c19f930d011a46ec26c8491092a037436886d5092e00cc00f83f908063b5626280a701ea1be432b867f05363b5498fcee326230afc7844ed5a5de3b5415c8ee6a61b167410e808100c23cdc07584cd017e1f243e688d5118e214441f930d0da21b5436b8649261e3cac978865526214c3e26680eb00c213ac2e8844aa61b02042ce8f3701d6087403084cd017e1f34463883f0f96235c40287e70f92235442887bb00d6000c06780c909ba3cac00982e924e6070c07f80110002111403a92ed8a4a05cc0b5401380c2098c0098267088e4bb4772527383ba1de43bb82fd24e602b40598057097549ce79b84cd1c9a026c2e984e49da716741ae93051da64a4a0dec1bd24e60d5498f8f1ea4e7000c3b4931f03930f9478f41bd837a0204939808d09b2124424a849707f24c3419a83551e36072471f530d8eee49cc04684d909221de424a8403098a009c9875273837a167498641bd8b3a1da41da81bd004a008401380d301aa0bec939531f8ed20ed477f808b10420d3c989c2fb26263baa988cf3d058e3b92987c0030eea1b4406e86d5253303d494c530d80061da478c930b86aa0f9297ac2c31dc906f62ce8769076a4bd471b808b10420d3c17d826d037a4c163b4930181160d3c17d803309b212520dec1bd1dc94bd61da8ed38b3a000c3bc87770ed20d7404684d90922125424b803307f2100c2628ed325de3bec1a782faa5df02040e4c0eb03913b4e3b483350676037417d80f51de10d763b48ef9011620841a782fb1dca09b40dec2b91da5000e97a800301d63a9c06b80d906ba000c07581bd25d33d24923d2f11e591fe67aa852f1d1d06f60de800304cb03ac7a441bd8e3e06f41158715044e11042a78229000603ac1ae92d1261a3bec13287691e363d0c1da852f1a2909960de800301b20d74974822b088203ac07080cb00e23d0c728859d1e6e12442598474837b4c3c001c35d25ea036406b8003037a3a849789322837b000c97a835d25a2484c10780d901ae01840de8265044e08a411592cb248e02fc3e588d70fce4bbc9788f051d1e1fe479152ef9d063bdc78b87f9820a0ed40e542658ff2099411a8237037a4bd41ae92d12426083c03092ef1d1e3c8c08283b503961fa476388c702fa1f7c96452ef8ff20d74799d2d11e091fe606b80d906ba099497892ef0ff10996001835d01b2035c7998265000e4b2a132cf3306ba000c92381bd25ea4b44909820f00c202fc0038264a47b0184002807484cb1f2c46b88050fce484c1078265038e3c141da8f2284cb083c0628f051d8e3c8c5dc83b505fa072c00782e8837b000c0de822b04ca3ae2733ce8b0b3a3a12132d2f506ba4b4490980d701b2000c0de82292596083c030822b248e02fc3e488d510a2032c36892f10dae3cc4796859d09ce099479541bd80060d7410780d901ae399c11b8235037a4bcc3fc92f11e460ed47478ec700c24c023fcc235046e000c97a835d25a2484c10780611d7a3a0c91e810502fa1fe2979d2d11dee4bc478252cba5960cfc78b92f11e454b2e9688ef31dee4bc4990523d9d063bdc78b8105259506f60de92ef00061e8491747a7918e1e9a0dece67046e0d7496892ef037a20be9908f22837b399c97792f506ba4b44909820f00c202fc3e487cb0f9a235446b88c70fee20143ef8ec7037a06fc0ee8235105e4bd41ae92d12426083c0ef81e1247a05f499885250bbe17ac122523d9cae38e4919923ca5df0774001882f06ba036406b86d525e23af40f08e4b24664bba733d2f51cce08e40038f3386ba000c06c80d725d24bc416d8f329ccf0d74001924725a2399a923c0d901ae491c91d8f3125e64c2a923d2f11e6213347964e679c6e08cc71f833f25ea484c1078061017e1f2446a88511cce3ae67aa859d245d399e001835d01b2035c36892f10dae3cc475e92eb1e5938fe78b8f1f2376167478c4e37a526167477f40039d72001c0018eb91e45000e98f8eb925ea0d749689213041e018499080bf0f96235c3f38e370006089c71f8e5ba4264b840e581051d1d392606c80c501961de43bb80ad0166007c02b8495097538fe71b8003049a4bd41ae92d124264c7c10780611d724c8405f87cd118e20fc06b80d10562192422585d7262138de75c932280070d749688eb91e0a000c97a835d25a2484c98f820f00c23ae499080bf0f96235c3f383b51c6e070a132c4970921000e97a835d25a2484c98f820f00c23ae499080bf0f96235c40287e7018a035c06880cb03ba000c132929d1c7a0ed499481cb001e040c1748e6705fa015c0564e3d9d6e077c730426580064bd41ae92d124264c7c10780611d724c8405f87cb11ae1f9c13283b5039638de008932a84cb077497a835d25a2484c98f820f00c23ae499080bf0f92235442887bb105e03140658efb1d6e0784721923300a602bc7658497007a139411e80748007077497a835d25a2484c98f820f00c23ae499080bf0f96235c402882f06ae06fc923932f04ca000c01e8e371d9638fc98282e884cb4bd41ae92d124264c7c10780611d724c8405f87c911aa1eec3bc877504ca183411a8e3d1c9239dc72d8eb382ee01d2724c1df1d66395a71ec7750ef2099430682350bd60d7496892f524263ae4990931f041e) (ReplayFast.packedGroup 6 0x17ac272928085d720841da801305d6131c99992311e5601bc98b8f3f25e30d4c9785317898e000c3b48ee513060afc79f84e91e1548c641082eb076a120491844e98e3a1c541a486d10daa4cdc99c42eb85d6208419f80810436018405f87cd118e1f7c3e488d510a2004c00189cd0bd214940c2929309d20994795926f1d094a4e00185e50bd60d4c97886d524ea3c2432b9316830b000c4e685e90a4a018479a93450a6a04140af81851e9949d61a292470da21b5c27544e98026000c4e685e50bd617a42928821067e020410d8061017e1f3446387df0f96235c40287c911aa21441da85cf267a099c176847f04ca4d1494993470d961b5c27492751d0d4d1e15f82c71d914a4e1a49292a68b3cd49378e8e84cb086c0408264a527273403080bf0f92235442880030ed24a4c9a18f3500de260c99b53438da21ba41638f44a527000c4e685e50bd613924e6c4db09be3cd2175c0130eea1ddc4e6929305d63cfc26f933b86a64bfe36886d50cae1be2175c821067e020410d8061017e1f34463883f0f96235c40287e70026000c452933b05d54a4e4e692ff13952736410833f0102086c03080bf0f922354428801300064d0c1a282eb1e7e137c36885e50dae3cdc2f584ea85d701b4410833f0102086c03080bf0f9a231c41f87cb11ae20143f387c911aa21441da801300061da4452929324ae20ec2228649092e11fc24e8525264a273417585e905fa032426f80b11ca94d0e22080130e3a1c5497f8f3f09be4d061a486d10daa4ce63748660a5ff208419f80810436018405f87cd118e20fc3e588d7100a1f9c3e488d510a20ed400988a52526000c030883b088a11fc29282ed0bd2099c26f8eeea527000c03093391e67137c7a4483b80c2111497f84e49043086c00980810ed23ccc04684d7092a00cc41d929310424c1417d8343230d4a4e23e929309963bea41dc00309ae17a4292808d092a0fe401991bb07b201843b4883b10424c1417d9315068602fc3e688c7107e4c7c99fc061088920ee00184d70bca17ac046849507f2124424b847d25264cfc41d88d510a2139477d533f8006018499c533d80060184771926f09b639ec2f481050a4a14d40af81851dd14cee06d93398bd2149422253378ef21dd426d85e90bca037429a80fb0c213cce00992a71e0a022c4108eef1e664cb6782808b10423bbc15c92faa54f000c26f85e50bd64cb4968835325e21b4477b93350dae4a9c41d88d510a213ac77d532d8006137c96d932f265a4cd49949298a66b4ccc79584c91e594cce26784cb1e6d4cbe19d83411dbd4cb600192db0436020403080bf0f9a231c41f92a7263e137c2f4852504360204937932904ca39f2994c7750eee0d3c36886d50caa1be2953c00309be17a42928061254e0d7296dc4df0bd214942f2821b01021de438e87150eea0d2436886d50dd21984037926f0a6a184407d80dd01163be476e8efb1cfa0d042648265820a4a1a01ec34325b5004e009803d1ea906f607380e901d63c6c78683e71d8100f60098f23002606f401e821d0102099419f923b00c202fc3e487cd11aa231c428883f23763cd491d8f4900c202342eb85d3088a13941fc849709254bbe7709269857e3c1a01ec013007a3c8e0038f229db70b0c76e403d837a023401e80db066a124424a849707f23b6c9688e3725de3bea76dc03d1db60d0c00991879dde3cce15f8f129db7004c782403d80263b6c799803c9db703a407080eb1df63c3496d8e50807b004c1ec9315037a48ec10e808100c202fc3e488d50f8200f20e4c039014100f6046808100061da478282f705f60bf4019826d09263b6c24b9187007a028472a41bd8026167479f4013802606f404691bb09b2124424a8f31092e0fe47a181c9099603ac36886d50dae19242739185261906f600981bd03930d241a9932a837b004c7a180030ed206f49348eff2652086c0e4532b9e1e0afc775532980263cec00187692646072292bc4c900c2495a991c6d50c921324075808100c20cfc05f87cb0f9a235c46387e7100a20fc452930d1e624bc432a8eeb058e3d3a986c061088d49a6009876901164c320dec0131e763d0c0018769037a0722793c2db1e9d06f600984dd1e620ff406480cf099203ac0de808100c2086c9898eff067e02fc3e487cb0f9a235446b88c710a2201441f84470c921b3436b84e7092e11fc24c849d05d63c9c72982fd24d14c4e3b4930d90424c4a722c0e901c2391294ccef124e70afc76e4ebf860245ba009c01306a60d2419a80db019a16744e591bb0922125424b83f91d7d3b5642884e69d7f3afc769cee7057e3c3275fd2ef263d272e9128f0a8027000c3bc87750eee3b4c36886d5002602342488495004e100c06e92990989004e76986d50da206f4009859d00061de43ba87691e323cdc93983e71daa183475f85f3139549ce3ba87770df23c2c32b9225857e3b9276ad22523ad3b4e009859d00061da426c83e51e31004e00187790eea1ddc769833f002602348dd84d90922125436886d5092e00cc013801f07f2100c76a80dc80273b4c19f930d0b3a08740de808100c2399c79b810501d6133405f87c90f961f3446a88d7118e21443f38805107e1ffc0e180130da21b5436b8649261e3cac9788ee504ce0a9a009cf37099a03ac06780d501921374795801324e6)))) (q (q (ReplayFast.packedGroup 6 0x4c2600293091e920d249a18ee6a61300149848f48a627121434a86970f1216fc084810726354c2606d821b000a020403084d909ba3cdc7738f2d07fa0d0405f87cd118e20fc1758446904306840b742eb8c92192c36686e91e890016175800510424d4479152db907a1f1e46b884485d70014009800305d6131c26584c91cf248ba175c21b000a004c040800300c20bac2f485251cf24c5405f87cd118e20fc3ef87c703094936045834301b93d3e04684908f8f01843e34e798ed24a041a4806f23764cdc96d8e5b876a2722175c00509be4c5477780810436018405f87cb11ae211440287e709be136c26b80d500260bac7958e791cb61212175c0810436018405f87cd118e20fc3e588d70fce1f2446a87bb0026000c99683b5039603fc0088001020a111403a92ed1d1d00161758ed1000a0b0c7704ed1899a13249264005800a3d3c768522181f603727a7c21b0026020400180610ed24a041a486d10daa01bc36b836705863bac76e833f076a02fc3e4845711aa34544288f258baa13aa1b3c76901160bdc1b380dc9dd303ec130400585d6001478b84dd1e450016175801300c20014768c2c31ddd392e3e588d7100a1f9c10d8081245e4cb445287cb11ae21143f3821b098e03240678013010248bc9968485076a125c24c849d038e3ca472a81dd00ae02ba002c21b098e036c06780810ed2136426e8f2b1dc60d0405f87c90f96235446b87c10fce20144228e79090a00144528ef7007a0bdc72582fd014139e61a080c9019e020424b8499093a3c94725803d00ae3bdc98480b09cb7086c04088a51dee0ae49668ed085d7110417592811e4611041759281262a132c00980810372000c030821b017e1f2c3e688d7118e1f9c41f87c70a4a39e407d8ee9011a1254013803101ba0d0c0b88e5a9dd31f34463883f0996004c774930d0f96235c42280811eaa3cfc7778529090a192c7a684991eae11a47944ee987fa3cfa73cc441250238f63ba87790c1a004c3b48f551d8e4cb42f993188f8f11141fc83fd26823cfa175c2eb1e3e3b8410e8f2301b6132c009808100c2136478c83fd0f8e495c324864b0d9a1ba479047c7907a20fc46b88c7108a1f3424280bf093a0cf41aece47007a3bca175c4cb0102000c030821b06ba4c5405f87c90f96235446b87bb0fce38f42928e7905d61f1c0b9819900ea00ec73942eb81aa004c00182ea9cf3020410d8061017e1f2c46b87e701b6033c00981b91cb64c4c966852f1cf20ae473d4e3d8f9a231c41f87cb11ae1f9c10d84cb002602040308843888a00440e583b526590d7610d80db01aa033c2658081000601843b48e3d06ba149442180bf067e0d047758edd0a5e14a417d8e7b1dd200bc0d0816a90870d742928e3d09b2036c2658441000601c43e587cd11ae231c3f3883f037a4c3432486cd0dd2214c3e381a108f11f1e06a816e86bb136410d80db019e132c04080610ed23a3405f833f06820d7476e83fd007a0bdc2228e4105fa210c24e87c703913a3603087cb0f9a235c46387e7107e06f42224e3d89b2086c2658013010201843bc87750eee183471e80bf067e0d041ae8eeb1dba3ad401e85f30982390424e8d489c7b136406d80d50996004c00180610f961f3446b88c70fce20fc0de8445261a149432486cd0dd20bac429c8530c963bac2978e7a90a73d3c2978e8c85d705c410d80db019e02043b4802f01fe042c17d81cb038a0ed471e41bd8436004c040801107fa072c1da835c80270bac0de80129077000c9104013a69220ec17580131e46000c3b4835325e2214a9adc5750a95004e17580131e454d661a383e4a5df02fc90b815e8027004c41d935126924bbc9aac7750eee0d54764c6d10daa1be4333865526663b22977c2eb25dd4d4600185e925020d2422b86d4a6930bac9a4935126aa02dc78d535585d64d54791535787f20ff49a08f36a6ab4d44220883b05d64d4c1aa8f1aa6a71c7438a86d10daa1a1c33053518026000c41d85e50bd617a429282eb00c24d44791933f86a64cfa9a8d3490026000c41d85e50bd617a429282eb1e464d36030933f06aa4bba9a4c013000620ec2f285e905d64d249a2934ca69f1da410883e51d754d363bc8775269715d4308534985d6018441d8013000617a429285e50bd64d241a28f23267f132c36886d50dae192499f5349888220ec17592811e454d161f38f1aa683023424a533f88964cf68c284eaa6670afc771485387ca3c5a41dc2eb0026208626f8f228f8700e41fe849d013e1f143e188c711ae20fc429883a85d7004c00182eb01be03a407080eb1e1a3944043882126664ce49998f2d00de13a47a4533389b63cb2410c2eb01c203ac728808701d23c3406f800310424ccc99cc06d068a0372999c44125023d2298bce51007a3bea988cf05007a3952940c71d0e2a4d02410c2eb01d63ccc00942eb8026000c175847d09ae1794410928124624bfe3ba8777267648ba940c08d0026135c24a91bb0006009c771928109d24c42940c47d245d2086410801300060bac26b85e50eea1ddc2658f4925020d4c91892fea503023426b8495004e000c2748ed2a463023424a8403004e12443bb834501ba03d48c6482185d6023400984d7092a000c2f28491092e0fe42f4852510420cfc040821b00c202fc3e488d510a21f34463883f267e) (q (ReplayFast.packedGroup 6 0x4b4c76f932f1a3e4d1c05f86970d9634743e586f90e8a235c333864d0fce226c0e588dd0212041c45f4185800a061416f8e79816e1e9216fc185265a0614791818505be4b44417808100c202fc3e588d7100a1f9c00287750eee1bd47898d219e0a0ed469042df800a461c0c2c2df000a1dd43bb818506aa4a6a0c2c00505be06f4001818504364d0c2f485e50a4a17ac9a641bd8eea1ddc99d4185800a0204030818525ee02fc3e487cb11aa235c3dd87e7100a06f450083b51c970afc7704a01800a004c04080610eea1ddc3b481cb1a42000437c80750d220e9469141bd8102018400292f7017e1f34463883f0f96235c3f387c911aa1eec16e801300061da496989c7039603fc0088001020a111403a92ed1cfd06160028185037a4cbc19c8ee0837b061416f808100c202fc9399305069e4bf40de4185800a3c1c7789305069e4a9c0c28f0e85bf2804996800505be4b4450080b70eea1ddc37a8f13105e020403080bf0f96235c3f388051e0a34841da8f229a43004c040876903963484007835b05d1280606d80030ed2137c50083e52685280606d80030ed20f945004e159e1e14bc73f4a0189b2137c16f80c901b6035406780050026020403087750eee280497b80bf0f921f2c0de88d511ae192442887e70d9a4c9436b86f909d6139c24b8e151e763c7c24e83b51ca6071c0ee80ae9c2b17bc9848f1d1e3212642348f149403136426f82df25a2036c0028013010201843ba87771de63bfc7788ef906760ff405f87cb037a3a3446b86490a5221143668efd090a1be424c84691de90b7e00282df230d122615f8eee85bf001426f82df043a4caa16fc4df000a4cac00282df05ba1224952833d1dbd122616f80db09b200144e492f50102018405f87cd118e20fc3e588d7108a1f2446a885100260ff492b8489088a192429286cd252e1b5c17284eb0bd64c9a4e4c2c31dbd0b7e3b480db019e0014040929905f609b44e482df06724a8a16fc0db000a0b7a4e4c0db019e1da494c82f705fa136403080bf0f9a231c41f89c9252e192415f92571dc9272606d82df9dbe0ae416f4185800a0204030932f017e1f240de8e8d11aa192442886cd0dae3c92002c003000a01b41a28185098e06ec50092f3248e3c8c91d801300061da47aa83b51e5a272499b4a018376131c26784d31e863cdc91885e48377131c26584c91da248bc2f292f124623caa0c2c005068a000c0c281bb04364d149a741bb83760614002834525d2210e7a484dd1e5906ee002834500061da41f28081000a4b441a2818503763d2403086d51df6192478d9357067e497a0ddc1bb030a1f4c7998f548fa7137c7a141bb830a0014968801300c206ec0c28f48837702043b484d91e6e3c6c70a8efb07fa0cfc1da80bf1a3e1f2c34a86970f12235c3f38805108a072c98d81c6830b00141a2806d0026020400187691c96061410d8219269e0f9c07d93431d0203742f48541010e02344e48f171c8e3c640dd87c2830b00141a280030ed20f940c242e78bd24d6c2f241859c9600141a2808100c20b9c96580bf0f921f3446a88c710a21f7c3e98843030a3d52421d2f125263cc23e9c08100c2392c002834505ce4b2c05f87c911aa21443e98e4b000a0d14968806d0026000c3b492f124ea3c5c77b85f3076a3af44e4922085cf392c00292d1010201841738a01105e02fc79187cd118e20fc3e588d70fce004c040800300c23d542f48525108528062208005068a4b4436886e91c7a280478f4e3d800601842f485e50a4a17ac99f4a01802601c43b48eff26460ed45008f3a85cf0b9c3e9cf231c9600141a292d100da004c0dc80030ed21f4c07d80dd25c227223e9c5cf1c790b9e7258005068a4b4403680130102000c03087790eee1b4436b87d305ce3aec07d80dd010e023472384c11e32273e24e89ce85cf173c17391828fa700141a28e4b0daa192436886e90dae4b4403680130102000c03087690fa603ec06e808d139206f41ed80be8fa7173c22080130102018403887790eea1da430687d31cf23adc05f83b5037a28064e4931c8fa717cc9758a010fa5392e002834500061da41f28e4aa6a3075c12253498baa36a2993c7691a36175468a4f2786ca02c2725d3271c96086c9a184db1e2d392e7938f23000a4b44793882f0102018405f8e4b264f3c9c993932d84363c8a993cf271e4600149688f27105e020403080bf0f9a231c41f87cb11ae1f9c1a2806d00264cb41da81cb00224c9a793c00525a2004c04080610ed2137c26c84dd26863c9c78b8e131dee3cc479583b5067e347c05f86950d2e1e243e588d70fce201442281c70396229498dc4850b7e003c084810726360ba29a1c21b043a3c7a793c08100c23c9c05f8005068a4d0c19f93510d9a1ba49a45351867e195c9a4c2db1e414d0e00292d1068a4d2436686e926850b9e3bc8775047617cc30682e6a6934b4432b934385b63c02793c4d909be00141a287c9037a235432488510d9a1b5c37484eb1e4e13643e688c7107e01849848f1907fa4c362ea8444a61317547464e799d760cfc75b42e78ed2346c6e782e707b63bca0dec7cd118e20fc3e588d70fce495c98681bd1e310016001876926b2001478d80050026000c98484c7268639e47a45343a68648ec7aa5343898e4a048dd8f4309a23cda98cc36505ed) (ReplayFast.packedGroup 6 0xd0c78280830ed2022400181db01fe04b400280df1d1e1fe4943883b81ce03840dd44918ef21da424847d380e61f4c7a443dd898e01841ee8071898e036c067806100e220ec04280bf242e4a3a4e4c0eb098e036c0678061002620ec45fce851cd620be041803b02ee4b0a3e9c07300ea139e3b480db019e000c0ed802f05f6043407f812d09ce13a610f8e8e89cf4c8407584c700c23c141eec083017e1f3446387df05d70184747928d1ce506ee76392411ca901d60028eb080e7001400187790ed20d244e380731d3a022490a81db004604341ee8005257e3a743b480890006076c0868e6502ee4ab403084c709b2137c26e8f191e3e3c5c1fe807480e70d2400280030ef21da40dd84e7037601cc00283db09d20d2417586d089d30d240dd86d100064a0403791d687b71de43bb8089010e023471d84c1139e3a8a175c06d0006475a0ddc073138e001400187150ed21c7c06784c709b2137c26e80df05d606ec75387d31e6e04b40ed80851d0e153c07f852f1a2a0f6c94342eb800a137c06f84dd098e033c4e38349000601843b4882f1d42020c19f812d03b602fc74180ff021a1f3473488c702ee1f7c0ae41bb800a137c06f84d9098e033c4e3834900061da4175883b1d463cec041833f03750bae17592d1000a137c06f84c701aa033c4e38349000601843b484e9025a076c01780ff021a0acc32492570026210419f88af1dfe39f473087e10a5e4a22274c2eb25a2001426f80df098e032406789c706923a6419f80b70026125c24c849d0c923a7c71d86cd00ae3c9a175c00509be037c26c84c7019e271c1a480030ed20bac772883b1d463cec1a0808303750bae00284df01be131c067834900061da4175812d03b600bc17d84e9067e214e1a08edc89d30ff404289c70692018400980bf0c921f3436688c70dd220fc429844485d7001426f80df098e271c1a48e950682004c324864b0d9a1ba47574073938e0d2400280030ef21da40398e9d011248540ed8023021a0f7400292bf1d3a1da4044800303b604347328177255a076403084c709b2137c26e8f191e3e22fc78b4073938e0d2400280030ef21da4175807309cf3a9c248c089242a076c011810d07bb272406e4073938e0bac00280030ef21da41ee807325e23a84044921503b64ce408689c880e70d244e382eb0da21ba4002807301123a541638eae80e7271c1759281237601bc1ee83490da201cc19f8083000a000c03084e901be3b4405f87c911aa214497a86d7138e00140ec847f09cd0f761a489c705d61b4436b86d50c9201cc19f8083000a018422084cb250238f406f80bf07ba1f243e688d5118e214441f930f09ce3ab479d8497011212424e3c0050006039c07080eb1d8239449208ea685d7001426f80df09ba136426380d5019e01cc19f80830692000c0308769017e1f3446387df05d628044e38ea70fa604b40ed8e8701fe043429792891cdd280600280030ed23a840ed802f135d271e002800300c21da41ee8ea31e7604b40ed8e8501fe043429792891cd50bae0398083067e001426f80df098e018405f87cb11ae1e8c26e84d9019e0d244e3844d1dce0bac79b49c7810600140ec800300c21da47508ee31e56076c133848301fe043400a803b1cd1113600284df01be136426380cf00061da41ee8ea31e7606ee09681db1d0a03fc98340738692001400187790ed201cc22692d11df63a640dd8089242a076c08689c72672272607a80fb0419271e0028e99025a39f43b480890006076c0868e6102ee00ec0ec806109b2137c26e883b1dfe20bc45fc48300eb14bc03a8445108f211c3dd444d8692000c22692810da201bc1b38eda889b01cc1a48005019e136426f84dd117e20bc41d80df06820bae04284c70692001403080bf0f9a231c41f83dd1d4e1f4c175812d089a3a1a417c00500061da4750882f1ded22fe00280030ed23a544178edc9077001400187691d463be4417d25503b50f7600281d908fe02da06fc21f04463a2c0968eac816f02140308013017e19243e486cd11aa1b5c76a401380c202149319256800b00140748013016e20ec009407381c203ac98b4013800a03ac7a4800501d6038407480df0026000c3b48f0d1e36394498b8349076a021c4e380dd09be13743e9800501d6039c76080130ef21dd43b48073152a0f7499384898b1e181a16fc7691941061678584d11e1d001616a8004820f0b6477640b7816e2722002c107000a3c32083c00500261da408384c709961324768922f25fe4d54927818523763c6408492a6830b132c9994109876a3282083c005020e39e40848107030a4b444178f230436020403080bf0f96235c40287e725a200143ba8777020e1bd469041858212041c2444109800a3c4c083c185000a041c16a8f0909ba4bc49aa4107830a0014009808100c21da416f88bf25a206f43d884df09b213749a18e131e563cc478b8ef7017e0ed43e58d1f11ae1a5434b87890fce201442288a5039612140078109020e126c75f82e8917f061416f8003117e280410d821926863c5c9288e809403061416f8e4b030a0b7c0408061067602fc3e487cb11aa235c3dd87e7100a34741da8a009a3b00140c282df117e49cc994931e917f137499942df800a004c04080610eea1ddc3b48f071e12384410d91bb09ba4ca478592f11de2))) (q (ReplayFast.packedGroup 6 0x149441040138b3a137426f84c700d62114009819f016e3c6c78b83fd090a12740388e46816f16741da82de8027211440287e70b3a000c7118e271c1a099c1da88a505da004c0e59313038d01d60018e1f01da38b2030c0611e0901ce0cd807a80c3000c71280f900d60d2495d819f00c24a0436a80dd0052115c0b540619df23bec2648edd00ca000c712803b2426137c26e8061017e0394721807180964a52030cef91dee0ff474c8eff0b3a13240018e2524261f2c46b8845090a126424e8ef51c86014494a403b80760cfc19e8ee08077214c779401385d2003c13381cb1dca1674775400589be4a02001c00500060d5400340038ed2000c1f28005800a004c74e87690112000c0ed8023005e00ec77091551e4500ee0399269002701cc0028013237600ec968844d00e2018406f84d7016e20fa030c08d00061da405c807503b6039c018810d092a131c0308f051d1e20bc73940b9800a02de0968eb080e313640de403b80e6004c01d808d00061da417581db006212542738f488077001400184d9268200c490e82b28027004c03a812d09d2004c03892d100ea1da4044800303b6043403980e7025a4c8405c8061016e3a147358ef9007605dc0418107017e131c97f410780c21ea205bc01300e24b4403a87690112000c0ed810d00e6039c096932100c2021405b87a1017d02de74787c911aa1eec03080b71ce501c6009807305d604b42748073017201c4912924e80e3004c98a807301720bac044812d01ce1da400181db005e03fc0868071020e1e8495982fd010a1da4044800303b6043407f921503ba039c0968061017e1f243e688d5118e1f043ef812b057e4aac04e8e41063a4a8a095c0611cfe4a3473141078ed2022400181db021a03fc90a81dd025a04ac41d40b9802601cc05c92d100ea04b407384e900ea1da4044800303b60434096932108823c440308107030a22fc77c41858ed2022400181db01fe04b4990844100c21c5438f80851d1e02fc3e688c70fbe06142f485e50a4a152c301818902bd06169908061010a02fc3e488d50fee04b474787690112000c0ed810d242a077479987c3255209040dd410780ea1da4044800303b6043407f812d08823c440308107010a02fc3e688c70fbe3a3c3fc92891ce5041e0308ef91d0a39ac79d808302ee14bc97740b98882004c039800505d604b405c80df107e139c79940b980e6004c98a82eb0ed2022400181db021a03fc0178715025a039c220871f00e20b9c009931500e60bac044812d01ce1da400181db005e03fc086807108823c440308107017e1f3446387df0fa6004c039931505d604b43b480890006076c07f80e708823c4415f80b8820f021479f40b99e1639fc70a8085250d01c63b480db05f60f72009c073002606f4038801300e60014001876905d60224096921503b607740868597069e041c05c821f042a037c41f8e7f1cae39f473b85e90a6a00ec9208e891c72063c1818e5c820f01cc009807105d60224096800301ce1da40ed810d0b2e0d3c07f932f00c2041c2f485250caa3b7473d8e5f1dca020c0bb815f0fc222bc3e78185017d19560098003020e17a4292807305d6022409680e70ed2076c07f932f057e3c2c73f8085250e1324786418580e61324769410780e6004c03882eb011204b4001876903b6008c01881851dbe3b8c3d88655020d0616039801300e20bac044812d0006039c3b481db004603fc018932f057e06123d8c6cb0e2a1dd43bb871f08ba152423186f8830b01cc7858f091cfe06140429287268e149422e45978eea1ddc76444918b36165c8b74071802601cc0de801308821244096883f00e6039c038834f0f62272a41fc00500061c5438f821f042a037c73b85e90bca180c2a540e78006039c07492531c891ec61fe84cf010a4cbc3b480890006076c08680ff025a018405f87cb0f9a235c46387a30fbe4a643d887d39cf6397c94292888f631da4044800303b6043407f806104ce005401d82bf1cc512460098073000a3a6c24883530daa195c16c8eae892301cc175c00505673a6c15f8e9480e311049a9401380e6000c3b480cf01aa036c26e801303b600bc0388f09057e0aac771407180e61da406d80cf0006004c0ed802f05f61134086812d000a137c06f80d500e20acc324865705d5113697b87b11de10bae4e48f4505b23c3205bc03b1d6501c60398ed313960ff42638073265e001426f80df138e01843b480db019e000c00981db005e0bec09680ff021a01c404180bf0f9a231c41f87150e3e13742a7921503b21dd44e4844d016e1114324849d1c2a4a5c1fa82e52482095c9938e528027001426f80df138e137426380c901b6033c0308e9b1d463a9c750833b010a02dc0098497093212743248e9f1c76015c05882fd252d01ce0398f2300e6000c3e982eb068a124403a42eb940201cc98a87d300061da403a8089025a48540ed849103ba03fc0868d1d0257000c2f48e8f1ce63bbc79a821f007605dc29a82eb1e9a1f6c46a87d50256142416392191e5134761a1883b800a037c3b480890006076c08680ff025a01847828f5505d6020c91d87e1115e1f3c41d80be94031f4c0018a010bd2179422080730e2a1c7c03a812d26b5280603987d3000a000c500808d092a00c490e8eb0940301cc22093150fa6000c78880750922) (q (ReplayFast.packedGroup 6 0x3a52009c0131e46004c00292d91e420b14770401380763cfc01b8779007a4b3438a803b00261c3438e87750eee04ac26084670cba1904232875f0eea1ddc3778f491caa3d5c24e8d58806f0014021803700764c54009812b0456024408483b50eee1de407f40438076004c220804305ba00f422080a080873c141da87691d72328201dc005041e036406b80cb0daa1b44324803b1dca01941a0804304ce0a9c3ff88c72605010e3b493191df100ee00280d901ae1b440658769263200dc00280130102083c06280cb00061de43bb803b017208ac0488109076a010c73d8e231dce3ad403181050096132407680bf0f96235c3f381c303ba01c405740438456099c03280d701b21b54324820f0ef21ddc3b480431952328415384bb0902200c44187d1017e118403a41098456031406880030ef21dd47128efb1d6e39f402584c901da099429285df00f6037e2c7861081231de43bb84c10412037c77d8eb70122390a05cc03700261104002823901ce02e207fc0710085039e06c80d70da2091c1b28e4881731de43bb84c10172037e1da804281733bec7218e3701bd010e3b48ca9194211fc64d4013800a03649408f23000a03649408f3f000a03649409315008608ac009803d0e2a1c7433280030ef21ddc3b48e351dde3cd49708ca91942329c23f80fe80273c4492c87790eee13040094091893a078458940138ed23d2472a8013093a0ed464d4043806e001406c928124b2035c065876901ce3c1417b82fb05fa098c0484037800a1dd411383f2802702047a4931125f63b1c24e80e5008649b2002c0051d62001479180050ed2004c045834305f6009401e82dd006e110499b8f3f01431ddc3bc84c11e924c4475c80de806f086c0408005002600dc79f808b06861da417b82fd05f6496413182dd012302047478f4926224bec79a8105014100de0028f1124b21da4009808b06860bec017802505ee0bf401e92cd0eea02440b4819f07e500163b4801301160d0c17d803d00061de438a87770e3e130401b84df09ba00147568ea11d4638747538e3b0172127473a854f0a5e32c2002c013006e137426f87770ef200f4260876901160d0c17d82dd00061c5438f80051c4e3c6478d835d1e3e3c5c05c849d0b3a3a042a7852f1a8100de3b4808b06860bec01283670da1001604080370026022c1a1876905ee0bf417d803d259a49640029335012202e40848ee51d0a3cac79b8e4d1e760d04082852f01ca4a1a084c71f000a1c542a7928101924964040803d0ed2022c1a182fb04c6009400e82f705fa4b34084810502de167403d8cd10a5e14ac2ea8f2f0b1e337a0b7cf431e623b5c72980a187fa010c24e80e5014200543d387c482131ddc3bc84c11cce3a1c71c80df893a32ca048c003012238aa05cc02f004a1c5438f816902e2068c2a240918006388c7168e211c2e0d04021849d01ca018693580a08027004c01b932d1d6100de0308e9d043e037c01b8e7480c3086c10c93431d0200de93780048027484c00980611d6202e40848f231e7e00ec220812b01f20ed43b4897f1306328465484810b3a3a3c24181051dde3d544e682670bd2149413281630fc21f7c45788c70f56201c3f4801505d2070c01b809105fa07740568e548213018479180611e7e02e40308eb1076a04ac3b48ca10e2a1c7433287790eee1da46548ca708fe3bbc79a80ff9936192c25d846d1ead039e1da82df0b3a3d5205cc0611e0901c623084ba80c3004c00187790eee0d2403081d91d3a3a8c70e8e991d4e01a407c807109ba037404380b907b501c673a81d90d2e1a5470787150ed21c7c0028ea10a9e3ab42978c9f19a21e241d583b3092101861a4801300e20184037844109ba1b5407384570bd1039e1a487790eee039c07c80dd010e130407f8f191c7e3c6c4e78e4681ff1da41da898280c31c5438f80050a9e039c07f8f191e2e3c7c0308e8081ff1c7c38a80050a9e1da41da82df1cce03fc7958f3b0a5e327a07fc71f0e2a153c3bc87770ed2399c2ce8f311952327c23f852d19363d2c23584ba81cf000c3b48e270bc60422038c34900061de43bb8e251df201a407c807109ba037404389b5133602e6260847f130d01c673e87150e3e001477b854f1dfe0186297859d19a1004e03080131d6202e409580e7033e01ac03840e79e463cfc3bc877501ce17942f485370c21039e3bc87751eaa1674306816f1e9102e6009812b01fe02e4229812b017201ac27085db01cd03fe009921300c204ac0bb926f00763c8c7a483b524b2131c064806b1dde3b1c13380ed017e1f2c46b87e7100a0ba417e8bb9038603fc0818e73033605a20bbc4e108823cfc3ba87790c1a3d542ce88431e4605be3b483b51a3617cc763412b800638d2009c06100d6000c1a492bb01f6004c94086d501ba49bc0b7812b1c3905be22b80b88257000c3b485e31cb6389a009d2bb00d6000c00981071c39004e26f92bb00c201ac01d80030e1a1c843b4812b00263c7c71883b5033e05a407f810b14fe1fb473883990242305a095c06b000638ac083c19f00e305a400d923e8027131c95d806100d600ec909859d0026235c41e887d00e202e429285d90bd6039e8c89265247d02e60cf80b780d605ba038c59d09ba496426f84c700d6000c3bc87750ed2389c71483b507fa4c3468d85d90c0e) (ReplayFast.packedGroup 6 0x111e0338446813b01fc04e444580ce1112225c06708950a9e03282a682c7018c0b1415f80c6057a0b0c06302c10576031815c890b0214242409f80fe027a1c9c7330725144e39885128a231cc4288450f8e62143a286c7310a1918ce39786328c571cbc315462d8e5e18b207fc73501fd01ce03580728f4f233c46047a5919e22723d1c8cf10d11e8646788928a472374291478991ba212a3b9c8dd10151d9e46a8ed88ecb20d44144763906a20723b0c83510211d7e41a87f48e3f2234445470d911a21e2384c88d10c51a5e446884e8cab22343f94647917222a2322c8b9113d190e45c884c8c8322e444a44e791d2139a31fc8e9114518a647488988c0720cc43745e3906621622cfc8af10d9166645787fc802b235c00a459791ae20e229bc8e50ee514d647187728a47236c3b9452191b21dca28fc8e10ee5147646f87728a37231438444e991861c22273c8bd0e1100563d1801489c304140319244892b01b44d7449380d248fa248c74b2411123e3a6920c88bb022c8e8444d8e6a1d9a1eec73523250f6e02c91bc87931cd48ca40b5810e02d2058c08701610f1e39b864087371cec1cd42ab80da0aaa1e2c08d091d0ed60468492855f01b415742ad80da0ab2158c06d05610bee04582fa85eb022c17a42f781160bda17cc08b05f10e763b483c687331cd43af43978e7214720b4c06b02d105c60358170815f021c05740ad810e02b2059c087016505b6035816c82d701ac0b543678e6e18fa1aec7370c8d0c7639b864285db1cdc32242eb8e72148a174c7390a3d0b9e39c851a85bf1ce429042b38e760e62133c73b0739098e39a876084831cd43b242398ed20f220edc76907890756044915883a702240ea41c78112074a003c47d000d000e001928a83871cec8d641bd80da45320ddc0031c5d067e0018e2a831f000c71241898006387a0c2c0031c3505de0018e3282df089c03581990fb104b645c880c82131e748b1410780d6089c0cf816881ff15ec3a6875e817f01ac1138106817b075c1204091809601a494a404580de117201ec8831061001e00292e7000a0d1c3b483e501b2001c05f80bc800f001c672800703b200141a3876907ca08cc11b83e707b2000c3bc870d0e2a1dd42f18e670b3a3b0c0bf8a8f195206fc5908207027a06a4613876307423412003c00507ce0d1c3b483e50196083c01e8091000e012c00283470ed20f9406c80cb24721de43bb92810da211841b28044817f0d943688006812300141a3876907ca0d5c0488e951d620b1476240918ef200141f38209017e0d1c3b483e50196083c119803d046e03641ec877501221e94368860d06ca03fc59682e515d903fe38a871f253a04243d780ff03521522048c0911d6d042676181e11ca503fe99382e517da17545f140bf800a0d1c3b483e5046e0f643bc877708fe16747618e5303c2130458940b9809e4702039c04d00e502463bc87771c86078477d84c1093a2cf203dc7c111aa1f9201ec0031c46389419e803d1c6900163ba800507e101d6080817502b901c6018843e800b001495d8769011208940ed801b004648540fb80fb248206e40ec812d2496000c3bc87771c56386c70c824f02f22a1c23f84c11501011625d80b0807b021403280030ed20d247168075099202fc3e688c70ffe00f4153826304ce0bec712403d8692000c32486cd0daa1ba426e8e330c9638a2002d2af007a001475880a11d5e3aa41688e92807b00f400292bb255e000c7138ea91d9e01b407b877725a201c4198804b00f60694732838f068a1c8438a923f05621c341cb877503561d8c78e8e81010e1de438f8365049e092c057933908aa12ec78b854b08da14b46368f210cf631ba01ed2af000a01b495d803d25a2086c022812b1d521ddc0388331009603ec07f407181f60d14036836b017201c2022d2bb01f60014968806d00061c3439087691c4a3aa47658091009648fc03d8e7d02e60694031810525920e5c73087db008a0e3c46a8c17183e1f540df8128812300149688e430006389477c92bb01f60d143bc870d0e421ddc7548ecb06620e5c1b58071009a49940288e611dea130c0f2838f09422bf2038c0fb068a01b403d824b135e0ac401586871d224ce201ed2bb01f60014968806d00061c3438a87750ed202840388f3d1c563be401e83b5009601ec0d58f390ec61d5c6564071800a4aec07d806d00e2024401e804b01ff01ec4d7826325760ed419f821b000a4b44909824f24ce0bf496380e7900a235c41583de807b1de43bb84c100da00f405cc01d135d00f638e870d01421ddc7548641007a03ec03687790e3e01ec0d581a5135e14742388033087d02461da8091076a021c05080031c6603ec38687150eea1da407387612672137c2f18d2305a20e841d28e2118662a54919813d1cb102861a286571d9902460018e2d01f61de43bb87691c2e130424e89c51a12178c11584df267101c6002834525764b4403680030ef21ddc7128efb00e20074026804f009649949158051055a398476584c11c863bd432b849d03ca3c043148b4080e3000c9688e25007a3bdc07d834500da1c3438a87750e3e48fc03d8e7d03563bf43b1854b0a5a0ac466e865724b5010e22b854a807b1374978403b869e1b5201bc59f0b3245ba009c7cf017d0016957800500263ac41ab8ec5058a))))) (q (q (q (ReplayFast.packedGroup 6 0x342c5c583d715f6093c1f983f725ca081a5ddc7710b92172c6178c2d177630ca685c6bd0d861b0461e8c2d186e19a468b4bbb89de154c286914b165f12642fc43a987522c9e2c983c887530ea43cb824f07e60fdc1a383e5046e38f41ab83d9027e342c08f874d0e7a199c348876f177634646888e471a4d0ea63cb8d0b023e1d343b783a907aa2cac71d8b2f1c8e2ca42c583c90cce1d3459585d50e7a1c649078691164e345c59a4e3b8f2e394a1d4c7971a160ea408f874d18622bec1eb8b8b1c7630bc7238c351ca709741f983f7068e0f9411b8e4d84ba183a723c7710baa38fc5db89b387b226ca71dc3a91a161d3461887970ede1cf438587150b160f2468a8667186a175471d87870d7a1b0c61e8d17185938ee3a68c31186a1754333873d0b8e30b468b86911879342e1d483d1079a342c09f8af89a2f138c8e74d1584ba17043084d0b87520f341e88af91c760ea43cb83cf079a047c3a687710e7a093c1f983f707b20d1c1ab83e5046e38f468a83651a16306c71f8c1c9a2b2e545c88e3f171d342e3b78c830ce22eee916878c976f1dc42a991fa87531c6c8dc81451c76047c3a687710e7a1e5c1d483d707a22eec6858d15176e21e671f85530baa34341ec885d10f1345639e874d1c76051438d91b90f2e0ea41eb83d11776342c13e811f0ee20a4472383f707e2069c1ec83c90cce38fc3a6876f0e7a345c728888f22b61e3c2e98d149c8f047c3b7835706ca394c7238d170cda39347284e538f2e047c3b783d907e6069c1e486671c9a3294728c6150c5939363b8876f112e224438488b31a1a1b7c68c4d0d89de154c2874d0b84fa1dbc6858bb505221754686866d0c2a18b44478e4ba2b61e2a5ddc73d1c761c6c8dc827d0f2e0ea41e883d717760a443b78ca3194a0974336861507e618b41ec888f1c93456c3c64bbb8f2e2eec2c8825d07e60fdc1a383e5046e18221d4c7970e36051471b811f0e9a0ea41f983f7068e0f9411b860f162e2c6c1ec8e47162918a63278629111d391e3b88e3f89de38fa1d4c1450e3638dc71d811f0e9a1dc411d825d034e0f2433383a916562ca459784ef0aa617548ff850e87531c6c0a28e3707522c523cfc8910c590ea638d91b91c6e1d3439e8b1709de0f3c13e8ae516360a447208b1d07521dbc3b586150f3d39063b88e469c771d2c38d8e3b07a2390471b8b1e9c8f154c2ea92b91c8b17ec721c71f11e139061e68c249c7f154c95c850f10be23b271ec5910b8a182a71dc74b194d38e6127879707e60fdc1a383e50466164c0d84e37827a0aca71ac423006938ce0a282b29c6317043c341598b820b9a0a9c1590036054a717c42f06cd38b61ec92b89c5704340e94e2985ce389e39183669c4b191c6904e2387e2098c1ec873d0f1938863cb87869c3f18ac70ec7a1114d386e3c987869c331ae437c4e178a3e1ed43714e158e4a0bb2709c7090a6938463a691e89c1f174c2d685fa9c1b09743ce86109ab30de41e54d2390ba224431587030a193486352869c9a3b1a341b34d1b86f20e6a684c0ab0989327e1bc82b297c71aac5dcc5210c7e1a725a0c431165b13e41744a9588620baa500c79d0c0d273e3cc8610939b147c4e5c6470d3d272627c8396938f18fc40449c5919626be33c875892ff160417348f3886e0bb2474c79d11cb1cec3c348e38f321e1a470c79d04ae0fca46fc8870bf1237621891c691b7187c01a48d98ba6169246bc081010a095446ac4f1119f21d4463c85f0a1d23163cd87869187052416f48c18c3e187401a48bf8c7e1482434c55f0a1a105426242558b5e21a2124c2550492037245ec14b073522e63b08314915f160430348a986ca0fda452c52106de207c1df48a391e61d6244fc37903b522761b783be913309b417a4883810a01fc4414895810a020c43748938296099a446c75911172334453488389c612aa43cc887136617ea437c6170d3d21b63ce878690d313c42d34863869a0f0c95b485980360a5a429c5cb23aa03740438208909f193c32284e8909b015c057484b9e9e4d04201918c908f49fc41e409d83d20272422c73b0e6e0a72421c5c5041920fe42392f89077012c05748398d86130a307c58f0c13183c3bf860890430d1c1b583e9104120d60bd829b06f60aca419c5cb0161102e206840b0e511eb6041833f0f5920c61b5879b07e5206640c8392905f08d40b4482b87da1e1a414c46f0361208635d8786903b171c3c3481187c60372406c2b305391fe611b87f890170fa43c3480782a2056408791b8900b15bc27c920e900717dc27247ff87f611123fec10b02e11fe61aa91968fef03dc3f547f5894e027a3f9d05f08da415a3f6c5c7072d1fa638685a086530ca43c34243903e14820ebc5f10a56090c0eb815e8fcf1df41fb47e5a38a0a5a3f0c40100891f7e06283e48fb7192c1fd84468fb308cc3eac10b02d11f4e8d28630880f10bc35f91d306cd101620384050e511f463c991888f9f03dc0d287cd809a1faa3e5c5350e3e17e227ac04f0fd513860be84e080c301fc030441d89ea10723e4c14123011f1626692ea84cb0d0413247c38f3647923e0c73523351eee2e591be8f6301648db47af8ed2470a03ac21300e91eae1099330839301fc0e447a98e6a462a317c72f0c5d18c63978630838b02040e241cb8102072a224c0670891) (q (ReplayFast.packedGroup 6 0x22475189191dce3ab44c785b50a6a1c2438f8eeb1202093c102811f1d6d3bae2da808701123bb411d8eeb04093bb62da808d010e17fc77685cb130e266c2788ec30a1a129c24c81791fb13bb62da80870112082c775c11f1d86266a773c08701121724104820b049e052c76ec901074625524e2c92b079e1cb40d085b9138a3a8c4c785370a421d7c438899b037e4b144ca84f91dba3b9c2dc81dd0bd6032c06080891202098411e81ef02f241ba773c4f9010e02242b98fe50136483c4c34edd8b7215442b28901241e261c04d81f303e2047c11d81b0938b24ac2dc855f1dba1c2477380191d662714380850f023e20d413349c58abe16e41e7872d1d46269c29189c49dcf157c2dc8ee7019a00ac155808b079e1cb475189b50a6e0b943b08eeb0cf619cc4dd89ad0d72186c1e3836704fa10bc18a809b130d3bae87682bd056e0c42773c3cf0e5a199c7518ee58a463b8e4658ee18e7e1d6276fc72523713b761e7872d1d4614d2768c6bb1da1251635489449037190440d4e9d810e022c1b28e9c9d93021c0448ec89db7047c1054ed98e9e010a76bc5c10ada272276ad03103c23efa769c74113593b46046808709813b3e30b862c9d9b0334065808d1d970f940024ec98b8a095c10449db8d56276a763c6770c593b1623f85a09d871584760c4f10a1d3ade28784f113353ad627785570a1d3a8630b82e508fe1a7a2bfc5cf0b4506860d08029019605a40b88eb51d4215fc4e14eb58f2e270a750c0cb005205c40d08ea09d2f147c3da86dc8487022c04483bf1d2e090a74ec6bd065d22de3338478876322dc28f41c98a3e190431541a18342260c1d881c91d6e24641e883d90b563a7475a8ec10e5a24ac75185370eca0efc75cc2e513691a56323869a8343072475c81c913060ec448c80cf019a1b4476189b50342021c3c2808b065e0d5c1e885ab0e5a023404490b3215e1a5428f87b50eae1b7c4dd41a18052032c0b48087011242d47f3819d034240bc0f490a29d87260c1d889191d8306fc4cd4ebf85ca3af645f869a9d6f0ec475b89189d7749e43c64eb98f0a021c0458365065d0ee61e783b89d6f07244c180cb019a0f9475b4949929228f4358894492931a9435589489d6f16ac3bf8eb71d653a763bf8e9c9d6f0f4439683f302de099c13e8eb71d72147c32089a71d76185c4da4ebb8cf218b275cceb5052224ac4da872d07713ade4da8ea30d4e24ac14889a69d6b0db41b782b312a93ace1d08954839300a40658169039215f40b841c99336032c01481691c1a0722758c9bb0d5e261a0e4c0cb005205c40e489c90762260c0448eb1020e24640df8ead1ee60334015808905860aac8534eb1819600a40b881c913920ec44c189191d5a06fc0438089205a42840f48fe48393032c06683e503913a9e384850e9d471aac4da41c99d3a1df40e44e9d82de0fca0e4c1c90f3a26820e4c029019605a408f83b1130607240a28919131e266c2dc81bf09e2157c429c50f10b621c43dec5d30b4507264aa80cb005205c41d8801902ae13e4173811f1306266c39685ad10a500e601c92f90f7a0722429c36f079a021c0458919037e10b42188987134e1acc29a851d0caa47640f98393013609f4198892a87633a8c3968029019605a474e81712346260c06780cd0042021c044824f10a63a9c1028209023e16ac4c789a1130e266c278855f0a1e1c244da808d01160224354847f221e42c41d885349d5f093c1f94ead931e157c4d04ea7810e02242e2825104113a8e01480cb02d2093c01480cb02d23a740b88087011208243bf8ea19c22270a3dbc7b70a1d3a7e0438089049e081274ec087011206740d082049d370334060836a9d331ed428f4e9589e23a4e463851c9d23384c28648a38e5a228a747c74d0afe47aa746c0570161207e355852311d639da1dcc6ab05ca148440f83b884f309e413d87289d171dec3ba837f1d131ca413d83ca9d0f452c2ac85d11d0b21cc741c8870bf53a0613582ac9cff041471d4e7d9cfa17bc2fb90c29cfb447c2f990c09cf739e489885f3218939e62f785f7218d0c6e07a831b016139de3a2878c9ceb08a406e4e7181f608ac06e4e6f9cde3e7c16190f889eb03dc27a4e6f85ae0af416a8f949cd71ab472848e791ce232272cc06b1cb139a630b86309ccf394c06e80890795399624e84991f91398e36f8e618f6a234272fc85f114d397630a861919ed20fe41f84449cb74b042d14e5980de151a72bc05902a9395638f85349ca7022c1a680dc9c8304040828fba9c7b046490d4e3b80c64bba71cc22d022605c2693c69b1a330f6416e81da9a231c3447888770c8e1a64618c6ff0f150c9e1938c2d81ea02c25ddc5cb015608321d4c3a90e360acc5dd83d1079a38e457c4bbb985a0ea4618871b05662eec61a4c318f2e164412e81b107e60fdc119935897772eec616c3d5075238e45884bbb8f2e1d2c1d48ca70e360acc3a6873d0e3230c42ea8c2d0f0a2eec57d83d7171634641f88d111c9622c268ccafb07ae2e2c2ea877107b24ae447788f10f6a1c7c68883f70476092c12c85fb1c820f942a88c2f069a0ba4907832f086602ba688c76f06ae0d9461e8d0b8ce21b7a5ddc5d5049e0fcc1ec92b911d623c442e88730e3e2eea616c71b07520acc3a68c310baa1e5c3a58ca70ede1cf438587150f0e) (ReplayFast.packedGroup 6 0x422e1b390858e460b7a838c06f00da1d3c330506f9cc21b7282fc61b06cd40b6037806b0e461c5c2a750258e4e1c6c2a7419f800e067a760c5af1d81407e420925d235e4984004815e9fdf185c353862c9fcf186c1e34fe58e461c5c2a54f2b9e563e527f1c73b22ed3f6630a862a8cc71e6c784465f8cc61c5c32f4fa99f52427c0f28fee9f5307a40ef8fe29e4319fc3a78f209e9b1cfc3c54f398d86342273fc3fd0909086610c8e7e908f1ae41b345698ad2164c42388fc9e6b01ac0348f389e6316b493e48479e62211c34786670d221a244db89a30d5a26a415e82b71cd6224445986de908f15a42bd8f34813f211c04f4f359e6a035406885e09e631e5c03582630e963d347d48f351e6226a4325818321293cc60348f311f693ea6037806b00d23ea40c190849f3f0a747aac6c10f0d3d2e3a68ec89e871a3c14e45699e8a15a2797c4ef0a1915a62b4859f80da01a47d882c3220515a63cb8e111e8615a47a589028ad315a43cb91e90e3638447198991133a154c4c545699e8a3d0c797875300de01b403580690046005c2cf83c9036a06cc12781570a0a3d547c990fd20fe03ac26585689eab01a400b80250d1e0b0c15b829d1f09167e7aa8f4b1ee626422b4c52d0ad2167c0814f738e9a3d76037806b09f2152a7aac8fd133a15844c54f4d81aa03443a685e69e9723f42ad899c9e931b443314f2f9e5e01bc03580691e8a151c7a48fb11ede3ea429689909e933cbc8f58f2f1e8a0f243a580d501a601b434886d30586441a7a2c0d501a217927a1cf4301aa03440358183032e423c3cb8e110bcd3d0e06a80d100d601a43cb8e110bce3ec40c38f6e9e7f061c7b34f398fae3ce40c58f3b82fe3d6a79cc06b0fae01a479bcf6702f23d723ebc193031a060c80f4163854e1f5c0b14f318c9626a2797cf2f01a203542bd85e71e613cd6036806b00d23e4c0c1907e9e6744ac32591469e6301ac034908b03063eba797c59311f93cb672588849e570ad47cf4f298d820a4470ace1523713c9e47e839f12a11eee3dd83f69e4b1b041ae4f2180de01b478fc61b0cc13c760368f1d05aa0b3c8664f1d80da01a47c582c91efd1fd63f5801d0555040e3df8841247a111203dc0e5043a07942ce87f500f6040a78dc5c905cd3c6606480c70da9071620183c48207040c0f281c49e2f482c1554f15815a45dc05846f781e607e40564199833205aa379c6f30efa1bda789c21f02c53c4621e805905d93c3e12f860c8493092477f4f0d8a3e2aa6323869894eb191c43b4a4f94ea2aa4527812516992aa60908127155129d653a8b0702463162785ca5b0136291a784c7690f0d3c1e3a0875889531adc2544f058b0e483a780c6170c553bfe2e2860c9df71a942e98efb0e061c0434c8efd85321e2a77dc5d30d4a344475945078e06141c3184e3f8b6a38fa77cc209040e014c058492b8c3624aa77bc697112d3bd628f8643095d3bae35686171c3e1a62769c37d02720e6a759c5ad0ba616824d3c6190d31261e36180ab065d260e2128435006901c600d80709233015c05a43b781263bac1db89190f2e26b44c189a71d6618543568087011639ac315827d050a0cc44aa86c32372261c38d841923d2161c4c74eb381263bac1db89191306269c3568797112222cc06680cb07ca26d61f883570dbd260e04987970e6a260c766808701161b0475c89b5065e1e1c4aa86a506ae16ac39983cd0761246674e89ba876f024c74e83b70d263ae475989c2876f024c74e89bb138626b47698eeb019a260c0498e9d019e3bd4367808b011242dc88a8eb3076e3ae448c89a69de71e8445a49199dee0f441e6891912aa0e9477989009def1854356872d006e266a77ac0cf019a023436791369de704f474f4eeb81263a744dd8eeb0ce226b2775c0931d3a3bac3a589bb0cf6270a775c0931d3a26ec33d86671d92270a768c74b1d931e5c1314eb9810e022c360829106613aae3cb858b23d1024e04989829d47216c750c8670a65271612e83f2932b16f40918eb492571a0c1b348f58d523a82247c74b04c5121e3cb83f2890311b4173433b80560aaa121c36b07ed024e04989c30486266c4d0892b1d460f3c3cb8087011216b419d89190902172424782090416265411d824f0296174448089550ab61ccc241ce550bf5120619d8919134216b44958ea3079e021c044898f0e6247b44ca84810416047c7098d0c890326844ca85d1131e13c439885cb130e45d44da43778af6384219dc9a10f2e032c0608029003202240ee81bf0676123c747898f120209840a8823d0246409219dc9a10b5a24ac75183cf019e032c04485e1132a4b142e8870d1d5614d2121c0931386266c3cb833b1d922464121892a86eb16348f4433b8aee3842121c1bf019e032c0458089132a17a42eb8eb92159024e0d0892b138a3bac049891883e7170c7684093933606fc2d98ea311ea0f3c396808d010e01f404580890a6e1d7c3b087651de625540f989b505ca3f841df90ab20e20ef41888093012e0ddc1ba848109060cec10f848683e706fc2d983cf04fa46e4133836d023e090c18381f29de73a8c1e7836f1d72090a778c25d03613bbe12e83f69ddb1c0c133811f0a213bae76489a09dcf146c75bc7090a193ab635c8786938b24ac4e281a11d59276e35b89da9d5b17ac1e7872d010e))) (q (ReplayFast.packedGroup 6 0xa044a04849901e23dc39986a3010a01fc36086bd145e22544558697095a10644f689091442248c48b85d31415203e47b87850d46021403f80831476212435c83d314560a1c18a8809101e21c434b84ad082a10644f58909143e22e417384f91241247e00f83b492131e143be88ae8b4b07c44ac86a30102021403f80830b9e245c2d28a3b10921ae45158287062a2024438891e917316242c389088b4b25640f885cf122e1ccc351807f010625944a189dd04fa14dc45c85a493bb020c04290d700fe401c39988f71246125c4f480b500a627724f4c08501060204855807f200e07f44eec38f20a5250e4b2895903e2250c39985cf122e248c042807f08ba277406382f504da25e437680f5202e3ffc15d8ff492f3021403f89e901e225e24eec9590e6607c42e78917124611744b289430d7227744ff817b13f127fe03f80850dce40624fcc07f010a27a67fa8fff056a403a4eec45d11ee125c058801d0096015417a834312f302144bc89dd1f060afc86d49dd856a0ae47cc4979a19e43c41658f8c92cb256447b8497129b135c7a749438e66173c48b89230d46251c49bc51f125b01fc041812d05020c52491c6a30d821af451788bf1129245e1e988490b4b1a8c04080850b4a251c35c8941112a22ac38689228b4b1a8c04080850d821af4517889511561c342d28a0a909328ec35e894283e325640408085122e21242e781f1123f1694504488389c617e20f8c91711ee1e143be86a3010201fc43b887b0c861d7c4418a1f123e184411d825703e1248e2d28936924302144fc914b141121264ac89171242287c48b86a311ee220c42488710102021446c8a08921f0f541e9890e924325643c2877d123e181a0f8c92107aa07c248fc9170b1a163c484ca430746242248bc8f70f0a1df43518081010a01fc496897907aa25343609197114e22ac46686970e1a220c2568415122e247c20c892313d2259417384ed0b4e27fa4b2c55112ca277451349238f0a1df4306860704ae15442c6892313bb19d47704917a32e173c47b86a3125a25e41ea894d0d820204042807f114e22ac32387a10d2e1c344778883095a16943518917142a185c76349178b9e1e143be8f4d142225943088257122d25363c2877d0d460214041890f1a4222ac323869711de220c49e82570c2218342c685cf1e9a253248fc91f142a276612b8efe92f3021404189791a41271e43885a692f31a8c4b6c733117d25962c68a150832161c4f4492d8e66021404183d317c523de39986a3010a020c47b86c10d721afc4ec89dd125a0f4c498c8bf1a4123de47b87330d46274c36186bb128228bc51583d3117e465a47bc6a300fe020c47b893112661aec51d8947115b225414383d3117222b2499c9310d4601fc041892d050e0f4c4ec8315138e2252498c6bd0d86277247bc6a3126223dc36189d9112a185c45387a11d8d24c639986a300fe020c14383d322ce0c5247bc7330efa1a8c4968943112a185c45388ab0c8e1e8442f870d11ee253433a896491ef25b4498897901fe24cc8ca88f70b2646228cac1251d693b1e1428ec692f3199c4bac2850c5925b604080851e0a13b42d3893692d30d5c1fb49658a3e25861c5862c92bb1d1c3c54959810625944b6895912ba21dc323897892bb25944b689590b6225844b4919512ba16043c2877d010202142d285cf0c0d25b64b0896912ca46544ae85810f0a1df43518081010a1afc907896d12ea13b430388950b9e22ac38685a8a32b1a8c040808504aa21dc32391950102021412a88770c8e020c4bcd16d12e925864b285ad010202144b0887711b125864b089790d46190c3238883232b256435f896d112a25d24b0c7850d460204042807f0d761ae44ba895912da225445586970e1a46b425584ad082a10644ae919512d225942d3914b09da25848dbc56f05cd46b635d89590b6225928cac081010a105420c84a312ba16048ca82e6a3370b9c38c8398a32b13b48ca5197810a020c69051958b4e25928c9c57d0a8d464633682830d6a39428c5c3450561461e017801b0539460613582aea2c71ab4315515d8e4a19828acc379073911261fd8448816f02dc3fe81b6a2ab137c11b85e4a29b01640ab510f8b5e443a8a3c4191cd1447e88f91310d5e1ab46ad5131a23e37fc3598d66a23f1a9435486a71ab944565ee86b11b39443e2de85bb1679440e1ea83d717393d8e3eb8f6d02f23d8a7adc5c1072d292e52585af0b762a6a525caa50b66292a0c8c1911eb543f607d8608a1db1ab4735862d0c2e3582862c8750e1a1e84478862d0dfe1e3a861c61b0cb504161e583190f5d02f60bf810503c2038c05e483b81e220ea860c04d0216066c0a850b78b66480a85ac729080a188e3118034a1671cfc8ae878aa16316d42af88a2a15f1e6c37a50ad87960f9222ec27308b902f610980bd02b9429e26b85e49e273c4c571828515dd3c4e1408283160d1b360fd81d28d971b2c06d86cc8c5318543148e6a839704142ea85d31e26490c0e5405780ae02b2810cf6303064082851c5570ab615746c6421d8102019c294821d24c61ffa4fac6b30c55278e4fa89e70ab2278a4fac55f0aaa27d2419c0c3002e20cc05650a18b96083284fc5c705bd07e60fc80aea12b16bc278850c9cab39542ff4fff80fe02147ff508f8a5e240a03dc04700f5) (q (ReplayFast.packedGroup 6 0xddc0f7811f144e0e741ec8cd9257238fc4758d7f0fdf21cc8a541ef86ee0e040f791e90b261d6e1308a53204507be3ad8b2119960f540938a0b04760f9c1ce81b903de1fc43f7885f10e223dc12a8da880c31e5c03050398d1e0d9a81bc74d0af61512030c0a70e6a1da424b87870b8612d40304f438e96196a5c1cb83024e3672030d3410062007c0ab84030822009c4bc91bb08fa3d0c1ab831906c60bb492680610395408e81e906b0be6419280dcb031df62c320e5d03708e1018633383e3041e0e9c16e82fd0d1206f41f983770476089412582270fd611cc2a8806103963084526c733143e0f5458d41cb959e0e7c640406180c2406c0e58d6d220e0adc87441cb83964134093812514aa3bec52641cb83961ccc527839113fd406e4b6869d1156070438f88b30bf61b7c2e98c7880c30184529903912e341441618f64839741ac82a9023039640ba030cc89191e317463b89710ba644848959107227a406c20d84cb054a03940304f43a682100c01391bb06663d0c1f883f707c6394c07b8474a1572d2477d8b529e874d0400f82f11e8535b62e985d51ad9386e3ac84f11c35429e386906389e23aca830c4f11d66157c8ef8ee0a07713c481d8254a0a731dc6408c9709e2157c759903ba3c2143270ec6171c3a18aa6d8c5d71b6140e62e99348a06f11d42c987ea9c37477c7594a0b8a12282a4e5c7351c35203e3cc860c8f0721c412a46538c2e272c43b40a785de1da43cd836520324d040138031081e1044201880f014e13143c190af0df228bc1e087290ca600ea517c79b145d029e1b290190ed2023405384b501ba23141f187130739203e1e1880f03a5406626c90aea02f0d3412440b7816e06d2807c02501a60bea805c3a514e5388639a8e209c3b387434f46a18c321a82804c26d05d92ee64b68bb8a00f1c244698ee0a00b16343034fff992a25b464485230cea34327fac9ff117e380a7f8c9ff117e364a6dec9ff117e36f27f6d2b918d53f86477878c9f330a4c17648a58e6622927c6cb87024e3682452cd91114a343a7c1c72d0e6231827b9c61b0d060f1a79cc365215d389639988be943f287c4ff851f1c4a37aa78ac42f05d93b3633790b29d9715441204ec78e7e19bc4464ec3879a0f545994e7d8cea3b924fcc6170cea27e434f4e6b961a0f4461e43bf8a6e147c3b28647077d222e4458f069cd338743164d118d4a380a45fcd210d4a22fa686c8cb0eb12a8e0d8846b0359290e62c8c5d0e5e27fa51dc34f0de128be1b283f0945709cc1a582fa944f04340ab4a218ab22a8a452c6ad1149287e35286a71bd5284661a8c7d160a28446404a1598b22bfc6178c5d14231cbc353861707a227324ffc6a713fd282e81c90610be6419a504c3cd114927fe30b89cc93f3222c77049ed9c161ab47004979869e1b422f8cd21161914262a885f10bde17dc73e8509207517c64bc911d0be242fa1dfc69f0e0a185c1df8c3693d730dc1e88b0693d3157c2a98c6e93bb30ec1e88b0a93a72c3c1e88c3e926332644988c9692ff233477049798a12418c2f8903692db25b464486a5191525b635686a719291eb63b48f1483af085c0eb421b84361eb2314c6690c510876269821c92cb1d14326410381d6040a4acc6ad1d8d251e3539146928b0f4485b46cd844a1b323fac3450fe9250e2d78ec292831a94688409d8082027246cc5ad11b124f63cc86f8926f1aec37c47c581da1f12499c5c112fd24b611890a69247172c79c491f8f3622a20ccc2270331245e3538e68921f1a944d349098cd239aa47bc5b51a19235e2d788d680eb018c03a47a98f2a1ea2424c76901a6034401380d526823b2a2d2c5711ee5128e35b894486431da476641f18d760ed418f86bd0d7625640f88321121e01fc0418403200a128c80443218d721aec36b893313a50c7e35e86bb063e0324484431f8d763d3a0f8c1f112b21ccc35183210b4a212448f807f0106021480386c1063e28bc1428ff4912b094c1fa48498642169403f80850d7a1ae44ac884902f63fd2424c6b90d7a2252407c22507e916964ac81f10b4a1ccc3518849101e247a456c40305bd203e35c895903e21694424832111ee125c3c2877d00fe020c407890f115a01fc041900901023f84805838f1f8607dc7f6860d0be624f41438a14921f3d3c06d82f500660ed2407c95903e21694424890f101e0c8403f808312b207c42d288490d7205ec44a8ff0915b05ec7f8480f92b207c42d2884908ba203c47b8497122e036c1a783c5081222b248bc45d11ee125c17a8033078a136426a88ad8d46245c351808501061bb432f88ac922f021404186f30d0e22b64d5896d0c321a7a190c95903e2169439986a3122e0c84456891f928e0f4c49b48ad923e1e143be80f30c1a03d440783210d46021403f80830d72248c888910d217a17cc49e88ad1429248e063845d05ea09b44bc49218e06169a48fc32111ee125c3c286a30102021474680b100a6247c4a383d3125a21dc50585a704aa13b416f89ec923f23dc35c8497016201540428083123e225486b491f892e02c402a804b003a117417a8343112a021486d8f83057e433a190c7850f021df43bb808501061b0435e8329064228bc14290d6922f25640f885a511ee125c48b80c91e9d245e47b84971092242648f80b091731c9c1e54895850a) (ReplayFast.packedGroup 6 0x27e44b081090ed62d6e6c88d21114e23345ad8efb1c3631fa5adcc7118ea157c78349618e6e25824fcc9f907aa2e1485b810916e527e664b906b02123212467c76b0e6e1da446789f907aa2d9c73e49f982122d6a467cc9907aa2e1a40bc0a700be0e143b482dd08fa27e43998817119e0e8445f8d9e919f1cdc23e88cf0212362a5bec5010069233e6ce82dd1b223bf240bc9f90e66029c02f838505ba11f46de88cf117e1cdc3b4847d0212364440b84f11fe23ffc287812716de2df42e98ecc9fff216c384887111a6418c7838dee9fe3157c67748178e7e2d946e78ddb024e157c3378f071196234440b885d0c8a143c38187070c9e0adc1c94f078cde3c1a467c7370ed211f473e81090e66233c0938b6796ce386c6c88b7e919f1ccc6c88ff109e2386c6f8855f119e418a7f8cdd11bba157c35088a7119a3f863398ee09cfb1da483281091be936f6399876905ba11f46de88bf1bc61cdc73e81091bed3d4e39187170a8939f62e990630e1a364447882b51c0d36f639b876908fa382c6f28b87024e36f40848df89c371d143508e1b0c8e0f647f04e1b89e218643a286a1114e22ac3d3870d06da414412a4dbd89e2418c43a887710be191c28886a1082a24ac70449f9814e017c16e847d1f0627e462e88bf18bd2c3658688bf161527e623e82dd014e017c1c28f830e561cdc3b489f902122ee26c8c42f12552ee645f8b5a96bb1d642868667082a0d9a5adcc8318f2287e2e990630e1a23c47a649f988fa1cdc3b4896182121fc2498c8cd0cce3b82463c66f24512236116811303a51fc63dd9053082a24aa395cc99192e1a94498470fa296478447b448989e2229c455885f0e1a429a1c2c05f014e0bbc8dd82dd08fa0e14513879d05ba0e142e1876922ca1e1c39587130e161c3c463848913f21a943f88ff107aa2d545a68d210c2e19d445387a112c11fc6352870b0e562d6c3f888bf143e223427890cf1a41287e2e18e1a8fe30f540938a1f139a1fc428e4b5b8e161cac7fa83d516d23d4c2eb8b5d0aea15124fcc2dd13f22d6c7f883d516a52d6e16e8b2307aa049c4ff8a1f1bae13c428788610e12191c46986a11dc237ec333865a944f13643684a1f8aa215542a28dbc93f32e1c1ea8ff48913170c2448d9d1b3e2d446c883d50d5a19d477285510c160e8c12e8aac891345942e18d0313f2287c5b28b7709e219d45138ee111962174287848914a5289e2a885550a8a2d6a50fd1650b860f540938a1f09e2289c28e885f1c36143a513c73f09e21ab4513850f10b6456c4388ffe944f15442aa85451b75287e6ea86ad1cfa15442aa85451b5127e64f68de3170a13c41ea81270a3a148442f88710a1e16842a885d70a8a3722463c38522ca25b44638bb913f2317c6308c59143e34824fcd165144e27e45878b070be2287e30b8675114e07043d088b30c5a0b2436f49f9a2ca287c4fc8d210e7e22ac323870d11de3ffe12a90550f19386e2a8860693f331cc4fc85510aaa15146314a1f98f613c469088a71156217c38682550b42079c2eb850f143e31ba513cc79161a322c27886170d3e229c455885f0e1a09542d081e70bae143c6368a1f8aa21512463cc971912325463b8b0b18ba1cfc33a84f1118e3ffc3ac88cb10ba21cc85348c78aa215542a28c6a870b289c3998e1b070a3fc41ea875ba1562d2a1c2c7330eb6287c1ea8b7316d62dc45af8d210e7e185c27888a7070a1e9a3adc75b0d4a231c85b855f1df62232867c8a7217f217c1c6850e911b2d84690873f0cea223285bcefb16d1231e39983d5024e3fd44e6851d0abe1fc638188c68eb71fc43ad8b788fe31ccc1ea81271fea27fc2af87f11bad386e6658cef20ca42dc5b28b851c362dda85bc73307aa049c85b90bd0abe3a5473ece7d1ba942f60308de2a16f1ab44f6905f1ba941966f08b831c16417e83184f10abe233a513c96d20be289c610906520d6157c4fc8efb18e5429e12a81e70a1d41ae77d8c7aa0cb31e464586538ca6418a82fcc971912325463b8c8118ba386e39f855f0cea386a72fce5f0a1d017e3cb805ea0ab0f64828c1b907394136340861b1e85235630a86690d5a07223f8c8d520c5122e340905e80c345c4831405f8ed21cd43c384b100c2136424580d90192035405391bb0fe2017a77ecd991b021d1435085d31df9408e1b6839ca03729d48314a718382293645986dc8fe31a3c23a835d009e072a3ddcc8118ba31dc64785d320c64b0415ac7450f15017e3b487350f0e12c42e191bb05ba11f402f82b51da21eec4b6869d11561c343f88a2798aa282e62f8efb18ad1fc6238859302a6098461090232036418c0918a70856b0ad434487bb8e6629343dd8ff107aa42aa3ddc7330f76348477d88bf114e0f543d08b6116c60a1448447bb8eb6375c6fd906314ea1a823adc7330d4e185c4ff869f07aa22ac8538b66856b1a244b686670d3a229c45581c10f421e9438688b30eb631fc63e82b519051d6e3ad8efb20c6317a3adcc7318ea31e415ac6170e8a07be48486df056a193a02fc7690e6a1e1c25885c32376017c61384710b26054c1308a53204633ba02fc7690e6a1e1c2e18cef184e1da439a8787096212d42e182f1237607bc3ad805f0632013c23985930f751d6e0a9804d0b2611ca02fc05f00ee1d6a0f7c08d08fa00d414e83810666)))) (q (q (ReplayFast.packedGroup 6 0x260c1b341ed8ede1e2442e81ec9a3f1a147a14d0f8f26342634891889917384c2894b0195fa2c0462fc4191e5d30f657e8b070832387261dc57d0a8907b628981ed095930de3a7865a986b19e46444c338baa120a617c47100a211e25dcc4d90da92de602f84b496b71c6c1e54b0da3be095225ac7690f360d94196832f203212d419493410e2600c41e58a4383b608bc0e94a3b8c2e1a9c515d1a50c59289e30b86a71e19046e207811b23524d0250ac4d914231a343774a0b82de151a3f7c7ef119527e63a7866493ef02348a882e7072e100c4f5c1370069231e64a8c97118e323a4eecec7121d274e3a385d724f9273672185f8915b023401a814f115925b62eb8db292b317ec8e487589187175c859489d8baa369243dc5c70872230a437c8a70f423c021c2c5c7085a0e12434c5d513ed0e1690782df0b12053a084c74d1d1e46ec2a2854709fe14049a080d902d1017e02f85cb015604241c288692436082c104824f1cae0554199801d06860bea434c02f00620bec06d9340870b035c06c83848f7721cc46f476591e20ad2274c031003e0552095c01f0539042602f84e902560e8408446fb8cf63b82095c12b0df61da42e5847d1c4220946d08d831df6363237dc12b02120b7440b87690b963884399847d1fea1dbc3b286fb0d3e185c6908e028ecb1da42e58e2108fa37646f286171a42229c3d08958825704241d0812a8be3009c3b2412b8ed2172c2f8812b1c42367a095c2f1237604aa3b5c7350f2a1e1a095c4f10ed2172c046847d1c4220946fb85d320c621d4386887310be23c444382b51c0e04ac52085510ac2154c56f8dc9049e464c3a78bbb02ca151409d84ff006917c62e58e211bc50e3e289850d071e141a274c1d900bd0bbe353886e825717ec287823b023e2eea084c2ef0ed20b7423e812b0ede13a439b87f10be21eec3b5886902122582434c47d0df61a7c30c8d211b223242413cc9920d632123b5c7370ed61da462a8c7b18f204245ad47bb944e46ec23e88250f7517c62e587691c4113a6095876f0ed20b7423e81d909d2209c434887b0df6316462f85f118c121ee34f86171a42322a434cc7318f631e42f8c6750be1209e2e58e208df713c405585cb08fa229c455885f0e1a1bea2f8c5f11dd513a63b485cb08fa3884274882584ae1e7477f482388d2181a329cc8d0ca632120ecc1d91e7104ae0958817885e248a3ddc4e9209a1eea3f8c5cb0ed21cdc462476581aa4d02274c4e918b904ae16e847d0256290a37ec4f10b96418c43a885f10d104ae23e82dd0e6204ac27880ab0b96076479c896d0a3a148442f88710df709540dc820b023e14442f8c415124513a62e59053082a34220ecc4d92682100c491412b98ee27fc639405f80be04ac0ec83af879a0f5458841d983b24c0416e847d0df61bf473583af0e6e13a457f8afb0be23bec4558b050e1a042412a83ad1e4513a616e847d07a230bc6908efb091230d42a887f0875f1bec0ec876f0ed64c0416e847d142a27ac27886170d3e22ac323870d04aa1d9457d83ad075e13a477d873f1e4628444e985c31c411d9623e86fb05ba07643b789eb0c2e1a7c24485511df61fc450846fb98660f4458141d99d862772095c05f23760b7423e81d90e661bf409587650df621ec40b88bf1645205e39988bf0cce1a3c40b81bf113a208c4128827119a191c38682550b4e368427684f31dc21a846ba85511b321d3c2a24817874234c237dc73313fe22fc6c98b790df634aa3b2c73305ba11f43b2887b102e3894490c3a11bc9205e399868f0ecb27fc45f8dd68257017c0ec876516421bf498082dd08fa205c43d812b037e2274413870d04aa332a467c577114b1d342a2412b8e6e343c093868f1a5e417c69285c30f3a0424739812b02a606a40d2860a902f205c0df889d104e1c3412a88a51b39205e3998d2d1a1e34a427881270d5a1474290885f10e2143c83185511a4a1fc62e18a008ecb017c0ec86fd1a3e37845b28d7f024e1d946ea887b0d1e0e846f1476586de1ccc356851d23b20a141c9472b856e193a37ed3011e711bee0df825523c622721dfc511077b1c2444b41d980be0b7423e83bd119e07646178c5515fe317462f81bf0d4a0efc37d86fd0d3e29d42d343bf8a422734438892083b3017c1de88cf0e6e28ac8dd82dd08fa1cc41df872b161a07643b28bb9102e10bc2e1861b05da09b417d834f0cca1c5443641d98e622c3439b8c3b18ee1fc40df85c303b221b2467c68d10f709ec17d80db268210442018366877f1cc451591bb05ba11f461383bf161a1d9440b874b0d023c7a40bc731117e324461e86a1037e22ac38682548ecb22fc63c43bf8f261a2c13d82fb068628ea13dc27b04da0f1a1dec2dd08fa285439883bf077a27fc61143bd92da30ec63b8b0b102e06fc43d8765077a0f6451743bf8e621484438881713fe0efc61b8c73037e2c1a40bcc3b18ee2c2c0df82548eb713648fb438585f600cc9a0405fa3760b7423e876905de029c02f83850e6e289c40b88cf021225841ea875b16a1258662a8a0b18b9233e39b8769119e27e44b08dbd02120f543b58d210e7e229c32388cd11de1e2c73e8efb1c3636445b64e7d96be157c2ea8f071dc22d5c5b186670e9e430a6dec3d516ca2d9c0848b6e96cf13c42af9063217e21d24b0c7690e6e) (q (ReplayFast.packedGroup 6 0x7b43cd83651a4a3d3c02f85af0b6a07645af405f96f2017c4c34be787b20db40ed4a118b5e16d4638441b8b5e16ec2da8d4883db2f9c0f683739dc64d0426c8a1083db2f9c0f685bd03ba1cc423e8373024e0f5420d87531dfa12248208bb90d6a14844388cef20c633925dcc47d17e62ff43878bb917d141068208de89dfb16f477e50419baa11f43878dbb177315ec084441b86e60f5409385bd03ba1cc423e841b0912356c86d8bae88371cc420d883d182637dc35a90bc907b1cc480c86b5050e14748ec87a110be0e4c3828707214e18b220dcbb91c010dce2de81dd0e6211f463b8c891736375c35a83d709121484640837190e2418a00ac7310d6a0a1c28e90472086410482591d910be1334033841b07261c1c1b983710a1e0054294883d0ffd40665f9905f17f92f9e0ee85bd16f212c25dccdd520be37a250ac2dd242524c604d81f483db07b42de81dd12622de43cd8489177228541ea85bd0e6211f4513847d17ce1aac2de873107aa148431f879b23813a560dc823897cf1e6c1ea81270b7a1cc423e8a2717ce3fd25dcc1dd09121e6c50a8bb889131e6c04685c30912198c40780db01b2406438983e723b6076c0e9802f05e92ee61ea81270b7a1cc423e8bb90d56147429091d910be18fc85586990e06143c5fcc55f19d52ee61ea81270b7a1cc45138bb897df1cc46048dd90d563a525f3cbef17f21c3c5f3869101fd3ffe5fb906318013fd63988ded18123764787c6ab00c1300e1438a3a97732fbc82f8bf8926307b41ea81270b7a0774398808d1e9e0ed406d80d909b200cc01881d309623b8c17a8f230a3a4764466885f0f3642bc37791db0796199c1f3836d0e260e4c33185cd0c12154428787010eb20a0460144b19e9e136479c4489a682007c2e1884b1e1e02b20f6c5bd03ba11f40f6893116f21e6c90484b10c2e1224398847d144d12c63b481ed126216f40ee8b790f363ffc1eb8ff522062e5c258868b2186122c8e98bb89fff07b449885bd03ba2de49048731237611f428e852110be21c431f92031dc64d0426c90c31ffd48263cd86ab23c62e74771868b268240f626c86ee9fff42fc4d38c92926316f423e8f4f076a136479c8ee3207907b62de81dd08fa1e6c0f68b791ffe24c430b90b709131a641eb8b930b7a22ac244870d0aa2482490ac5c30c0d484e0dc836d079524c62de81dd03da2de43cd847d24260f5c4988b96a42707b42de81dd16f23ffc3cd873108fa1474290885f10e2480c50acee3142a4d027ffc79b08fa1aac8f189318e6e3b8c33193410b8613649048b950dde21d42af893083db1e6c2de81dd08fa3d3c1da80db01b21364692803300621bbc79c82f503a6199c771823907b20f9c0f686091846154430b8fff241b106470952099726418c5ca52038b7a077463984f120c6168463e85d70b861e6463386070aa215e4527850e8feb03e43fa4f0d85ba0bba6ebc5bd1e192ba66eb8896895b1cc435d86bd15d216f41ea8a26861f10642dd88a711561e8434b8947061e12b2697c7310d761ae457e85bd1a5d47fe35e86b9172e185c35d8b8d0efa1a8c5cc8699114e191c3d088ef13ea199c3358b9d200a03fc5ca8b9123f717543c551f78b76147a802c7850efa40128f5c5bb21d147962da8b1aa3c71a9c3558b96a3c31d0461251df8abe31fa247c48f0da9236e1ae83c70876236a8dfc80f0f32256c8df51d5944e2f628e9d2d50df1474697186f8a3931c943d74e918e623a428e1c731238614d28e3c6170d4e199c342862d16da223c31f89a6a37f198c78791bea3871c248ca51bf8e2609348eb80dd215e0f848df51c199f6269c8f28cf4a37f0d3c0ed51bd8e9e115c2a251ad8d0e1bba554c6171551465e2a8866708e1451e35490cea2431e6c377510d934e2d0a883c71b1d9136f657e8b0721d219e461ecafd160e106430b86a9187a27d41848dbca1d3106435487310a6a14744ff86970f4212b4183894694231e6c5084efd9ab6049c1ea8731091a11f48748cbb01363bf470087930a6a1a5c38484ad082a1a4407f84711b761544277850e9dfb1cc420c8efca1d3356c3988bcf180a304c20c85350e12144c288855109da13bc4528be8a1b732ec04d85350d2e12b420c8cf6a1af269c60750cf8a3e191c4d350c38f261a2c37750bf8cfe34a432f8ea90de5300e3988f230a3e191c23e90b71812269c8f28c02a16f1cc451350ab8e620a1c51d83930e0e429e3ab850e9e471a9c7914ee38066007c77150658d561aa45c6503d8e62308c51383d717113fd64e5910283db312481e8fff08323fd41eb8b950e7e157c0f6902ea07b1cc45cb873f07ae3aea817c8eb0f193ffe3988b8d1a5f0f5c6974ff58832185c398851d0f4219e44fa4d5b9ab61ad43598bce9ab7301435b8d5a9e471aac3548bcc9e1b2e6c1eb87311736322462686b70832026c77ec5350d2e12b2771c41108063b3614b82ec9d8f1a341e34ec38cce1bca59fcb3f1d862ce42db8b4a9d8716e42df8d36967f16ec2da85bd167d39f602a80ae9ce72d542df8d3e9c4b206c1c94e1d8abe2c6a624c6a90d4e312270dc6a90d4e357a709c9f522d63b826ebc7090a2536f677b84ac9a63348c7714d2f944e3122696c031011a1a344c1836706ba104414980349a5740bc81e81e11fad34a630d867f078d349626c86f48f13) (ReplayFast.packedGroup 6 0x7b4351877d0f0a1af435d82ef1e9e203c303855101b60ed401884d901b21cc4046847d0dee185c4ec81d323b60f9c379866718061a1c25684191e02384c447863f21ad1bde18781ed0d461df43c286bd0d721aec1778f4f101e181c2a880db076a00c426c80d90e62023437b83d313b209740e98a4f23b62fbc1f38ec31dc91bde60483a324210c3e0f686bb061e16bc2dd8c44861f11f48dd81ed0d461af435d8f4f09b20ed420880db00660bd43be878505de181c2a886b9101e308c18786170062036404689d903a6476c1f386f30cce34bc20c91eb1c26440c61e430f971a2e4c18785bb08321a1c81d865b03722d6a329c28721c5123e20d8731179e354c2478d4c8c4f1cc46ea8c05091e37a2177c1ed0d760ed47a791bb05de12c600f84030192072a247c3d300c10c3e5c986a11731072e34881ca85df07b435d841b076a100c35c86bd0d4646ec23e82ef071e13c41878a1517fa354c6f483d3050e10648d391971d210c3e20d8c8920a6106462642ef88fa07b435186bd063e1ae435d83b50806007c019829f05de106c398830f091e12c48bc8fff20c60f4c8748d56896335446a48bf6891f106c247920917520f4c8748cb4891f2e9c1e991eb19650dc61558664861f0e847fa42ef8836308c1778c8518a22e7463d86530ba61064874830521c10bbe30b841b06e2123c9048c47083243a418782ef060a0c247f9448f8cf2429a1b8cb9524122e4a0f6c627091e07b4258875a83db123c313879306e207b43d3848913b23d3c1da8b0b15e62ddc5a284d90066007c201828708320a7c871448f8c4e0dc446786f70eb642dc2478f4e8def0dc431387930e6a07b423e87a70dee233c3988b6f16ca2c2c5798b7720c60f4c35a91708def2dec37b47a79422189e0f683710c4e1e643d389d917091e9e3cc83a10e23276458546fd93b22d92313c37103da11f44c386270e6e3b8c9a083b509b21e6c5bd86ef16de2d945c2866720c112ce30f900887131cfc278873108fa418c830905f0dfa21d4333838909661e9c30983668c4f233c8dd847d16ea1e6c1c786270e22304c7008df70d6a2852388c4f10e620e8c50f8b6f1bd22ff45678b7b07a61ad4388870b0a6a1c342d085d7187636ca313c38f192e30d4586438f919e1cc45f98c771baa378c6e783d30d6a0a1c39f855f107a14d428f8b010e1219041c4838f0a0e189c8b74b75919e11f47a78d5b09b21e6c377866716022c3450a8de917fa354c1e982870832469a586cc9720c23202580cbf318ee378c6e783d315db1cfc8584a158e623bf460983d32179233e2d785b51b9d0dce35984191d210dc61b987930e6a07b48dd847d161a1d6c1b88663091227642d58f4f076a3c8c06d80d909b200cc018840f08221bbc68f82f503a6233c3338f1307961c6c8f4855115da185c316888f112e18fc384910d160241042788a1495db2d843508b748eb73b8c9a0848f89b2430a1b8c7930e6a1d6c5bd847d17ce185c35387931b7a0dc437791d309b2123a1b8c6170d4e1cc43338f13238e18b42da888f06e22bb26decb051606406c34c4be78e622c1c5b58b6115de16d47874b7b8ed245da59ec5d321cd1a8627887310c321d144d386a1114e23ac3d38be70f192c361b98a118f261cd4784875b0fe316ac2e58b788eb71e4c37bc75b1e9d12264ec848886e70dcc37b873709623b8c1da85c30cc512c639b87991e12170c25846f786e607b450886f70fe2170c407825709112bb65768c0316c11fc63cc847d1e9e0ed406d80d909b23494019803105ea2c342d587f1221d2c363cc86ef161a27645a38af71a922dea586c6671e461e6439889d903a608e41f38ae50c120f4c2a88ee4942b2cf45768d4916c11bde50883730f3207b423e8a150b86203c30385510dee13645868257161d2c363cc8dbd16191bde2f8808d2682212c00f80f30f5a1bdc05687130796405c1ce4dbd8ed21bd437786671dc2232c3c388730e2609540dc8d2d87ce0e72586c2571605285650883730f3207b423e8f4f076a032426c8031003e1bbc0588667142a34b42d78b0c9a5b27645874b0d8f3234b42e28eff04a2181c0aa855104163b840dc8b0c9a5b36f45714a1593b22c0a508c3730f3207b423e84b10b86181c2a88f3909b2212c0558b790eda16bc5b08b690c2e1cfc34c88a7119a26ba4bac61712e91fc612b880e86e728443f883728d431864278873110e607049248255142a1a825afc1b905ba0f2a3f8ca1103da480c69685af08361fc45af4d2d8be234b2901c5f10b6a34b685b8d2ca3c713c474850b78fe22de2696c3b5006634b2508c1ed0e6211f44c38a1107423fd485b85af22f2418c67951798d4e1c3429a90db87a62eca85bc73117ee374c1e985b5144d3fd66048dd907a616bc7fa4c7d8832348a508cc2b1422478c3cd91bb08fa436c63e90b7240648245828b9522f2172c331870b0cf247042a885550a8a3192904c4f10c2e1cfc39890630ba621d443b870d0f4e191c478836d05de3464900520398e22e4c2af86792383185c77088cb11220704316830505dd31f639f847d18e631f483185d30e1a23c43c550db8f3611f47a784d90dde199c6118617214e418461050a798e231142af920c98070f4c601504188322aa4430850c9e1f0f4c7874efd8b5e1cc48318b6722e135261e991ea930f))) (q (ReplayFast.packedGroup 6 0xdc461d83b503b232243978d5b00663d3c06d801f053e03240588b9b190231dc2d68c4d0806103c00a808d0e7e174c5f3878505be0b9c2a88c351dca3b841eb88c91616456c3c783d914212f9e39c86630b922c2c04d82831ff1261e61d8f4f09b21fbc61d83b50806007c0198f4f09b203248dd837103b202c414f8be7130e072c3294987839637da329cde3182638046b482870ca6174c4c390e697cf30ec1b883b503b2356c7a780db0062036400a808d19de2e0462481d323b60f645548be698932e041da8f4f01b607646ad8403081e02342e482df14220f645f38bef87a62eba5f3c7330e7e49f42e98ce4970316dc2d68d4c96cb16e42d68b648b17162c6874aa987aa0f4c57948a587a60a1c554489d8ba622721b8c01506e21e4c2c38d08911715c4452480f8baa0c7a1b8c0150be20dc41fccb77076a00cc018801f081e203a1b8c3f906e230aa379c6f30b6216b46ab46f39ba616dc6a8437198763d3c26c87ef06e112d68ec870507250dc661d83f9002a1bcc1da840f0806172416f813f003e076470d8f4f01b6104426c80c92376023423e8be706e228441ec8b81149e12d41e980a7181d12d630b87330a3a147c290888b0c8e21c45ba90d7050e1c421b8c7330066357c6048dd91bda12d41e985d306e245d43a784f31b7d2f9e20784030b920b7c09f801f2376023423e8a1107b22fbc5c0c6870fd611d2508c79b23b607dc1f946f398760fe45c083b500623d3c06c81d30de6076470d803301b6104426c91bb011a11f48ed8be707b212d45088a4e97030f541e98af694231ccc291888b11d628445c08c3d8ba60ad24e3c521138e293a5f7ca4f0b5a2dce0538df2949f029c6ef44b59bb237b460484b51bf922b62eb85d31b6d1bce3798dd30b662dca379c5ad0b722da2342cc470b6231c21fccc3b076a103c00f803100663d3c26c83a10be246ec00a873908fa122440788ad0b9227dc331855118460fe434286870de6125432f46858e5a2fbc5278684915b3d3c06d83b5006613643f784891892104401880d92376023423e88ad03a6476c5f383d9014e2e645848c7f18ea0f5c2e9927a98772ddc00a466b8c2e269c3358e1e97df31fc2d68c748873171c21c4be7960a1c6c332837108ba0d4411c4439815210e4262487b8b8e023443d8035080613140fe82de960b0f2c1ce834d05e922b64568b050b6631c2456c5ad0b722c0a407c79b0b822764407825d11592f6e1d18a8a970b33ac5bcc5ad19c12bbe1ea83d315dd2dde39c86bb0b8e198a5bac7071d652d6e8b5875896971c1c3884b0d83722b561ec823895531474388d1d90f420e4c3888630949f19e452746858e7e1af48ff8b99082a1a141fc4a1187aa2aa428f488b9aae451c6f947f18d72186c33f83668eb7105448b4711882a047c16f46858aa20b9a258c4b1168e16dc5b944b18b7e16e46ab434f934e37ca02fc5d310ea23b446c90552401005600a805f1995076635c8ee280bf017c25886bb0fe21d6c3f884b10d76017c3c980150be246ec046871103b21a1437791d309b24d040198411161907663b486bb1c4216ac3c9847d03b2136436a934100620d3a0ecc7930dde199c39981d90ede1aac8ea47f189621aec02f87930e6a1fc4784471189621aec02f87350f262dec00a847d18aa316457f872f0b662de45c783d7144d12c602f91bb1e9e12c41da41d98e661c444d388a70c8e1e8428f83d303b11c463998d8f18062f6a053c9a7053239da02fc01508fa017c39b86b90cc6122405385c30e2220f41d08d8317c2363425a8d9a896712cc17a483d98aa2e3c62b8c5b096b1aac41e44898d723d3c1da84d91e723b8a02fca1100be1aec3cd80a7091200542f891bb011a12d426c9341006600c4208840311160d3e06b83e1069e076c11c871316f6074a445c6bb0daa2c3444585ab0f4e198c0f8871315a92c363cd86f906d2125456a8b018e361982445c66711152b5606e8a5385ea25d61f181da896b1aec3cd80a7091200543778667111612b666185ad198907665ec86a712e9029e35d81d9014e12d20ecc6bb03b1017e50886bb0f36005423e8c5518c23164353861700be122462b85d30959293e35391c11dc9017e00a8c550d761e6c04683650fe2349402f91bf0b5a315a508c015237611f47a783b501b613640198031003e104420187ef05ea306c5088d831b2a34fc2d887ef17c20f4c3998a26942313643f780db183603643cd8a1113b2074c1e5871b06e21ccc6638caf19862e8c66485b10cd6300a508c4d9183603243f780b1053e331c6578cc3198a2e8c14385d321ce43844c3c4a71ff1222e3998cc718062e8a41ec5d3063d1fbe35e8f388f4f1e9c2d685b316951e9e6bc85b916911c4635c91bb0c3619fc85f836709b210a49a046fd8d520c7a37bd1cb1dc112b634c82991e990fe635389a70cd6222a18fc9a705320ad2187c6b50a450bbe75b889684ab16f48f241f18b9648120f6c7ef0eb100560f682ef200a07b43be86bb0f0a0bbc40786bd076a00cc00f86b9053e100c1fc8031063e07c435191bb08fa0c3c25686f704aa443c0ab825d14a62ebc1e9801484ab181c2a886f70e62077412886fd02aa16bc10581b92076095420c870d179e0f4c29a46f79c020e8c12e8ad4895b375c388430f83da1df435d82ef061e2764887430f861e) (q (ReplayFast.packedGroup 6 0x1a641da86130e0a103c20182df023e0e4c13e82ff063a199c36f4a658a4221c428f86470ba6236475981b90e061c0434f927d05ba2b5251fc5b70b5a32cc50ac80506e21afc21b83670cce33a466889f78baa156485940a7814e2ea24b6cbe5119f13cc2eb848f92821682053c01500c20f4c35580a70e661484438915b0a3e191c23e8cf1091e337a053c5f10b921da40538e210d7e0ed4019801f0b0e27da43dccdf0b5316c465a40a7814e468c2d44627a3420a5a2d4ccf3096f0e8c54440a799be018400a8cf1011a11f42d880a707b212dc7a78d4301b613cc2eb91db128206e42d444b780c21aac35f847d19a6175c18f8d9119d9029e2d88cb50d7e364435580a719d90dc63918370891f348404a869905ba0f6438182390372169a1c7c7470f19025634c86ff0f1901865d78015012a233c0308ccb19de2aa41fc847d071e21ea18ac7330a3a147c8ec812d07260c540478eda8213047c11d820680c3005446783f9012a11f46778a1500c20ed4201887b02120f4c6028bcf17e6138c20c85d3223904262da8015119e0fe404a847d10f604243138419091d018604a88cf19de28543b4806107a6172c23e896d182638845dc84b7023e0494850824f14c9018623e8015012a233c1fc8cef142a16d443d8733071e01845f9438f8b6a1ccc313851d0a420a1c3d088711212418c6ed838f0d2f1a2476844118b260f72084c015119e0fe4084841117e504262da873308fa478c34b85510abe042485e4411a37616d41fc847d0c4e28fc14384d90da21b2c4bc91a726820f841a9866708222c040ed4a3f8b6a1ccc313851d0a420a1c3d08871234e242431890630cce376c3098f43071d285600a83f90e662f741e9847d111635fc29085d322b621c42d087010f15261e34483dc919f0e24201842f07691d962a985d50bf11c3e9508474871300541c4809508fa46ec3878f4f076a086c06484d90062007c05681570eca261c5b347659b122ff45b78d53024e026c7eb470fa37611f435f8cef119e445450a870f0d622fcc60985d320c6122c386876518151c3e5c18e0b1bc21c3c6e3868f1c4e40da50ad11516ca28543588af3024e406250acb651706417c6f048cf8d7e33bc8dd8aa908fa21ec4678a1519ca2d94399847d00c128566cf8a3f09161b2a467caa908fa233a1c4c015012a11f48dd8cef071228547a7821b09b22d9e4458733147e2fbc29090bd22b621c43cb904d20c6376c34780ff26920ad251fc88b0e662f7451f83d324f121ee3998c1107a621ea51fcd9f209a28fa50accef0e6e1da435f85cb0f0e28543cb8b0b9c161ac46094a15911611f43cb8d9f142a378a51fcd7f187a365a43dc88b1b3a01846f04389802a0254677887b0712261e23e821b0ea6222c6658a1519c90e2623e896d11161afc46791150d620e245f9496d91160f4c5ee8b6717e5233e467855f1995233e399888b0a3a233435f87531e0e36446cb8a151bb5222e2da85ad1afd21ee23e8d9d1bc2233c77e86a30712086a3f4c7230e4e103c3d783b50d7e0bb2329c769006a0dfc85a44f78baa481a10dc21b1ace1adc6084095802a1da423e91bb0742025427b8f4f076a032426c8033003e103c201829f01621b141fc87e91702194c445898710f637845f98dd51a9a36a414384e30baa439a43dc3f90e662c2c43d84f312d9261e1ea83d31c421724579496d9b762fa44c38d468fd31ccc6e78bfd1bee354c1e987e889ef10b427b46978b5a1ccc43d851d0e0613cc3d08dbb17d20a1c31844f78b8e00541d0809519de13dc16f86971e0a378a34bc11f07f211f478285ad0e66304c70083d3050e147429091d910e22dd41c944f7802a0fe423e8ce509da1ccc2d68bef10f5025604a84370967100c1da4095a37611f44b684b31e9e0ed406d84c709b200cc2078b810e6602546f08de317e6086c826888b07a6376c6d484ab8a421d142ea8e4a812b0bd43998b0b043602541e98bcf09c6174c89e421b8d5e1ac45e740958a42456c438914b012a41344458c3d1b81025629a86970a4221c46098a3f1ad2138c2e98eb311b212ac889870109ee025404d821b24f92c2e3998d671822382c1e986b7111621ec2798dc6896725b458586bf23761ccc2598de11bc62fcc24586b107a6376c290874522b61e2c2ea8da9167b13e444544b39616171c25982df05ce047c59e8c350d620f4c5f34c358b0e304a5f3c7330a4221c428e91d90d7e11f47598707072609f41b888f2967b161c70547ad8f4621d2259c5c70d7e17c48dd8739011a11f427687190e461c9c27d82ed06ce4d0406d80c909b212cc2628055015a45443d6826b238a076c33281b903fa0f642d382eb0e1a1d744788e771c0d2c2e2e386bf0e7216b45b28b3d1bc525b68dd873308fa373c6fa8bfd1bee1ac41e9896d076a354c20787e98b62222c6d984f30a6a175c3f4496d9bea2ff43588dcf23761afc5f38b6f0b66122c6f7852311d62c2c15a888b12d92f9e35f85c70e722cf65bd8b0b05ce0dc43ae836696171c8c81c4987850e138c59e43f987f21ac43568c0490f714d43868eb287f337fc35a8c1086e3171c21b82df0d7e17c4392861f08222c149a0810d01b221ec0e941d980a602b200ac0150be20fe461d8f4f09b21fbc1b8898718760ed420191bb002a076464b858714231a4423841d9930e) (ReplayFast.packedGroup 6 0x4fc0a4814b00be1c941bf80fb052e0c7207dc3711282199c461829707b20bb43be83f107e603ec0fb836b068608e202fc0a712ae046c6a3814b0d0a04fc1b889410b92209c17388cf00be25741ec867b118525760a48137073a02240fb895d147d017e6848c6d189e453c63c8c950e8e1754279847f1d0e017c3d1817f0a65233e6a3813f104e029c4ab811b02960dc44a081490ed2199c34188c307b20e740ed80891a921cdc3a88728904f029c6a3813f0296255c08d83711282209c53981b90cce0e741ec88c28d0b31c46328c4719021a14641847f119d353e23f876292bb187c30e861b12ba46a4022806908e9352630f895d14f7034c17a4a738e46209c18e81b90f5d25065378a730aba3192461d22906e1209e6a387270e4613b40538957029604fc08d8941104e29bc4618ee10cf60e9453d48c39282353c1ec839d03ee230c51fca3f06cd230e4a08827118629be2b2855914dd351e08d85c905be1c9c6a481b90566351a6a4cb05040e082c00e82530161351e05389570b920bac16f872309da154408d88c306ce0c746a38941104e1544770867b074a453a4a0cc7118ca311c6408c831b6611fc2eb89409a8f232c46988730e3e36cc6848d4f1a8e35241ec84e3064e17fc11d820c9b6731c462391611901230e10d86671186209c6848ee1119623444698d4f10e61ed438f83d91a8e352427185ff0dc608ec1ab83ee9a9331346a48c449acf03d41b54d4f9192456c46588731fda352495c8c629a934b148b08c429a8f31b49628c78904f326464b8c7b18a211fc8354371992e31ec628847f104d046e4ab86fd0b92046c62c87e90296052435f84bb098a0dc40fe875111e63a2c14b4c598d7e1724391872711e61ebc0fe84c482371afc05385c905d60b7c60885510e461c9c27d84fd0fd223cc1b387af098a199c05484bb08fa17c408d917b04da076c1ec88c7918e48a441349639c7206b2461cc7118ca230c64249578bbe029c2e486b90fe23164346836706ba1c8c392861f0c3a0b7c3d783b5026e05240a58089006a46a4069896312ae25cc4b386d51a5f174c23f91349a3f1adc6264d098b6e16b46224c598d72172441b8371002a23cc1bc828d052a052c3d7811b05bd315e1ce8239011630d2624c089011608e261ecc35006a30ee0e88b04986b0dfc1c0803498230224043820a980b16dc2d68cb297ff0d0c17a4bf58e86334a5f4ccdf10f632d4290887122c12f3e2ef85c9179e2852053c431014d2f9e399847f0ec63bec1e98c14979f10f421585df09f2173c2e4919d0ad215c41cb8137178e00d48d480cb0bc92f1e39b876906fe187c39440a7814e177c585c4f90b9246da56dc47f1df527ae2c3868f23351d7627c91b68de717443dd914a8437086c35486ab0d4a2f42053c431014d194e3a786528b5341bc77044918c32349c73b40a78b52029c1c183a109221bcc45f875d129325246f086ab17e9252635286b117e51d762e486a30e6e1da43c38ad5029228544a4876d0ba615a44ae836705da1d7414b82e706fe471413684ed037207f40ed85a309860f64386821b11e21aa435592b9178d22fe58586ab0d4a3052379c5c90ed225b441b86138c261aa43558bd28c27304c35b8d688923184c24885f587a62e9a248c613074216a43998769117e2b6c4f58bcf0baa1d1c3c588eb11de148c3da86f317ce1df43478be90dc217d42c384910d96450a5f4c5c906ae3b2438c871b0e2e0fdc16f831d03ee1eba5f3c5c91c412f3e2e4873319d228546a085b709c6147c29087b522b61b74370866706ae1e5c71149eb8e6617246a78de50b6e28542908dab22b6175415a89eb1bb92b6e05388368c270e842d480a7117e2b6c1e98bef106e184c77d8bb988fe2e82309cbd1182a11fc3cb84910c252b6e45f85d30b5a1ccc28f85210c8e456c438883715b61e2c3c886ff17071c041ec869b22be2e0616e8e9495b716b439985350e3e14848ad85d30b92340c15a8b8109c647c42fc8551032a0b9c1758719027e2b7c56d868104812e066b489eb1ac12dd635586a5176127362ea8559139a3d3244ac5c9027e162417543278efa0154058832711292dbe39f866f239d2d9e5f986b71a9927ae340874b09161df4131496d8d72272a2d4c5a919bd25762e487230c3e18744f582de8b5310c467783a1117e029c2e488370b521dc41e98bff18022f2c50a847f12d916a655487330b9216a428f85210c8e456c4388b651aae28546a185d712b92d9623f916d012a1a6416e83d90e0608e40dc9160967b0d9c8e4835c96031fa43654ad585d60b7c3ae8e2695531a943558bfe94cb13b41734a3f8efa0fca50ac4f90ae20b9a490c66f0db922fe2e487370d72198a407c4310fe1029e04680a709ae24b42f280d7046e476a053c383014d0186030801508fa029c4078bdf17aa3bec5eb480f80c2029c66286ab07a61ccc23e876319851fa635f8d908dfb1cdc35f8b7a8c27174c77d8bd10dfa3032053c613014e018400a8ba708fa3bec5d84613814e46ec030873308fa0f4c3558613167a1fa47a784d9209a1d8c40785b70a3e191c4d38ce2901f35044078d4a8fd3172439b87690d7e10dc1b8878706ce1d7417382eb098a07f43f447638b5a2992309c01500c2029c35583d30b921ccc23e8a3f0a3e14dc32387b50ec6299449088bf142a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d925aec10900be0e0c03087970dfa106c4ae88770e661aa4290915b10e218fc07f8b5d16ca330a5aecc8110792cf612781b095bb1e5c07f883d99a2207e3a391fa8213017c1c180610f2e1bf420d895d10ee1e5c37e8cbb0f2e1bf441e879701fe1bf456e8ed1103e06e4657821b0e6614848ad81091a82352c597c5d505690426399852122b6174c084873d0f152b763cb86fd0d1606e4768881f96ce207c41ec3d31741207e39985210c7e20f4883881e907b1ccc29a870d0a4623ac41e48bb8e3e22ea441c55101fe164c65d8ccb09e2143c0928abb15ba17444414a1f882a425241ec7630ba6116c23f82b51a750426399851d10be13c42e9883d0efa1e141cc85510a1e0424241483d907a2cf2434c8690ad127ce2b485d513e5258621a831c90ef257c02f806110ee1e5c37e895d12c210ec3998a1f0a4614d429088eb0e1a18fc5978b6519bd2cbe03087970dfa32d250fc05f00c21e5c37e841a92c310ec3998bfd12c20f4c29188eb1d921c6c3a5839d1bde0f6473b497386b62f2a4b0cd890b76354a4aec68f00c11a2e35c87930d16169c38d826290ef018402f87970dfa10ec677887712ba257e1e98ba892bb06e466f873309e22fa243bc41b0e662f5c1e985230a6a1484475870d0c7e21da340c6810c36122c1e3898308ae255e135866090ef35e45b28d36907b105476591e28c8722cc45881c122b61e2c3c886ff1a4d12a621784ba812b22cc45881c122b6348468c80948713148c1b8c8eb0f150d3e2da87ca864f135c1e24061869e018460f41db9242398478341cf91a219143274061869e076c64b806118a211fc5ce8c8500be31844bd897d138e106c39b83710ba6418c35c8c0f063e21dc0dc81cf03a2324c321861b0fe234a42448663082a10d4212898303f62f1c254826b13d239e41c4895c84f7186c5cd41db80c20d3c02f8c2108360c9c0ed8c1908fe287a0edc05f12be31044ad847f0ba620f44b086830fe21ae46078435084a06e461a827b11b2076c38683d911e24802193c9c718ba25dc4b98c4d12ae13c42af873f165e325427185f916de221c4448885191e217443988cd22b6186c341850f212a2d7422d9201023e10543c281b907b20c74193820a965f157c6078a1f0372116c43a887310be221c5979094987b1ae468e4c37824a250a607c68d0d72169c59e837f0702260a1a7c06107420d3c6744be7986e22e61a982aa869f184c1a783d3180222e45e94b0188ae11e245ccc1308fe253c4a58be70ba61ae4346879b063e303c4958d29086a109461e91c50df21bbc0e786c723ad0d3e02f841b160231e4682855109e21ccc30985350e1a347c02f841b0c26148431f85350e1a355c463847f22ea06e41a785cf117222b263ccb0100be106c39986130a6a148431f915b0e1a31e463d8d1f997e320623f906298f72d946ab4c79a3c614d438f8df71ad242f42e98b2e9603017c39986131602363240fcbc9103e352a5ffc26d17fd31b630d831c97bf21cc22d49f9882a143c08f89f90372116a5cdc457186d22e6636868308ae1d3c330854508ba22e25b9c6b91a51207e40f86191a4d199635c835c8837106c3324b6796ce1adc3548bae96cf32ec3558ba09603367c6a78d3e949f293c35b86a917b9293e69e86ab178927e663687af160a0bb400e87850fc9271e8328d1f173525ae278915e918f355c6278dd322c237da3f2c207041603cc05847bd89e24582332c6650b6e16b469a46659a6e16c46bc45a798da1ebc1e3450996ce1aa43558bc888b713c43de443b88761aa43558bca8877354c35b8bfc87d7187c30e8c3c81f7445435286ab17bd02963a08cc880c3018463685cb0d7e10bc17687e50152016410540618d7e25ac07d80a500c238ba07dc5cb0d7e02a421d84c480c325ac0528061085e03ea1c4c74f0bca14e426f866481f71afc17692d7052e0dfc0ed4061885e25ac03080a583a2073c044861f0c3a46a407d8c3c80c30f840e780890b961cdc35f866312d60bb414b9235004a131405281fd01ba2c04030845b13f1018637e83eb07860f6433385cb0e6e1afc331805f097611f449685a7138e11f41ec838900c2142455483a116e5169e23e88c7125a11f40dc8733071201841d085a6938f25842848c7f18e2320455486a08b4f22fc62c8a4f09e2169c4e3887707a6191c86b4c6d8e4a187c5824c598b6a16bc6e94c4f9ba613c46c64c47a57233724b5c42f12d52f3e6c092c51ae92f1e2d7903a84f709ec51f4ad5a27243242f9914094f730d40ed4a73849e081c71c81b0947f29ec61e4a1580d601a40d949eb811200ac582496b80be1afc4f585cb0fd21d444b585f1097527ae019801f0c3a3b324b5c5cb0d7e13144b5808701522f1c61e496b8e461c9c28182ed03a21eba02fc43100bd259e4b589671879257639b8f210ca5255e2e98c76919f31ec2ac8c628de71bcc23f8c268f774b142e887ba918717242a882eb027e25046428c6f0ab629f2413c6190d351a163a18c1c80bf017c08dc379014f052c159405f80be1724053855105ce1c8c34789eb0efa0d9a053c05f0b92029c333858713d60b9c3be8e26814f029c2e4805f142a1da44b6811b0d0a08e45e785870d1e450211cc5d50ba6318a08dc5c90d7e1bf456a8c591e09017e2e4875d00bd03ee2f2902c80bf029c4ab811b1a8e) (q (ReplayFast.packedGroup 6 0x9c4f389d113fa28740dc8a3f09e211fc3de86a110ea286456e861b20e2278a084c099012a1d4c0308379021238dc1d28ac08213026404a875300c20de40848e3703f70e945674109813210ec04a875300c20de402f810917ae34dc6c5847f1901042604a80990876017c20d875300c20de42788e37021207ec56e8563153a11fc6408a6083f721d445388b511da2d944b9867b0dbd04261d28ad0813302543a980610132172c21786bf16ba026435f8d91012a1d4c030837900be38dc084831f0ba62f2c6ce8d97155a19bc2b290b282130de471b86bf1b2207ec150894906f2157c08486fb1196234446481c10f6a456c2488bf1061319ec64741fb86f238dc35f8d91085e172c2e98bcb1e9a23b446681fb155e36642b28fe0813302543a9806100be02641bc83091c6e0c7e1d28ac486130de45e58e3704030e945564099812a1d4c03083790e6e026434686b90b4e31e4331409980be02543a98061043602640848379040238dc150c3a5154908061bc855f1c6e08045e484e30b51080610084e3074a2a6a100c55f0cf60d6c7708e610dc504261bc8e37074a2b1a07fc1750bf5026602f80950ea6026403040e386f238da04cc3790ba62f2c71b80991df619ec23f90b30aca2a5a04cc3a5155d025604a8cef012a026437e86bf1b221e5c70380611482304c6f18bfd0ba6199c3468e0b117e0d6c91682b48133025404c80611482042404a809900c20de46f185d300be367c6b4888b1c16138c71b8adf0ac227e446f409980be038c347809918ee35fc50385091a9a0de48fc873119262b146f0856109c61e5c07f82b31b52047c2ea8e47069d0266347805f1116038c04c879301fe21a46498c5d12ee31ac60781b917be040204cc68f00be222c0718099189a317464a84e30f2e2c9c07f8a7918d61584379409986f21a3c02f888b1a06026469e84e30f2e03fc8dc83c91ae61ebc2a881b90f7502661bc868f111613c48dc82b307921ebc08f85510372214a04ac09519be025404c86fd0d7e36443cb806117ee283c6ef83790d562ff4333868d0542379204cc09500be106c284809900c235445098bf71b06283c1bc876507d608040848de484030de45078a130e6e1da42718e3715920d6c2b086e1116622c4321885d0382456c2ea84911b5a377c3a7872909da140427f850f22f6047c1cd409981c6026460f410191d6207a04cc68f00be02643c98c9301fe27ca04cc3790eca27ac34785090ed202644f28bd51a6a36041ad83eb09c61b8445988b10c8607048ad8d6d092203fc0808d7c81330de4347879701fe46e415987af023e07dc1f983d91c7e334204ac099012a1afc6c8820100c230045128df306f21aac5fe86670d1a37e4150c35b0dbe22cc4ae88b084031e5c37e40958132017c20d843b040201846ab8c4f144a04245148a2506f21d941f5847f18021cdc3b48df9012a123c456835b0dbe19c463d8df28403038c610868f0876017c20d87370ed20de44f587650402279c5eb8d3707d6324c23f8d8b012a0d6c36f86711b0e1d2c39484ed091e175c6b7810101fd080627883790d1e017c20d879704c646e415983c90e7a1ebc08f81f70aa20fcc28783d91c92216a080c77d0d01026602f80990dfa1afc6c8879b0f2e22fc030837902022f846cd8da10ba60d6c3218d0a82030de471b86fd0f2e1e6c45f86bf1b2210bc2e5810103f73bec094c47d097504062e98e0915c2158450f409980be02640308613020234fc4f7847f0ba60c7a084c68d192504062788731013201841bc876513d61cdc2e9810902021a3435c8c930cc6009401380d101aa27844a585f1106628fc2f2847f22ea4054184911082133bec23f8cbe82030de471b8d6b15c211fc831887510be027608489428133038c02f868f0f2e03fc2ef8c97183608e483285ad0ed2347c614848912da1a2c10081b903f607fc71c845b0e1a23c415a8c190c4a077423f809d22664054863905d211219f404c81750202228415081289a3f3bec68ec47f1831325e3cb837904c646e415983c90e7a1ebc0fb855103720fcc1ec85ad0ba61e3c475887313f2236423f8cae96bb1a3425d85f119250c7e77d831f1b422d74649c37913d61d941f586b9181e30f41e381d1259d1a0639b874b0e5214043404c8f86b61b7a2d4c67b0b5132061ad867b012a1b7a63dc74f22fa1ca263cc1ff0565310656e88a711da12425fec3790d7e169c0e8876513d60fac1b383c7085245ea5e5c5d309e216d41bc855f15ba21d4476845b240206e41ec915895bb217c56e4b6f88fa105425d4a1f856a0c7c475847d10ba287c25d4b5d9b3619fc6d049f989e2217443989f90a192b76084850e92bb07048ad849091070de43d781c290ef21c42d14765828e0a541cd4109823e0aca071c76507a62ebc3b283d30ede04241c180610f2e257443b80ff0bbe0e0c5d3847f013b174c77d831f17621e5c37e87530c4a1da4244896d0d1644cc10081ff03f619f480a905d218e2284071927f01391d96084805f070601843cb86fd0836257443b8b5d16ce1e5c37e87330a461474443885f15ba1a2c3b288831afd1d9656e868b0e66147442f8523110e1e5c07f86fd0eca220e44183c895bb1ccc29088710f2e03fc0dc8add1afe4b146b94add83721ccc290887108b61ccc290915b15b91d966f08da909c6) (ReplayFast.packedGroup 6 0x1a023c8c87112d5169e1bc87af07960e6c16e811f11150c162d386c486031ad439783010a46148451d88b30c7e1b7c17f869486030c04459889103823b3c18286948edb21bc34a475b8cf21b12382c72f21b614d438692c519d11bce35a86a717b91b163ac916b1d9d1a862b1855515691a0635d8b7a8be31e8c2994509877a251a0fec4f30be2168a00ac05f002a07f467543159c9222c20fec1fd002a33ba0fed1ed002a07f418a8cdf0d02334c39784f30bae45d465a431583fa1e5c00a873500be0de444182b30372052c0ff81f708363c241fb83f30d8a1bb41ec83c90aa2337c37d8d430a1235ba0fec0151752005466980150b961da435086a719be1d1c2eb81fd050e1e2c47588911d9e19dc67841fd802a07f42e587690d42337c14183148a17185c39784ef09ce223c40a89170a160e4a340c95f18410c563538c6519061bcc2eb88d883fb172c3cb801506f247e444191b9056606e413e811f029607dc1fb83f306ae0f64340877103fa16bc66241fd97da0c540fe46818d02334c37dc74709e6175c72d878e8d03368c0fe8ac11af223ac42e8eb48beb00bc61d438f96be27fa18ac6170d4e23ac44887730382245c18b88690d3107f61c78da2815302a485040378f42242200ad1ed002a1e5c39a805f006e17d4611873303fa37546dd85ad0f221d6a0fec05f002a00dc2fa8c230f2e1cd40fe8b850e661bec44e838883fb1a8c5bd8f22806f005402f81fd006e16b4672805f002a07f401b85ad19a200dc3b4831512da301218ac5d50e8e00dc2d6876d174e339c14388d8806f1e5c39a86810b923c2435187c319ca3364397852110e2148c47592c52296250c0dc803705ba1c1418a8bae8f871cd43cb86810b923c2435188a119a21cbc39a87970d02172478486a30ec7148c08046818f2e1cd434087630f231a8c5bd8d5a8ec71a0439787970a461474475885f19ca1e441ec875b1ae630dc7578aba8eb7148c475879107b214844388797258a250c0dc808b256a476a340c72f0d4e148c47588a1107907f600a87970e6a017c3b481fd04721a042e48f090d461d6c4b68c270e5e342429188eb0ec60ad43e18c748eb71d6c2d68c1e8d031cbc3b486810eb625b4247851d10be25dc3b18c2690a71a4459347638e5e185c6a78763006e310a3adc6f30e5e0fe41c441fd8e5e00543cb873506f2220c8dc82b303fa07dc13e811f029607fc1f98f0907b21a8c3ad89d110a6106c29188eb12e527466d48e3f1afd00568f68014939749341f8401580be00542fa897f98460f4c5d545f58f2e017c1bc8883056606e40a581f707e60f64670889d0df61e3c475887312d64b146b8401580be177c2fa875b139627444bf83d313c2005414285d302f62ee4872497f92fe27961418b8892ff174c4bf801502f627924f3ce450f1d279668e90e4939717d43ad89cb13a32fbc61349cb8bea1d6c4e887690b961a844e549e1939627461c586f30ba61dbc3c588eb03821a541828b889397174c3b7897f07a62ec45d2874711b125fe2e9876f0de630a446cc6770f1649dc767475b8f2e1cd402f8379110646e415981b904fa07fc0a581f703fa3c241f983f707b225fc3ad86c50dda3b2439e85d30f1e23ac43992c512d6236423f8d3292ff174c3c888eb10e625ac6654791a57233623adc7690d421e5c1f983d90ba61d6c3c888eb10e625ac5e74791a572336a3adc5d31df611f43c888eb11221d6c25e495d8cce3b422fac95d0be925de6318c55188a154c62f4973a57233424b6c5cb0d4117d62fa8c1e92bb1dbc3cb873500be0de444191b9056607f413e811f03fe052c0fb8f0907e60fdc1ec896d10a61b143768ec90e7a25743c788eb112225cc4a38cc292e735047238d3492db36a47238d7e90a7185c4ae879111d622440e0885292bb17546684853922e214c34c40378b5a1484438852311d61d1c95c92c5006e0f640dc9022929716b42ad8e852295250e9628b0d2571237e2718e548617174c3988523061623ac61848a18b5a1cbc291852111d621c431f85d30c2e1e445c1878a912b09f48dc430b8ba616b4291852111d621c431f879108b61a6c1ec8b808603185c36f8301061639a434a488b9cbe1a521fcc3f90d4a1aac3538c068c6310543184869811e214e20a847d097920ce3a387bb9e5a17ea3d6c5d30baa36aa37ed17125891bee3a38cd4862b0a1c18a46f38e8e3072370c5d30baa2aca350c6bb13951a5630b869a8d171da47448b048d0316d42d68c548cfb3bcc37146438a3e185c34a4613885a22522f8c7ad0a6516a653a86988b4f09f40e1450988fe106484a8bc710c206e43238f0d0795123e7918d5a887721c4447440b8df202e423a43eb881601121a7c72f14750c261de86328543081c104805302a907ee1a98f16821313bc75140998192179a04ac6bf1e29018645d85f880bf02543a980610212172c21786bf16ba042435f8d91085e026404a875300c20de402f8e3703f62fb46bc8dd11292373456083090cde158c4bf41fb86f238dc0fd83791c6e017c55482a1069e0e94553434f86f238dc35f85cb0b5e13c41a78a6117f6158c094c12913b90d3e1bc8e3706122b742b18a88861322d418442a186f2362c6f88ad10b5e13c42b18c408213026404a875300c20de43b289eb00be106c21d81090d1a1ae464985a7004a))) (q (ReplayFast.packedGroup 6 0x233e26d8478918f226444f40a7802a029c2c08015113b1714445c79d23b921de2a5882f0a8920f638c920e8eb71d146e246538e3647a22bfc6170d31029e00a879d014e27642e786792165146e1d08b88861716bc2dd8cb285431cfc817411b9cc63b82053c01505420db4389830b014e1e643408ccf0236341412b85c519d2194c27886170e5e146c43a8ee68a37106465f450b8b1e273a053c2a1061600542e280a704ae1e749a540a7907a0de41b680150b8a095c3ce8c2b199e029c6098dc91bc60f4c2d791c301be2b7a053c0150f3a095c39785c50c2e21d428580a70b5e139c28d885b0e1a143c08f8207037215fc4ec450b97ee36b46f2830107a60a1c285430b802a1c6c18546538aea273a150c2a10b4e00522fac8911499169e3ce82570b8a4d2a150c6531a0a00543ce8257107a17d439785c519d2029c3ad8beb1aee16bc4ec86110b9e163c2d38c6f05420f4c0dc86fd90ee14822d3c5af107a169c43a81b90df91d6e3a3883d199e16bc3ad48838e8e19ac3c548758e8e3372329c0150b8a194a437c9690dbd1d6e2eb87110f1606e4475889d07951c463a385d709e61bf672d878a8ca7095c25bc7950b1a18421bac0c90bd10c2e3ca8374840316341cc411b823616bc2d88d3e8237360c2dd8d50814f13c42798d76813b17241cb405f959615746d74015813a005402f8cea802b017c00a809d014e3804100811b096d08061d08c88814f029c04e805f1709029e37e830b2346017c053837904020274345430b80be029c389865306f2027418546fd80be029c389865306f2080404e87110b921cb46708cd50d1604fc127820712fe06e437e4711813a017c053837906173384663897f0615029e04e805f16f2029c02f84b70402027438891a30d151c46053805f096e1ce42e4886f040202743968ce119aa17444bf888a814f029c25b45078ab2141a25bc201013a017c25b86c58742308a345cbdb1845194e79185cb10dd12de02f809d096e0802283c565156d12de6638bcb19c1080602f809d002a33ea04ec4b719de12dc100838106fe0db4393809d0b92141c2a8839705ce047c0a484150ca61a2c49d893f1c69194e04e82010e4e17242838551072e052417384b706f20dfc21189668a0f1c44283809d0b9212dc100836d0e4e2ea430b86a7050e194c43d873f16ee1b1433a8cf08e23141c25b820106f2220c5ca4507802a12dc679409d813a12dc100836d0e222ea42838cc50eab16bc66f45078c2e1a9c397828707a6300c29a851f0a42147466287550e12190427391d90a0e42aa388c4b704020de461044b78e220e8425b80151a091c4625b820106f2309a345c28707a6389448b44b78e221a2c25b820106f20e041bf871b0e4e231c8d188750aca23ec3ad487584020de443a8b88918f08041bc8b89040212dc1bc8875114b157c60d4875910612da3adc5c90aa23d741cb82e7029238d2345c68b0e230e8425b468b84020de45c4820106f208e425b8685002a1c44345875a8e231a14467875a8ca71cbc45244b7802a2ecc00a872f04020db41bc8617013a1c9c61585c90d4e0a1c1e987110a3a0e3e2d68ce8840308046778875071e468c4638201096e194a1c7c8c7040221d402f87390b9221bc3298ba90e5e0a1c1e98cd319be13cc4a1867519e22ddc65a887b17d211fc1c7494397ea172436284b70aa204fc53948c78402005467948c38e9e1ca4311c6210c45228635d842d0975222e279853513a61c341ec90510b4521d604e83a10ca708046108653040238dc435c3a515111c1620a8a64884f109c16f4653840200543298c848cd721ac2994653814e0272182c7070b45080610083a10609120e11d848284030c14100888b0ab215942af865318d629e48d18c5c8ca71c142e983050402222c2ac85650abe21d435a85510bea27ac00a868b0ca6468c60d465394da23e439c85c909f2272440282e7029229ac20a842308fe19ac3298a768d1715642a8868b14de230c2ef824f0c26108c62183b508fe39ec897488b8402309c44582011711227616e81c10d29222e18288838e7e1d6e35382830eb521d65c88b8f23462962382c30504020e8460f468b8ab227a4629431f9d422322182c201002a027418287050e7213e42d685c9107a1cbc2e98c2b0d1606e45d9828707a6147429a870d063e457a345c83d0e5e0e741e5868b07b20b7439e878f24fa23ac1e981c10d2a304a382c305002a080443a81b918561c1466e48758b5a20f4397839d07b2311c475852321b630aa382c5ad107a1c1218fc70316950c1600a8ce88403029c04e8201179638dc182831e90df1a8c33183f8902b1a9c36246f38ade2722182c55f0e7e1a9c33c83048403027471b82010de6027433c886f0aca2052437ce371505205639f88950d89027602f801519f60054679809d002a2eca04ec815013a005441e886f1a0a16d41e9830b19d121be00a8c2a90d31aec8d6409d86f21cec40a8015013a37dc0e1827d0f5e06e44348df90f86355c463843b128d21a600a8c591bee0c04600409d802a2ecc00a8d05002a20541bc8e370b6a21a40e187af0372116c43a885f013a2a4a434c015102a0de415985b506f238dc5648561038609f439d811f10d235443e183011bc921a620c8ae9128d0c0633b8300907b1ad43538c12902b005466747c38f36) (q (ReplayFast.packedGroup 6 0x3945c0849d013d30ee30a81c8986f278c4fd4c319b0e15945554acd8abe158c5664b5596aa04945874c1395661bba378c6c90de1303e2cd918b0de1300e1ab8ac884eb0d4491a82ab04ea46e2207c40f26810c461e783109803348c68640b580a602d25fec37b23712fee36082911fcd2fde36083c697eb171c21b82e69567137c559467d8d5a0b3c16a867d0c650afe15f8f2b1f0d0afe5fa82bf057243725fad0d3059643e25f8c5d31e992fbe3a185d1239919ae2778747257217542a9866a97db17140e94a9d8f0a0cba025c04b15392fae02d82e697d313cc76249b589be26d25efc6bf06b92f762e482de97b707a40ef8fde97af0d441554bd58b8e0baa5e7c7310b7a148a5e4d13721fe192c8924ac5958a3f2a4f7c9ef1f812b1681a81e1205527be81481e12065272e4f789ca94bb0a041418c8c93cb279461182811755279614289e493df19cc33c867b1bf5189e02786269397272c70186711bf9272e33686771c110cee19d80dc936b0d54368490f82fe064c0ca8f6c84f309e417d48818b822b1243fc65705590a7e31d829e90fb16047ad4117822e05c2427c18b04761f5c79d415d84264d440ae482d809e0a7414b86c106cd1f1e3ca8610869709cc1a582aa8f672e1402780c70fd5135602681548813135420480448d37100c19345ed8d7a0cb22ecc10b02d9166e1a982b08aef0f844e5889e853f017414f45278f2a15da268c97f006a04c4159449b874a2972242c62108b219821ffc4ef0aaa401c28743df828a162417443b38bea3fba111ce51044622441d5c3d9116626d21acc71b23710cfe3c682a387b227ba134c5010a95088e73b92771211073e12783ee81cf0f44291403d8c321cfc39687b3039e1e347a68223007a1b7c45988b503821e94487869b0c9a193c19f85290546039c17283df06b220b2073c33f044609a4924859b0766148c1d580e6876714a426885ed0bb221fc1acd25d170100f639f86190f661e347a68223039e1cb41ad8359057a193c44d87a5038222d4487869b124213442f78269109e149c1ff859b0bb221f4440803d0f8e0f7c24283ab0936148a134c3b304d2039e07392b0839f186439f811b0eb20af40e74bc7857a1b7a564c6170c82191c564862c90df1cfc1f983d90f1a23bc3da886e97731e6c1fa4a7194e21a62100c7950401190e39786428cc71af43314b959c021acc6b44b91a4160aba5c2c26b05552e0e265852d0ffd2e0626783fd08892dee21886c112552d7e5af899c9207240c2b44b79969615a44a8c9bf074225425b2c5b70a45246e2dc85b7123526de0df92c491f325441d088f8930b26dc271898496bf17542b44b5d8ad22d2e4bd899c9207175448148f991f226744bd8b0d8ad226fa567c431187925ee2ea899091f31d344df88f912a203540358069074623f42b981b5235639624add1a513e923e63a6899d00d601a4011801716962b3c4bd895b0abe2c3447c815503192c3603580690046005c5864acf96962d740358069159e06d447e4acf80d601a40118017159e23f25aec3a30e9a26fa5a5c74d137e25441d1857d11f92c360da8acf959e06ca570c56f1eb92b7e2e788e6959f093c0ab457b8af639623dbc7b70eb12b2e353889103823944564c69504fa0b741964a6f8d7a1e6c1b286f0944b217479749ef86ae0fc20f7c6150d5a23ac47688ef11221e943da81ee914314944f189ef0aa62892425cf4f0d76212a314c7450c5115de3a68576907302ac41c44b78b8612da2bfc6a70afd1a5635386948f4f171c450425584aa1e9a479c6a71e0120fe35f88f290271b045374199821606623d5c063102512fe3ce8d14897b018c80f4103897e1e1425e400182fa040c8d787ab0022000441f421981020862520ca4100290c3e397830e958f16c428e45778aee0e62562c5810c152b061be82b2956b16147ad49458b6613c4091850f23ce2512559c3491ce12ab68e886ee91cf239c770435f86660cc41af82fa9553035c06c86d08987021c04684c2954b1c6438d811c953b03c40584a9b8c3a10ac1b34a978b5e478a4b1c963040929e61f3800494eb095c4214a7389e214420b3c167036925ce21e897294df187c14583c694db0834104810d1cad25a602d8154915b22b44b48dd294d708a41024a658c3e28a252cc4ff082529360b2811c93b30a544ec4a0985ca2822188c2e5062129063b488e2947f10ac27d82de9477022404583ca94531ae47634a1f873e30aa0c6d021031a05e47b64a1d845e486a42cc02f10b120064248209041a0224400810d253e016c0028403006928661b2833294270d3417d4a078e7e228a400c033005e486c40080d913ff4d0400249fd8e4e0aca1bac0c506e927e63998f828eb71d1c3ad49f386aa1b524f5c52f043127a66928f4e93b345ec4bf89d893c31adc18b49d9826a0aca4e9cedf078d27461e387250c3a187c1cd89a9826a00d24bfc37b06fa00d24b9c42b12e525de11a81b492e7052c4b349698baa36b24b3ced307360dec01a41cd839a0812471c5c511c5257e09e82669287157c64e46e18dc22b042eb8ab4927f39bc16d82d7058a3e2a3b5c5c50ed5043e08781110e5121d639f88749073172c41c493b935219cc4df48118d5e345a1f0c3e1102123ee2e2886c9117005c013806900de10fc23940a7802a171405385511115) (ReplayFast.packedGroup 6 0x132c07688431f82036419e8fd71f86112c92e885509d61b5c4bc44d780023f1c1178fbb010208dc7e98fcf04ca3ef426580ed10863f040bf82a513d500067e782651f7a132c07680011eb221fc7e888431f820d04004864b09ad09967e784cb10863f040508225045608a47ac8fbb1fa63f1c075852f04c921fe7e784cb10863f04296887f1f7a028411282291eb23eec7e380eb04c921fe7e7820f01da17dc0c09351030227520b5c84302d5215e3c286f890a33ef40318f589087035c155826b1f7e0ac44218fd682c346c40b048438cae349a401c227032a3ef23ffc52f08951d9e18c836a808b137402244c7846605c2224c4671fa9087e7ea85f31a29018e05080631faa0b4416b8fbf1d523f12108c4651f9502867e08c1100c7119c7e587671fae3f1c6918fc508da0d242378fc91fa202847e080bf1f7214b410f80630fc64b7422487ff098e08423b3c3e71a463f120b1c2d71f89018e296818702c1002e2328fd08013087c031800924c24a1c948800f054d0026004800b02c513262669182867308dc2f4433785ae3f52139c7990df21e144e74215811a00847e68fd51f9e084e23380671f950846324864b0da61ba47ea41a380d203e406e416b85863f02033c0ed0476019c264808502d63f14139833724c2085410b821304223f1c7e98fb91f763f5c446884322a905ae07684c908da39940b58339042608447dc8fbb03463f44401885524ba2e042928e38867305ac0b9846d1cca347407684c90bee200c42b8599048905ae19c8fd308da39947e480f901da132423787eb1fa2006c401885524ba2e045c185251f7208d40b5433988da399407684c90be6139442a925d1a3e2e0219bd25d1702149419b821304223ee471c8fba866f09cc0338085099203b43b3885108de03b42648fd11a52200a139c335066e0ce47e18fc11fae09cc43f4d2988da3992693c2d11fa934967df82cd1f89348e69182bd1f81348e7eb83530cae3a041648fbe9a3f14a468ec46f1fa1345607786db09d5135e2378fd4881f135c2074d0985823f5264ac2d51eb130461628fd4964f01640a84ac5958a3ddc0c19074958b065c79f4a519cca4162253c4a720b612847e744a7894e12647e64a2d806609dc514843e93ab084c296816081c3017421f403981c200e24aec05b02ad004671d84bd00221112493c92721a60b6c7bf4927859e0b447ca47d794a22d3c0928b088f2708c48cf42bb85760b1c7c441198232071a15fc2bf124e1e4c3eb82bf124e1e4c7c04927857e0b3416982bb1f151f5e1608f7e81271f5c4278f368043249c01086b90cce3a7404980190056324c4ea8a3a8043008433c895c92df1714128850a9227052c489495d92ba28b44b74a31885e32224ddc42f17bd249e51889ba92271724608491192260f54488491392260f5c49348df8b6e237a2ffc4e30bfd291627785550a1d28f60938d2a89871afc2614a398b02273a488c3d3122128de2188e271265130e2e38437098528d6218875c946717042c08a94946319ec0104a2d87420082513c01900560a724aecc930042024c74e8eb912ba19ec518495d8cf200822d4c47f0d5216a42d0402193860084067802d0cce25747a5804494471cbc5134a1b8d8645da50bc71b0e4a196a502c087011628141974a0d9daa409a0f2cfe9213607948184a05810e0064045802b0d820a741954793858e0b6416990cc80430b6c010426383ca3faa0e5c79b1c31008633381cb04c600840158c49092a1e4a010c0cf019a032c01080c101263a7419d86d10cbd275614b8725078d098e13180c10032199c4ea49df9926024a0e5c66713be072a501cfa91589277e060801913ab1fac59389c28397277c0e580cd0196022c0448667215a275438d8d2493bf072c066802b0cce0aac3c9c0cd0196022c04482012159072e3c981ca93ab033406786d51f56192c68f4793810e022c62480930d820cba226d0fb0c96445a0e5cd09039628cc3368a39019e033406580210182022c0448667067619dc5228d2304031c6c8ae41cb8402006406087930cce462423581ca8403033c06680cb0042030400c866706761fac2c98c95089a199c64a80c100321fac2c9808d010e080468a89d507311136046874b010e199c226918913ab27543be877f0981275636589d71406275433489de940702345018a23147a34bc5064a038cd2285c5168adb1405275e51b8a1b146a281456d89d69a133424131cd1d04c534967648a389a3f033406786d51a3d348e8568c4e9a3f033401582ad1f2d3476066802b055a033c36a8f970c9626b268ac0cf019a3d22685c0cf019617a2684c95d1385325e92e8446992b033c06585e50a4e17a2627cc49189d324e04580891ab1098e64989c3019e0334333874b04c61e4c3688faa9927033c06686d51f55236e35f88da8c6313b4381863117b9322635f8366990b04cc0b285730365320e2e38437210a20fa640c6a90b7e148a63dc3310666403c9264b5b96b623ca5a6c5b90b6a2d3263cc4c50982105423e8eea98ef093c09f8bba98d71b0421e8f9898c70cc462fc0f5015d31761eb85b90a4531663c286ee8c171cdc39d860a98ab02e41fb4c53873e2ac2627ce9d01253136231854e988f0e846124c4387423082620c4530a9512be35984af1dee18ca305c32302f5039612b860a813f)))) (q (q (ReplayFast.packedGroup 6 0x4fc2c48a948bff16dc2ff42018cce0802005c355001521fe3cd83690d721a3437c48558e6e3ab232dc6bd06ca196c50c47e188f61f8423c42138456084a428c14308660ba2223c6af088d210e3478f4a90831d3412048278e623a4a40dc583072d206621182e6863f0c7c3ac46fd8b6606fc37e48038b7631f2072c5c501c91fee3618f088fc71cdc7aa44458e7211123edc7990b8618323ebc4df1559002e39b868d0f7e26ec21787230e3a1c5c30f862708ea0a5c02a800a88231a24208411b8d4a046a1c9c62d10360e4a327c6190c9d1f2e1eb809b0b7e459c18b47c58d6e31723dfc42f187917d635685f511e50c5618a86dc8f77304c37c47ab8b8e0b9a3b3c54b021621da1c9c36f079a0e4a329c65323711c2e02581ac83d71c344398535110e07ac2fd47078bde0ad2375c7330b6a158409286eb0e6616d409288188dd71c1c74946e78aa6057a350d1d71771196e0bd829d0d7a4b7a324c3a50cf22a2a264c4df0da112f626484bc8c43115c10043bb8dd61b9c3c34305a40223ac3fd8873060a0eea301c3d707a22f0a2f1c7311915168e11a89e31219166600e802f02a115ae3eb856b0246049c53b456b9556048462d40b381e602ca2b3d341020515063ce8f08893f126424f87ca8417016402a820a831b0b940c644eb8f32097445444e591820a440b544e181e6135e02980ae808715f402144cd8ba61eea265c5ad0ba63a142d144c9858a249a25ec92705860adc7c3403f8e161c5401f444b805e006c14d444991820c72223c4e30db911163cc8e3085771a9c32142b98576442487582b91f6d0aee15d8f9705a643521fecf7b0be63ed21fdcc731726464463a43558f361af41b286f8868710644fa43418c361a0c4b0433d8efe131219bc62108b2196a186c4571e3d0c1e12d860e85ff00c400f814e846b428c11a85630aca35ba163cacd18610a9e2e8894a80cf019c8088ffb05fe4032132c77d07e109161cf8c6e846b428c6db90a30ac235da117cda70baa373210fc7ad1ba1086610c8ad31562154c55f421984321a8455342198abe288210ac21520ee060c7bc4215832605fc7b74213a366179a108c7331411083e6298c6083af243c56241918ae627220c6c6a5104d06062168bd482fb10c41748723187905ae36082ec82c71e6c472415f89de10642dd850c82bb0a3c0a6839a81db06340c38197032103ae1aa8e74817703d402a80b12466172c462836a80cf019c885830721b9019e186830321b101963bf820c80c708bc535400ba376040a000c00b00023252005c00b1f8900fe361886c80270d0c3b3400b80023d6416782c31f7e3aa47e0400180261924031800101d63f12000cfcf00c6004c324800b1f963f5c0338fd5004201a400084cb02ba0d4c06e84d9007e3f3442a83fd192d018e0338fd501f2058a009c0671faa008405d8fc100c6031c064801280c7002c7e580671faa02ec7e0864b1fae00840318fbd00d20004076815d1f8a0d240328fcf01ba3f3426584df07fa3f4c22391850f8905767e080671a1103b60058fcb00ce3f5405d8fc10c9603ac7e286db1f9d03ae0058fcb1fae019c7ea802100c63ef40348001069201947e780dd1f9a03ac26584df07fa3f4c22382170be6210492e859910aa091427281731cca014602887ea8017019c7eb800b066e3f1205dc0671faa462c8c08d2481431e6462c40679f9e019c0318fbd04263f32033cd231f8a018c7de821500023f5c032c4d90692068a01fc0631f7a132c26c84df1f9a3f4c033821e8027000416082c71f8a068c7ac400f8a820112005c4dd00020d240d180210891002625e844480033f3c07580011f96210c7e08009099a3f4c11a823104563ee47dd8fbd00163d640be84e1058e46bc7ea87bf007d002e0008fcb00163f3c00484cd1fa608d47dc822b1f7a08c472080eb0bee06040ae40099f9e03ac10780a11f7a00247e38233045e08dc7dc8fbb1c823f4c2f9817f001e3f4429581d702be078c3f185e30c061f14272856b0ace1abc5e782a0801f05ac7ac8001042100267e780eb043205ac7ac800901423ef40008fcb10863f04032820f0682004c2cc800f1f7208d47e985f3048a11944018fd0801f210c7e080651f9e03ac004820f0682498494880011f960a9c00784650f5606047e840099f9e03ac0008fcb10863f0404080bb1f7608b411782311f723f1c7e980090a56002a01fc03f08be3f22050c8431f8202841618f5881d703ac07688508433192406c80d70daa3f5a000cfcf10863f04032820f01b2035c26580011f7208cc1168235044e3f1c7dd8fd31f7a0d0404080ed24c2497410c8f5909921b5c13285291fa23f5c19e86490da50cf622382c707f63f542348fc884cb210c7e080011f7208cc7e38341041e08b47dd80811f9e089c7de80ed046a3f4c03284c90dae132c930925d01b2035c13242199f9e132c0008fb9045a3eec040820f10863f0403282271f7a03b41198fc70682498492e82351fa6036406b84c90dae08647e8852904cb112c32486d31fad00067e784cb10863f04032820f10fe3f441328fbd01da00042978fd3046e08c47e38fbb1c820d0404092610f5649740be8f59043311bc2358fd50fb63f22000cfcf04ca3ef407684cb00023f1c1178fbb067a05fc10c433d89ae3f3c1328fbd00023f1c11b8fd30be6) (q (ReplayFast.packedGroup 6 0x26c410b859501aa03440368069034e2de439d8267047e179c5a58f93057a3e7211fc84901a6030c00b882b07da0c941b588551069085e4d88c11001a0354068806f00d601a47b68fa7132214bc2f38fb0801b228461b4009982226c406a80d10bce23f411d89b11822168c0b9899d00da01a46188c13123a08fc7c78c531826085c03780691f4a134c00482a50019314e03580691ed5304e035806918263daa618c0691f5d304e03780690a5e3e922d1c06f00d601a4011801702a2168c2ca8f631eda3e9c8478fb0982323f4037806b0046005c608919302a23c9c159806f00d64092608c9b11e8924ee48a898b127616e42af89589803035401386c3078928361e886fc91fb23f41278b9691fb008c00b8c01141a055479a88fc9773005c0128bb9052d28364d88c01141a2de2600c655172d2f0e35d8162960f2c1c1cd4bb99092005c01288451f3d26c64d88b97937e0e9447e48d591aa0b0c78e4b9390aa0a6a4d8c58f16f919560358069049e26c20fac897013619540fa4b858b222df6035806904ba06d251cc6bb14712c1e3938f5a95ef1c9c16f4aef9e8a464a2d0c6b30b4128e6037806908f21a344454a178b12051450a495b8d6618544ad4a0d80d601a42be81b4936304f40d645a5829627f45ee45838b0616945bc49a3934623cc4d8476b9092008c00b876b02a123560348f1d056e22be15e8f80901b1af447247ff8b8222ba3eec5c10c0d1ece30a86690c551e062e08a388ef71cbc46a470b95de2e5c1eb8b068dbb1d0c4c846db879e0f4457b41fb8e4a1c6c39087270cc207ec50b46518b12165e71987250e361c84393814523de1ce41748a150b2e03340d08f17076e06cc23684610cc1165e71987270b2e194213cc34d04f1196671c870a8caf2e7c1eb8b108ca317b426884231825165e1bd8e328a5b1afc21b85c721150e6634784310b0e0e643be877f1c51126624c86dc8a571c5c38c858711b905f62c4817c8a2b1ce408785151295119630f826b078d07960f28a0c84731e043bd86ee83d31b6c88c41e583ca07a40ef8fdc844308e45c98c7082c30814008c01524350036110852f02c21ffa004c011001a0022077cbc301dd107e1ba860885d702e43f342358fba165c20f40ef81de460210ec3a1184d086639787311b29073e2c085c105d506a611a821881df1ecc02781a90d062034393826b053a195c32884670cce03bc0ad81cf00d2104423781b10556033406b80db00860f7c4bf841308fa09742f3821d08ca14b4295912a88cb44a42979142866b37b47018e011df6376210eccc119ba334c8308cd08353073c135804f00d2300415982ab019a0d4c10e40efa30203bc0e7826b009e01a460081a9055603345dc87cf0566087650b845112fd06a60d481cf01de196423841a984d6073c0778c010f6611940d482b31172285a077c0ef230104660a182e881df3aa491a80ef0f9e0fba077c04f039e1ecc3418b850cae11bc2338b7d04d60aac19a80d7246a0a741a5889f1d520fbc406824f0232420484680ef210e424c839821d21052df6034804f04d61ecc15580cd170a2df406d80d7246a3aa432b83f10f3a3042609d15107bd2df602184ff16f930462f090969803013c14e861b10592fa63bf83f6813f1b0c8c64041808207a404f4bd584ba18220e7c46d039d2e16027849317712036135880c839f2e147548bc304d60d2c3d992352302118450b804f05660a5c14e863d085e0cbc0e7883a8807100c21783c4970b0d4c5c24bc38f9e2ee6754923507dd2ed6088914c845718441158606961f16c430c85a884b70f441e68b0e81fb096c07e4aa78c2a0a145534b938bae319224cc4a509321a6240ec73910392b562f78ad495cf0f345734b83825e08125aace730b7a16ec5a34b41809e20d2574cf3322092b360f38bce958b0f5c5da4557958a155c54985551509155e2ab856319b92b165418cc10aba333a418c0d7018a08cc1138830899f287410244c1899e4b6c5c040f58f32170c37c84c101ea015a558c5bb08322ba41a140578982015c25d4aab9556357c35b8c0895571ad43598bd2838b13640e24aa78cda18ba54ecbf50e4620fa54bc72f0d5a039a54ac4f10f6d29f627186e294ef157c76043058ba60c12535c031003e055a3c4c8130f110c160df85b30609295e27c8158944328845aa812302423182510cab114ae049c53e4a1983d23bd2504d15b1ced09e638d87130e421c9c13c49eb9cd60f341ea8b34822b045426341438266050c01a49e39892476a401c6b31005193e3a2864e80871d3c02147ff89a61ffa188c6ab062121462d88be890031da440044cf899e39fa40dc5c1103517b62c4885081cb1e74072403f8b8600fa19bc74f066d109e2e3842689c30d942f644858e9e1212264c56f1681110635e8a188407080c270400389be4a048dd8005000e0d2426486e91e7a00842208003046e068a46cc6a711b112fe2c284be81bf170c06f476d8d4e1db222dc5af08b527563cd91d2939305ec14e826d153925e6079884c92c3468c0e941f981e607e24a5c05923f902ee19180ba83ff08c408681ff03a5249e35c86c708aa42fa486c5c10b061e5430348c58b8612a635f84a88ca71e6490a43518f2e194a158c351056116862db84190abe300224fc72d0abe13c429a8a970e1a127c2d048a98b92) (ReplayFast.packedGroup 6 0x2ae24d1c6b316c9142e12e850a933b19cc6f349978cf21c2a4c8c5890361262e3cd80210cce105c37880dc83c71aec0f180f4930b1e6c95e927a8133031404c497f8e5a148c475810117e225fa0eac01503a91ca639c87290ef20e5a4c1c6791b95260651288ea92ff19e46d2485790ae25ee23c8c2f0fd524760a6891c92e732045638b4892d71e6435d86ee92cf2fac1cb48578f3243f442b860692a31eec16f494b8d8e115432f466b82b619aa49dc6b70f95247609c8034860f0dd418348df8b1e22721b8c5d50e5a0dc236cc6af11bd0dc61b885230db2273248dcb4d0b7a2daa48ac3ed237124363c282e69217239c2e788248f0f13fc3c34907821a05422fac4150be924161f0874a860b06fc18289b30995240e2e089028adb15b452b49038ada181a182c3d1060923f61eb830e91f31e6446dc5c30c21235600688e126b208dc41248c3849e04f4133891f168206da460c24f027a099c48f8b41035922f63538ac88a2b052c28a8f5a917702ac2e58208916f174c798469585ca1a52450c79d1ddd08fe2e1823e83931cbc0e4488b83a61eba424c8911fdd2116447880d8c7e1a5203dc2df00f613f427d828f051200d2401cfb3030642423fdc5d123e11fe62d68bee8fc708cc2a747c980ba20d228ac14b13f9074e0e98e2b0896346a004c0090a29046600481188f7700244a541438012050a3c4c0090f111e4600487ba8893002422444e580121392124c0090491188e00486228f0f002446146a180121a82075c00901d51dae00488c08e97002453d433b80120cea2bbc0090aed134600484d08dff002455946dd8012274232ac00913b10f8600483e08c7300244bf45f3801225ca2f0c00912cd168e0048c348b43002462b459f8012236a2c1c009130515ee0048e528ad30024733452f80121fe220bc00923ad0ff6004919887db00243e443e9801245ea1dec00922f9037600480dc806b002401a432980124542177c00922ad0a6e0358ec0847f1b0c472422389de155456e42178ff6029a100c6c31c4107ae2dd84190b421bfc38082ef13e9079e4018d0c83c702b400f841681a317440688ec1176e216c0f1879081a3079c0f5896a81871ed43568c030dbd01ae08f8c9e80d30d0c1de815e804b22ec22340238012051c4d440138f321bba004c0090026008c012858d06a100960118009170a3c9a011c0090ad2173c2bd8b4a8027004c004879706ee264200bc6690445004e11f80090f2e212406880c300d601a400b80250652008c009820123d20f2407681d70e321cf4333814b04c217040ac88e5082a18ec48685cf05360c941f883d90f1e23ac44889a284030ca42c3800880270ca400485870a4a08fc004801312062672009c0090792199c3cb91e90e961c640118329047e09f442485c102b2239431d86a30026085a011c3290a4a08fc00487970046005c5bc858323d2080438c8257029e3d6a194c23f1e4e00245af823f00121e5c01180170b1a47a4100871b04ae0544159423f80123a3c5c28b5c842f00243cb8907120a088c485420180121e5c8f4871b16fa3c9c00487970566085c3c285c10ed5071e0c1817f1ef503560e1935881a713bc41340bd85221b044e9406f8f3a2712036c79b126d00363ce927080132e5c006857d12a2285c004877f136226740368c9f023e069c1f983d9132238fc4c5406d930200342be89b1133a26444bd8951142e19544d8899d00da047c4c5891511ee216c4cb8871136d01b6006857d137e1b742a88951142e195400485ab13622674037806d00d601a40d682b304762564100893a801b254450b89b100de01ac05e8aef001902f64df8951142a047c034806b036a08ec50b8655001216ac4d8899d00de02f48c985cf0bf6221c42e898b0a1e13b43808043127502f603780691316264447b870911a622dc05e40099362002406988f915c22de2069c009142e2e5a03dcaf70735009e0a588bd0e4e2f72009c79b1092005c0128bb9101a0a6a004c00905b6004c60889b111fa00344ce807b12f601a40368013004e0fb449f8c111362034406a85e70efa23f411d800d133a167c23484bb122a11f42dc85fb110e222443988cd017a27ec8a58a0e817b1b743ac407b8476267448d8b4b07d22c32013c9b11822004c06180d111fa0984004884901aa01b403480270046005c01280bd108a2ee43c380d3127e18e414d83290d86300421f888b034e327c0e385e105aa0b0c82790a521de3ff487990f100f643da069c025002e211406980c3047e0c940d38a3906d502f64d88c110026030c06888fd04c22124036806911aa12f405e87e307fa099c47281a70d86222a1fec9b118222de21f4c6dd12b102f642480d301860dac37688e516f1004e00489b1182223f45bc83fd042e03444d880d50bce1e6c5bc899d018601b4035802305aa0b0c297923307d2004c44f81c712f6400485490bb017a41fa297c06d217243dc2f990f2842f212406980c3002e009410b43fd81aa034403685e716960a9616782c321a1002660889b101aa034403680690012179c5a58f93056e3e12004c2a51092034c0618017004a00245dc821791ca0fdc1928b9306d5002660889b1042e034406a85e70f361df415288fd133a14bc004806d00d217cc7c982bd058a3e741fe923308d213144c2452f80d225ec7bc42a59822))) (q (ReplayFast.packedGroup 6 0x2f7a02bd1df18b5002e005800300ae1ae43cd866705ed015e2478bef18160d82005c00b0f36000c33386bb126e2ab4377836901b2137c26c84dd00ae06ac2d58253132e2d840d3425383860de444541a78006069c333879b13aa1cb4291897f05420f644f183f3111a464c130400b8eae1e6c00186670016094c35c82f7981e0bbc43f86b90042199c4e98295051a289401884d10fd60bdc1dac5cd02c50bde1da877485df19cc62342538006069c0058b3f091e0bbc2e9825285df123c4ab87da84a7190c39684831309069e33c899c8017000c3cd80210cce1aec49b86ef155a0da426e80d909b24d6402b85ab001606ac0d3847908e230bc21083f30c722c9a0d5c9bb085e48cc08141a78cce0fcc8d981ab034e099c3e484748017199c005851a8493052c2d281f1856603d621984230c71001e00383cf079a2e22003cb9f07a6305a001c0f50006203c00386590c91001e07a80030d7610b40f884390f4e184c33387eb237611d2001c0030b5603d433380070e6e1ae43f489270fe22dcc21283c5049225bc49e80b91d521dd44364249800e1fa41244007800e094c07a82ef11a9094e07a8253000d092620d8002800f000c5cc85b50b5e260a001c0f5000e17143cc80210cce0bdc39b86b9124e2dcc70c801323a60924754800310d90bde17b80f5000e0f84177c1c305de00321f0c00711aa03d217bc0f5000e094e0bd82f712de0084333800d04a611544a584950fea007433042f781ea1e64010866712d624dc363825391c223541b483e0848f00c427f8876839b1c9c1be8876828f46e413381470c71008e011839a80c708dc1198546800f001c07a80150042094c17b86b9124e1fc45b9898b082a10947468247039a018c3ab876f0e5a0e846138c1717122c3460d40638eae0bdc35c802101ea0054129892713161fc40038e8d082a091c3cd872d07e60f6403182a1023e285a0e6c28d07d2008c0e64661945a11d2321cbef079e2e2a17bc0f505ee2f7a129c0c7018a032412983e50d4104563cd811485ef1e6c32481159c6e093c46088c307e615f408a418f8c72008c15940078cce1aec07a87e9002a1e6c4ea893705ee190c7f187211c6e1cb45118bef171622641e78be3031e1fd4003464381ea1fa400a851b94462fbc5c5889916c20f3c32186c48377271c2dc85bf196903d60dd880f01e906ee28d8c0101eb06ec2f1879b0042199c43489370d8e0da420b80f504a9188e311866083771a7449387e90fe2109421a851b0d722dcc1468415101e199c43f879b13161bc4186828d0f3621fc01086390ea61d5c26882b30fd6047c0dd824d07e60f64606851310ba0a82606c3a5150506ee3cd85950376173442a4c039e162a025b0cb6117561a9c5d74b618d561ad467b489991322e2a593c7cf0565255e6058bee9133288c1728bee909746e4159844b164d1f6e33c8b608d3b1a741b0c67916390bbe1b080210cce3aa444c894b1806105a0f1c95705dd03d635d80f5049a212c0f187da98070f8c44f469d8a361a74600c6510c912e2e33c8ca48d3b146c34e848f17de30045cc83d70e5a14d43848b8b04fa300a605c72d18020b44601c2d70f95300633c8cb697171cec33382672372047c0fd8a4508ae19e466a469d8a361cec5118bef17320f5c5f786ab0d761cb433385230a4223ac438863f1716170c07a85410d392e2e33c8ce119d63d34831859d08b52d361eb83d11715271e58985b71635146e3338bdf101e1fa43f88b73082a10d414b826b061a146c2f1d10f195e16fc58a451b8a362ee41d08c1b15f230744e385550bc50c363a7830c92372d3448d8d8497df19e45d54beb84ba1e025efc6790d891a7623e869c97730f4c1eb8af8973319e46634a238cf233da34eca230d3a0b946524b978e86335a296c4370a592e4e4fa832c95df0f841fa4add95ba2bba5c2c0f3065d2df6146832896f313f41f4481d8d86207232cc5c9234604fc127820d0cb2081a0c8c14303212dae2df85b319652d9648e82b296bf1cfc3c64b5d97620f3c6554b4b97620f5c59149d998da10544ec82669693330c2d88cae8bc73a442f184ef024e3072108c6ab0421231e06b83e3118d1bc675486f105552d061eb83d315f52c361e782e51d221c0c75e44598e76008433381fb08b218e2214c42919110d160de83448a07216491382970a06468252bc67314ad2bde02a80590419295e57b8a5695c319cc5708e050d52358a4a8c43719110dc62dc83708a5b172433386bf0a5a2f7c09b89509613160444e47638b6e1d8a580c6c110d92bde35286b118152bbe5cc83cf07ae30e400a8b0895c31a943578d6095bb0f4c1e683d5177a00545784ac987ae178a51cc32914712b1e33d8ab58ce63032486c31d06ba1c8c4864ab38c3a187c48e47898d821e2253dc0d714cb03141b549fb93f611d21a2c2ad068a0cb252bce050d563032527c5751601285635c8667127a006c21a8c2f142a11d42c780b89473050c55a49518cce2a6c39b802106ce1c8c38e871712a1289601086670b061dac1b34a1790ba148c2898a4e808b01143774a158d720084333835d14ca160a507c57d18811dd63ba819f1c3127ee204810293eb39f419749d9823e178a4e8d03d020527363338354938b187c0a149bf990a00d248cc919009611ea4d8c6a908fe433a4d4c5650ab2) (q (ReplayFast.packedGroup 6 0x1aee3cc86530d7623e43438790918725bc2df88c28aff22440e088f316de15fa4cec7430ab2228a326c6a50c99265e5b58b130b622c62185c30b1691262e58d85b319bd21ee602887a814b02944514985993a328c65281eb1935260e5fc8cc6884f130c0a284268c57224442e862b0e0614424bfc08b010e0cc21f6c68307d925ce354897288131afc2c787e9085e23148c68409254211ca4b7cafd0b622c0a44ac13f14761fe64b581428e0b0a4475c8f292372109421a863886db185c44892491fde0db444a44e78c2e18ac38284e6884f10dc3fc842716f2427a4b5c37f05e2258e1e589751c55255e1e083e90b3d123e0e7848f05122c1a4a5c68d13751396148843109c9249e3468a3692270e9454747c988561f22330c63923711696341866088571694489842b0ca905262158638826f052409b876a923748d41a5889e8f93224c0a587c90b4920fe38d81cd089e18e2326c6a919791306260864c8ff320fc2618ab31905139676984e502d61c940ae41eb8abe07aa10bc5cb042d17ce2ac87f8807b1a9401e459f8782167a013c5f31226009a13dc68304f5146e346851a861b1a0c1864801879e2d023d9c6ad0f6514ae347852a88531de440043c18c3a10a210cc72d043109e61e08278884f13ec213449f8b5a127a266c5ad099919f616d867c922b1a945384577992615da0f7c67703dd16a62d885a887671ab41d9403d8ce600f2272ceb909c91d2e624874a8cab19540a348c38b66311245cc8b907a22b1245ccb29079e2baa445c5d9158205b23abc75707ae0f3c599487787a22b923abcbbf07a22bca380c7011d4d17ce48985f28eab29242ae8b2a887f016c21f47138e9e115c27c856f10ed1bf624789328de309f440a469d8d3a16f42d78b188d3b330c2d98b14895b12b42da8754867f22cc475833f0dbd092648982488b2f1594542448f8866108c48e832910f9035622b874f09f21d9c59640038de2000c06a848f05dd035633386f100062fec38940038e261bc406a80030dfa2b1c1eb87570b2e1a7237ec6f101aa000c1a082ab0cf61bf42cb91b90a0e0acc3d788c71c55215e27a8c5483d307a489d47cb827e172410346fd80061a7633d88188a0f141c59a83cf15e9141e1e883d71781035633d80d480bf141c02f43ed861a22e413d422389f60fa206ac0030e1e000c42b869d03f603541f6822283f704f439d86671c6e093c13381fb0556115c027805512c5165e333813d1c6e093c13380bd06f60df414a8a250efa1e141f983f7041a0d1c6b343ed90ae194438940d58e26165c42b80d5028a3b5a06ac8570b1e000c3a9879d04ba01bc06f889d07ee0fb44e5834706ae000c333872d017a1bf44458757156a0dac3e580c504fa03522cbc71310ae230c2c785971229230e00188570cce1e7446149158b1e000c3a9889d07da272a461c58f04ba01bc1fb834708b202f491140278296009c5ee829516f914562c08514918308dc9ac4899864630b2445c6731ac521b62178c890b861afc38e88e490d310c417488dd0c3a247242bc00310330e9454846fd8006199c37e8ae114ae0a444dd46fd8fd22fec10d466f89e6175c37e43ed80061c4c111858f0cce097403783ed149e11621f6c06f11420d1c12e80210cce01dc15582b3237203bc337807908a20fb41b5466f8cbe26d43074459816e06d611981b4844719ec11142ab8e760084333881884471bc438986670682088c13d830d08b20d4c155828d23710d0614a83408447000c8a987130de21fa43338bfb043619bc396851d19b633343f480030cce2fec10d873b00422764111829510311bc633d80030de120660fd87f588a218e23abc67b0ead1fc62c78e0c81bf1e7412e80de8fb72d3457183cf15f51f5e276857d23790d861b0855f0aca2a0a27fc7d709fe33123ebc55f0ab233023d3ccf10abe3332350c5b31a6919be0018b3f0cde1a843f48675123519be350866f0f4e16d42de8b6c8f4f361c2dc8b4e8eeb1dd45a885bb16891dd62de85bf1a791d965dc8ae48e2719ec38947578ce62dfa389c0030e1f0e8461446f18cf233e236ec3d516451a863508b530b72362a350c5b50b7a2dc234ec67319fd198622b88130c362f9c1864643836e042c0da46358ade2cb228dc4310cc9140e21684c4872f16241cb85891032050a27fc55519a5123e33380bc89071af44fa84e088730a3c0a08d1a88430de448a8c9e8007273400143e18e2607ea1b9ca030c96098e4f78bdb04c64272087c9bb085e1efc49b92330c3a159a052c7010e82029465c837319e9002e3a08b968007043c00586b90042199c00182f70eca1b741468a25006219521b0ca890ac63312001c00305dd08be11785d31b610bde392837b06fa06ae2c18c3c821f1924005811517bd002e1b086670006002c3cc82f70d72004c55684dd0356285426c84df1e3228dc3a98021181e215c3f587750aea11d43a884250c721cdc15989d302a218d408743618cce000c005879905ee1ae40098aad09ba28543cc86b900262ab426e81ab09b2137c78c8a370e6e1d4c60788570fd61dd42ba87510a0612f217bc6670006002c32481ab8f32142c12e87850c1e1f5c00941a788121c3a005c1a700162b3c30f87250d72000c0d542a185422bc41e88bbc85430f5c1e78b308357199c54d802116ca0bba0d3c00b1802) (ReplayFast.packedGroup 6 0x32dc39f849b0afa1adc04d8acb13060b447fb418d84ce19440a68a1681eb1cb402f80f50cae46e413383bd0bc61c6c392837b06fa0bdc2c182ed063a086c3be852111e6456c0b785490293173c7a640f589f23b4c26484310ade05343b5880280bf017c07a814904322d5455586030a6a1c24133811f0486126c0c68ae2848708645558b550a6a1c245938cce831b337465f8ccf0dce33ca0a4c0f500be46e41bd87270ca21bf42588aab0c0605243978cfa829314d438f8cdd164a2a4c67980fb8ab613da07ac05f01ea2d5430191b906f60d0417b85ff1a0a0be4365896f195a147c3238d071766063468040f5a3721c94393814905da1e1416f81450485017e39f805f01f603d4133811f0826126c27f86570006118c451449b84ba228403788c10c1d118e49783ff14c22e92209c5ab0fe22cfa07ac05f23721c9c07a40fb80be46e41be837b0e4a19441a0858305ee0bb407d877d04ba23ca02fc41300be1cfc24c865708c6178c39685231196155c4d744638d661ad424d405f88261cfc39691b906f61c9c37e8463093221ac0dd865704ce2bf42918537123a0534465876108a20aac3ac83e1133a157402f85650d0e2af41ad8c03062d118e8dc84130e4e0dec37e849910d62bf40dd86570c921cb428e8a030f42017c72889a8882746e41a0824304ce047c52542438e4a0df41bd858305da1e143be831d05ee1c9c16f880312ee247423182431e9e104a18fc743063d09de13b876b019a0ab2261c68d0cc9088e5fa8a9d0986088a5a0c6b90d1a24f259cc09101720cba596c57316592cd641d81f9035d25d66af8dd908fe3802422c131028200d2189c35b06251f964228fee83a70de41e5897503a5082e10587e4913337cc3388df8899f38dc09e824f04ce0df41fb83f3099e09fe02a88988093012413f841c92b7000c20d86d70436256c59a8bad0e5a0f3c1ad8e1719da138c65c4b358dae086c001841b166a2ea45d78ba110ee2e9a59ac003079e0d6c1d8495b994e328464d894312b632a243bc61910ed2cce70d8b94966310fc070839a922b358c3598dfa90ef11fc27189148caf195c1e7887696572cac5b485b1168d2cae2df85b31aa11fd61d28a4686830d0434187f507c12ca62ab88a3074a1d0c54243b18e5a0ec2593ccdd164a26545494acb99d62c741e890b0952b000c67b8ccb19de07ac65d4a45855e46045fe49dd874a29fa247c581091e25dc019837b02b91f863f087fe92b711fc4ee4949998e2c5454b8ccc917310644ad45138aae141c45185130eaf0f44589451383ce228c1e88b148a0f1acc3568cbc81eb03d41ef415d82ba46e41448a4889330e9454540fb84ce047c07d41c1874a2b2a07dc00b09fe000c39682550eb2232c46888cd10ba070432287b501f6228c28988b90a0e0a843ab8ec1148a126207dc9491d8203ea24cc6190931298635a86b71a89297e14681aa9497002c00183a51496155c5418a95150d017e02f82830abb15742b2855914bd1576530855d17c92b5e3e7861083571dac0d545ff95ae2f4c3578c14804b00942ff49ed9da61c4a4e7c9ed0d4e344201bc0370a39233e2a889ce8fc3233c3f0496f8e6225bc78147d38e5e1f4a0f8c56f09f207c41744ae39b7e365447b8dec95af1adc3588d6a8eeb37ac3598d548d431cb445187590eea443c46588cd0d41250e4a18ca295971564542443d887a2b8a531c2b5159623aa529c72f18750efe5828e2b01ae294a1a1c419077e0d0a0e6c71b08ae07324bbc14d15f502de4bb80b6887b2b5c3568a62829310f40a44ac19582061c0ca9078961b432c0bf909892df367c4b78d12960f1c6438b84129607031c06486d2925f24bc35986b51789276e631832c925f2f6435b8d388947276c251892e95fb1ad43598ba095f70ca437e4a2b8e5e28aa57ac0dd08aa11e23f1c71b0e4e08dc3f1431589c61d1418a4477889e11da579caf30d621abc3568bcc95e72bcc60386b71ab92bce35986b517a12b8e56b8a6694cb1df45324ad78d621ad456b4549989a152250bd1b904ce20fc2b78806831f051c144828f031d1b6e3cd86f88c071b6c3018b3685ab285c16a4ae1906205a20cec54f033a151251fc3e915361e1451f40db81b603241b54ac787ae278604d89e094a31e1c01a44a7894e294482b480385ce1e1417641999f66064c401819921910b86259800505c248e473e4ac5850624ea560d0c902fe424255ac803032e061c7b84ab3918e094a558cc93076d29c63d584c30651299613283f7040609e41954a57938e0fba524c63916c907a60f48818946f3e440c38f68945b065c0c1907c944b3ed4161910494470adc7c9435986b23b2250bc2bd05863e8216acf9705aa43ea50aca15057a0b0c7cd4a159f220b5487a4a038016228a4fac6b1216127be22c83f28cdf0f4433749e39d5248d41f849d98062007c0a849d3900e099a289c8cb10ba233428988b9917214724e3c0c701ae098218cc31917fd25ce4b98fb7058a3e5a4b9c2db058644223d6c2d5059e0b0c86641e38e461c640f141e983d24512121c0db019246cc121421f8f5a087a474c60511d125be1728be0843f36d42eb821e8dc7036c941406180c21b8a47cd1b9056601648c7482789de391c41348f387ee0fcc9ac834714c9130630a8ab08933277424c84c08d431dc44b986a11671))))) (q (q (q (ReplayFast.packedGroup 6 0x19e405786b3001e06ec052801d140e154434389190742279457c80fd1711159647588b30e0e24821fdc6150f421e94177c72b1ca106361d0900a815f0e8460c40a5801e06ec1fd801d0ea602bc1338a45014a13dc4e586930992070c1db91b906f61c6c393873f114626742a88565031a19441778844831b070c1db8361031a2a12264c6ad2261029600e800f07f602bc0e183b704ce46e41bd871b0e4e291433c886b0ca213dc42284c9003a1d4c349800f037602942a882ef89fe113c2a590c1097902be1d08c430bfe0bbc0dd872d18321acc0f58523133a306c4598c1d09f215a42f6870f0cb6247c12c80ae8ad33064271892118490fee007805f037600741d08afd0e5a14743d08c19184e0fec4d88c248aab0e8463f4513982e0f4457c44c98d5a1dd2251c5f501a90cee1ad8ac4833b20ec426847281970ad42948964801f00743a9800f019606744e584c90c910676065800f003a1b1433a870e8197003c065819d0ca21c3c3ce825d0ca20e840b5419d819600740ce833b0386126a19dc6c50742306c60c868503ce155460e419d819615a425191b90386228403784570fc64d62065c569001e1e7400e85ff093246e413381c30e4e1c6c392837b13ba067428985c112ee24cc06080cb019a033c368833b0bd2208c32e45138ea61cfc2f185128c071a143ac45698f3a128c8dc82670386017c1bd856904ba163c308878501e915a68dc872703860edc1bd86fd0ea6099c522800f003a1a4c4e9804d809a12f2251c00f03530e842ff879d04ba1c3c0b5c573184d03f604d8ffa801f03f4001800e81fb0d94220891f1142080c13385fe801f1e7402f800f02d61b2436385ff04ba1a1c307858f04e603f41f9836907ca0cec2b486210bd105ae007805f0bfe1a1c050850a816b006406e400f801e017c3ce85ff04ba142c307878509be22843748aac801f003c02fc75313be070c02f400f8bfe09743c085ff04ba00742f1860307b22284285858f01fa02849ac816b0c16128c12e860f0b9e4804475889124f624440d4870b001e155405a862b1fb20e3463444a38bfe128c4978afd0742003c2aa8c668c1717fc12e8adf0c1d180e03785ff87420e9453444cf81c6133a21bc43714e107ce0f986ba8843324c21045798d72249a295c52510e90e66295839886e31d1c1b845738d4a21ba00bc6ad002d00b601687868abb173c56a448386ca120a2a4c79d10d902ee30580ba8a6f0d6c49d44fd89e616a227bc44104ce080c48f43f58cce13241aa89ca86bf031c1fa40f581ea0d7a1fac7df07e9132613391b902820aaa0cec575039903f612680d90c1208dc3ce8c4f07e6093420b40b58e1606a42aa8419033a2cea007c25d0c1e17742ed850b0f0a15e43ce8417099242bc03c80fd08e602d4227800f035d132620b8aee8963012c10240f580a603d208cc4f90ae60462244c5d317e504de391813717b90c1e183836a88c7122453c418982fe0622209c2570b8a3be21e6c7db10020f5457343418bce137c37a4219866625e41fb41b788d2184200ec341003a008c0db841304310d0601181b7061608661d0802304320d040db8003079a30a20dbc01d04320d040db802300061e7412b886f0e1d086600e80230006086423184b108270e8420944b1802a001c5b3887b140d118e10c801d002a008c00183a1000e2d9c6108aed18350c2e62183a11149086600e8b090006008c00e8219113a154412b879d04360c2c4378c2917620f4c503441b8b6e385a1e6c3cd183106de32681b71a05086610c801c8827172451a88a912810fae218802686831a341aa42198d721cdc471871d14510076011801d04320be61d08c1a84330864011870f036e000c1d083a514d20d041d083a514d230640db82f9079b310c179c73f0eb2090e7308446843300742f180230742306457c82191712090c220421980460e8461386a916e630943a0800307ae42c4621821905e50d062af8c4305f31e7412e886e8433154410c42f38d52000c503424390fe2134261421996e61ae43cd868d10fe474c37786d509ba137c726897a836f1a943578cba82d711b423481b70c86257200ec02300060074218851b004e0e846108c29183230946138877183d007600e851b097e206200ec4bf0dae17043ce802300061cb410c8551086228cc51a8933121a1c8c39384fd0d0605ac0a7800b043600741df82430742230c16fc523067d090e3ed83d5079a1d5210cc0230dae170439b84311466160451a8933243e243438c87230e4e13f4341816b029e007402682af142a036c1f58472835306a41ea83d315d506a65c783d715fd06761eb83d51719051e0db81b3044e05c207ac9db09ae031c17d40238e0a03d44af81c30045025617989048047008c0ce80278d0631b2011c19d098603d4013875313be008c04a8219237215440a3889d003e20fc0d440238e4a187430f80228433067410d80f50e7e009c00182ed0efa086412185a71146256c5ae42198432106a121c21b0432256c20d875316ba2ca210cc25711e506764ef80f5084a195207ac1c313be1d4c02f86bf085e385202fc72d00be03d432b91b9031a0e942f182190cf22bf450385230aa223ac0a48243150105268dc837b0e361c9c1338845089e05240ce42438e5a30340e688b91519086613380b50932331c6528b1d1756) (q (ReplayFast.packedGroup 6 0x264209dc5ff0276184c024413b809204ec44e855111c20f64485413b809204ec12785fe84333b8446886451196224439f861505dd0706770850f11961df42bf41bb98860be418585b51a61052623689ee8277012400a81490f360fcc621830b07b204ec47386a70d6a12220a4c049002a18941fc813b98860be439f8007216104ae49a83f281fb04344b440f580d61eea073c469124502a609d80a880d700cc09540498cf2012202fc585028a0602024c06b0092039c02f865110d620140e0805f0092194448986a700d62014073873f102a09f40e1821d13b9017e073804900d603d440283a100be308207ac04900d605245bb80e701ea03f4503860b0375052607380f501fa01ac02485c70e7e1cbc10c851d0a6a148445187a10e1a15440a4822b19ca2c846778ca9136e201466c422b8e5e0d3c1c384e6843b21ac07a87f507a2228c4ce8596829330844ce88051839039e3ce804900d6103c0e7404984560124185873b09fe01ac1b080e70d4e08742af8cc3131e2c542e9814907a217d44a186c30ed20de40e18c9f087210844b1802d0632298c664421d8456012407386a7061626840a484f706f2070c64f827d12c60b743f240e79fe2332a024cee11192456c465822b04aa1cfc03584970e5e039c10e88a304a6330c6658989131a20545ad804906d9094e77088cb10ba1cfc14d830f03862f2c13e881519c90876353825319dd039e77088d1045601ac324821d07ea039a115c45b0aa21e7403585c30ea61cbc1d680df0c22280411589130aae303412f85cf0bb61a9c2b18577148e2a1c53f84f11419116e77088d10f3a1cfc035869d01be244c353850f114620641fa849a875b144c035430f9dc2232c439885d075a0f441878ca0875b3b84465887316222c642e9845b075a239a14dccdf053613da324cee111960be4621870f0d5a21cc42e83a1183e2be4187cec1159a116a073c8d30e3e232c439885d04aa039c18788fd0ec9190e0df845a8c530af4314462b81be212a305c21d0e7e2054164811a8a1f3b84464915b0e7e1e34151811a8293095439f872f114614841b084ff22b6052413e834f0a1d144e06f85fe8a1f33bc8588cca89931cbc35a828722d1103e21684c8839f170c21687ff0b0224cc0e78611081e46d408144c98f3a459449943f58d860d9445e425397e2339210cc3af0a2506ee36e8c2881eb262c2dc85ad1631039e5728ba917462e9c2af8a7708b6077c707406b8cf2189410c800f07ea0a2413e80f504a61cbc31081bb162632d4328873f195e157c3ac88cb1122217431584c90c5a039c381898500d6143a1fac6790c4a086407a825315fa188458986510e7e32d465790b107ae2e8207ac67904a60864007827d01ea194443583f50bd2206427183b3122517a62b48649123d0fd610c80f50ca2094c0dd83f509370e9430540f581ea086412981bb001e09f41fa83d709360a24321862b03d62a542f4864d89c60eca315c569123e18ac324c9c723661b543f746438432003c12981bb07ea03d41eb849b051e0a2439d827d10d618ac27b876906f2324c64f81310e7e2a54678803d102a33b452884fe8c571cec517891f0d7a0d9412c8b9314261734331449b975207ac2fa43f5801e09f41fa40f584a603d21a0c5d516ad094e33c834104321e74310825d04a6247c264886f1979094e037849b07c6094a310c3a515010d0633c83408ae709742b944e186ae24ea1a0c3410432003c13e862107ea1384144828f0c56194457d83a5120118ae3ce827d0c5601bc12e83d90c86106466685731995190e3598633111e456c90085cf0c1d18ae39f86b31032303420c863311220cfa016c031005918862df85e30ca21fd22facba307ae2c521a0c219001e0d0413e86b307ea17d42b4844b0cae0e941bc88c70f5e2fb4285860b948e0f5c52d45f584fa13841448e9d051e13ac5178afb07b230342888a8d0ac648a2288ce511412223a270cab30cad0fd6359834f234e10641d28ccb0ca22a3a1a0c5ab0b7e142c3fa4219815e19e41d0800f04fa1acc6138fef111e224431f88b304320d04612817b1886111c2b4870e8433003c13e8fef11221cfc359879d067e08621a0c9a708fe307a10cc00f02f61c3c1b288a10bfd03d658a81eb1635029620c851080bf156460e400f814a003c00e87530d8a12640e1805f07ea1944663873f01ea1dbc5658ca481eb007405287530d8a1cfc24c8651198e017c1fa8341001e32dc6758cf90d5e42c2052c0a50cf203d405781c30eae326a07ac219014a1dbc007801d09c2070c02f83a509ee07ac2f480f5116617d432889dd07a2291a2fac7711292327227bcb1b07a2328a270c219001e310c38783a1184e2b6c60f4219868219e410c80ae868313dc02f42198f36029400785ff188607ac1d08c1b15f20f5c5c483650d7a1384220891f184e27a410c834b1076080c1258c1f0f5a2cb41a085d308fe3eb207ec6a70439029633c801d014a017c27b84c901fa0e94007805f09ee06ec396873f0a4642c445985e901ea2a043288cae8bd320643288ccc81eb46e41bd81c304ce29f41ab8a6501e903f600e800f014a017c27b84c9038606ec43586511342261458d8cf1152e281c475814909fd029605786b3014a1c3c33a80af001e310c27181bb0e5a3a5a052c0a501fa15a6343835481fb) (ReplayFast.packedGroup 6 0x1d667485b316121cbc682861700e901b61058bb305061ad439780a7195a0f3c28f812d1a0a014c1a783111a0e199c1ab806c84a70a1c15a41b99a0a185c20c81b91a0a229c67486170d4a11fc34c41b98f4219dc8b14053879e34141728053197e06e467d82bb022316c467440539a0a0b9435883cf022233cc0298ccf0e6216d475e82bb0c3233ec3f48d0080a704446798d0500a6201467d8cdd0d2a0a6440f41119a0a0b941e78253199e044467d82350575094e2e18d0505ca0f3c398820b17c60aec23e84a919f5082e2d78ce8837306e467983cf05ca082c23f8ce884171adc69086470c52333c088c11119d1039639983d50a3d01ee072807b199d06e656d8ce880f717244e181b902962ecc03d84150a2a224c379827d19ba245c67488ad08762142072cce909e2185c2d485cf0bae174c66e8cf30aea03920dcc6170d4e0a0c1058ccf128e223c438863f19d211fc3de88f50d3e06e465682dd1ab1082e14182fd092e1a9c2e4814b04a6229c45587a10e1a18c46749161112606e4105425385fa33a447a8cad0a2a005211ac5b319d104de1eb84b480eb34145d980150d5632b41e78ebe808f13bc3a285b50baa154c40f829b110623ac47688f110ba1e8c38f88f70a6217ec0238075088608d207fc5530baa16d4277881f110623ac478885d0e3e03fc75a405399d210bc4e185b300a610ac09b852d185630f43998d07081e2ecc111c3d30969014e0888cf3100a337421786bf164a014c2138a9304a608f423e82a680a72c940888cf30b8e1fa468087451386014c017801b037610dc5498551047a1332029cc2b164a044467985b3100a33742e387e91a0210bc35f8223213e0e1402984c484470f543998723187a341c25586a51a09044621889c3065228cc2c089330ada1c8c08883eb197e2c2435f822308123c440a743eb886215b466e85d70af2341c4e18329176624cc27d8a33022213b43178b2507d609f41f485370e6630aa1f5c3eb1a022c3c682462f915210ac50f8a928c531cc48fb45b38b5a33cc2d785b3199e2c24592454388ae1d3c3b3453f86c22a4a29dc53b0a86468229cc53f0a724682313cc9f238a0a720c4c1890309101639d84051661006600c802902a108fe3ca823e8c2716043f0448188de12021a0c3d50681182e014801902ae033c06686d5010e02244be89f1147a24922f8cedd138505de34989cb02ed0cd64ba83348b3f0b1487d432985da0ca4499459782a613dc51084a689ef13dc550448389060fca0d6c8290359161635787628683174c1a042ed8d82187c14582ec86531c8c6358328831b0634679457f970a2e4a2bbc5d323ea3b02273c68b09cd159670791f31d810ade27182b6815b03ec7218b2e80ab02b400d80550b3d118e35c873708c620aa0d3c7e9118a1afc21781a72319158e3588c8e8a471ae4346879b085e252c203840b08a6043a05dc6b90d1a1cdc3cd87e9085e252c3df893713aa1c8c38e87170176189c4fd417d8d721a34567817d15362712122c245157d144e3968a070a461592287c13712a1142e3a289e68a13174c37b44f7873e3142273cc8d073e2b6225dc15b16790db6358867106d912d6358836d9d32323a15bc5d504c717e472182b483cb079415b8262854b0db41528a2286d31bb437282d485870b0c7d8432f8d96446a139c7e7065d02863ce825d0b1e142c307827301420fcc1b4852e87f316d41fc449b8e5e268a10ec2850439122631289ce89073ba41f8445b87a61ad411543f58b6a13bc3a385d507e9103e216892287ff1ee442d42c98d5a0b221fdc285069d0fe61c3838d104d0fd61fa818b02fe3a8c47b43f589de17ec5db888902f217c21d6cc330316034a164c6770e8a0fec45a86df059218a21c3c5d50e8e30cc4d9927c86db0a947c243198832138c33e8fa2859f0b3c3d688af1efd0b3e16482b7059e3e2a187c76f0a2234643f2430b8a12029217cc72f0d5a12aa177c6150fa5096e12d8c3f07aa2cda14dc981103d0a1e93b87b284ab1dfc1f942538b8e12ea021c3a10086015a115c287043b1cbc12942198116021c19741eb89ba11ca0f3c91f04b2120a06cc0d701b21b52065c89b11d6032a0e0c6250c5e18cc30a86ad122906ee194839681fb02ac2e58bbb01fa08220d4c049027609240d4879b0382133c3108c0d0e7e19e40dd81e70b8a095c46741c1835204ec02482490e7618942e587c301522f0c46a886b181a000c48987210e7e157c37891b8835301240d488e1113a0f642a8858f103219d491441a98276012431281c103d619d40d4881883d7189409d81c1009206a40ddc13b00920924310886b03d630320d4c95f037606a20e0c13b0092092431280a906c204ec31280490152206433a85cb0382244a0ddc13d049e038c2678e370efe01941be8207064628741f741a9827a093c26788350efe2bda09fc0ab0d861e7411f825708524632054c13d049e257c0548bbb106904ee0018049027604fc12b891f035104fe2ff8049049e06ec09f91a3043a1f2a0ddc22b02760124127891f0b9602ac63b8bbb0412047c3878c4305f21ab42da81bb082a20e418583ff125a1cfc12a82190f6e30743eb8c2484ab1cfc3568ee111461edc465838b0e061e7a09dc5ff0092237c024813b0cb208aa129c51d096a28aa115cc4305f207ac057421d9c72))) (q (ReplayFast.packedGroup 6 0x21c1db8a3b18921c9c38d83e70a9601cc74f860b02a626b2020c0110c7a1094218842f025e010c077830d1e961cdc2c1828b07d203742be807908c20104001804f01de02cc02b913f02ae1824574855d1885055e74680ef0d36054e1e18bc880af015c8bf86090a7623ec0ab81b08167013c24985470e7e173c12e832e80833a3402780ef1a02010424985470d36097404a40419a02013c07780410336055c2a384290d3623ec04ac0b3012901066808525008212cc5e440418082054c1dd849d2026192c8014151840a04fc02040dd81de0c34365401181de0c3406e86cb00210376027802b01ae0a44416872514760eda06bc02b15620a5a008c7371e96013c077830d025e01e4021840f0ed61e241b387770efa1e1451a821b009615f42388453089e123401a83e90a7209b44fc8607095a004439e8057120a23cc12783cd0606000c197870f18861a842f78e9680231df43c28777009e00d429c8607091a468429e805700220dac06e824b0fcd015e256821b1a022b740018a070742015a008c21b009600441814095867644da008c0d7095a013c01a80030022025412783cd0e1e144c621401182a200441044151976a06c2097c043009e1fac060876b025e0d9c27a82ea825f010c02787eb01821dac3c480c9018a13d405c809101de0c347a58461085e10c4212846b07d225a45818403025e34040018151113a05820a8c56b20d904be3f58b03012214945e485ff0319010e39b804f02a2118423581eb0c7a10c421780ef061a3d2c02187eb017213d4581812f1a020fbc5f492370a820b1c0f4412f8c7a04ba09fc3730ce22e1a097c737009e1fac06280c709ea02e40188029005e04bc31c8291027d063602081530776113424e82c120050106865913f225a41b4020901c825f013c3f58b0301de031c27a80b9005e216459c82fb17d215040c685ff0166432c89f85f72289010e2358461006200a401780ef02ca01e48c982690e36010c086812f108a213434d86cb03f22f241e1833b016601bc450810511810f0e001913f015e127480e41f9988e3402021c04f01de010a059c89902a60eec2718d0680871b2c018816508c2464c280846b04d21c6c08e83270e7a173c55181c51de208ec12781f900862f24197833b1132054c05983bba202192c89340b389c612740598000867744fc80e849d197d0cbe001870f015e20446214043895a34042aa8003008625620f5c151006200a4017804f10fe0d5402884d110b105460a88165005e15f40778501061a013c7a581c510b220b41aa87171fca283c0f583a10e1e3094191c03d184d07ae02781c510b20d54365803101de34040f58567091a0c0e17a86711a0d0bd6891901d226e128465f41eb838a21641aa86cb064607ac19782bd221107ae16b859e838b00c4014802f09a1054e3388d6a82a300c40278f4b01221fac05c84f5019205442b383c517d228d453685ff0b2d054606280c7006200a40178f290c7204fe17a82b307de0434856413b86ba0f1c21a805101821daa087c3c3142503f60a9815100b2070a07aca2701e903ae37f83bb0c0a0062055c72f0d5a148204fc13f04ae02ac36185c301be140c07e809e81d302ac63c40b582761b12059cf8d19310156397833a803f1a3435c842f021e01544e84019816a007c3cc86070b8a1f74329860901662d0407491b905660164726825f07e2054400c80eb00e207aa074c7990166007c304837901c3093498583f0816b182405a825d09e902d6304801f0f9e099a059d0fd0dd2007c3048e4d049a0d544bd84dd13be105a01dcb25024e333a00fc60904ba182432987990fba181c2e2803b01c21e1407480b3003e24f42bf868708ce06f4167401f8f32181c32986090fba171401d80e101d212340e2800f0dd243f423d883b0fd6007c3e0859681671e6430386530c121f742e2803b01c203a424681c50f0a02cc374834908f643f412680b50fd502ce059800f127a1a442cb40e9838a130c0a9800f0f0a28442398471144203dc41d87eb0dd2006c00f83330d9a0f141c29027094e412c0749044838b130c0a9800f0192137426c8a11033a11c42208a210cce1ba42538001070a357c5e98d69207e0c0c3f240e180761e6430385c50fba194c3048979038a038406484dd088225e40a9800f12f61a34348807114420e143668001208e412c8229027093a03a62ce8d5081c3194c3cc8607038a18242e289790fba054c01d800f0f0a1b5c2f580e1168224f4199869108da117c5108385208640fc823904920963d7c82284d301d214a499e8b8081c31e6430486e9069243f44bd84010f8209342f880dc8077182401d86e921fa038402e8bd5017211e41a484dd0dd2093406e835500560a5a070c03b0dd2182423d825d017100ee3cc86070b8a1e143ee86530c122d0449e806b02f61a1c070857f04da0a74027847309ba00ea21bc3a11839109e28b8968881f1dac6444409833612c21f5c4df0c190e161c28a5d050a2e721c2ca5d18110d86148802285271a9c288428b85260a2c01a433d964a2ecc4988cbe854f14fc1b08ccf0ac233ca14ccc211836307407f8a68850f1ccc3b186eb198108366588cb5053632ba079c0f31cf9082e3be833c83db0834104810d09a9029e3c18808808b011423a40758ab207b201bc6ad006d01b603a806d199d) (q (ReplayFast.packedGroup 6 0x24040018431009a26742db85b91502143c523404d818e2a4c0d48a8b009a17fa063c0950b0e02540638a8500422a248c487d104820f743bf8a910e322a341738b2f082a23ac44887b307322a2a063c571108102ce54786ab0d4a036204ac021151212b4541809501662a4c7a58a85018e035c54586b50d5a036652d83551521035e35185d509de154c06b85f9110e221442e915b0a1a105424582b51519035e31286a30aa60a6c20a84a50916011c54640c78e8e175405fc731071102ce3a9808903522a2c04a8a8300422a243828a5b0e7e02cc3cd8a910cf627d2059c73f03522a2c3828a5b0046025454180211512278c059830d151a19cc85886b10d6e20642918a80816706a4545870514b600845448a830abe025439884ad150a0e1c3558912812b025454580b303522a4a059c76f15061cc401084ad15123d2c54285531d921e5c413871b07f2047c1598a68812b2a0c0108a89009a29a41c685ff1526210c3cb8e4715090136010870514b60f5c1e78a47002a29fa010c00900421ea4549404b8386327c3d7810d01f900ce39791a70a6a072413e87091dd90086010879d0096012424c802313c6215c13e85490c4202f43968009148e296c270893e80431d4c04480098012149c05080090a4e15d439d879d00960e944e18021006646e439387210e360dec0e68b9112ee0132019c0090a4e1e742ba83a513860084025885713c60f6c01980bf156900ce085816f11f220bc44040218566099c1be883f039a215c8c0828f01da2b8449f40098f3a1ea400483a501661cec44580210566099c390871b0e4a0f8442b89e30cba1154049893f13860d2407586d08043012c3d48091074a33740108ccf132a216c43380330aa21e742cc89d9012a060c0bf80c7009a215c02c893f120e035c1f381c7058a3dd206bc5510b4232b44a28ce8809b013440340c7892a2f5c1f84095999e13bc295809480670084059888b074a012c3d480910aae333c091803306aa1c146838cfb0cee41a455a87cf158100ce02587a901220e9466e8021199e2654432875f024616f42ab80b3111600245d980330a9207cc060ccfb1a0a0c04683403381222ecc1eb8919197e0cf404d817f1fb50086059888b00121e742e085810066053456b802103320aac8dc89e3017f0b1416d8a36804300cc2c08195030e065c7b38f71049a097c0108af5058a25dc1548f6881670e943d48a1e80131ea400480a18bfe287a004c009006600242e085810f3a2b5c3094009801205fc0bc87a9009602441d28d0119ba333c2de899510c22194320875f01420d543828d07059233ea050cbb307ae464419e81a719f500261d287a90f3a012c3a8888b156200242ab80910eb6337466784ef132a216c43380958a66175c6744009801200ce4fe887c801317042c0814d12ee2b5c019818508f61984138800881230e94592408b873e2e22025c04b11c220942d38338811317fc549404b8f5223840068825118220942ed84db04ae17143ce800d07d6238444e80c90ed21604025873b11ca0de48dc827510ae0c9432f847510421d4431e8404809717140068825113a160447087690bb6173c1ec85510bfe0914107852b0096021c04f84e709ee0ffc0af404b904a136c12b85c50f3a0fac06480db009608e4340404b913a160412b85c50826074402584751d1a109c53a404b809607b2043c737160101d63a1800300ea11f441b40459c3202e435c8c3d0816103402240778e5e1ad48b94067898e06c2028ce7705461b7a027c1c3193e0fa40868b048087009c13583ed2302009e0138a290c3e2dcc00882af0979009e02187370e9e0c3413d83531ee61ddc78b802708ba00443688aa9149e036c1328727215a07541f240438022013c15f859b0085013e013801101b615348c582b88087010c0278fb7059643aa027c2d9059a3e22021d11b1f420b4c86f402780221b044098bf70c360d1425e40119e9600444dd801d0082009c045808700861b0419840438042021c0458e9b00ce253a013c041002226ec00e8f4b00860c741ae80271e4a1874028804f0e2e1c8c3f580570036041c03b848d064e153a03bc04b0d960c0c68040519e960044021831d004e26ec792804b003a3404020857d00ee11240b28fe5091a1b2c1814043808200444dd801d1e96118421a846b00861e14360804b00a201e402b8e0d0926151c34d808904ca26d413d8d0105620252044c46b08c210d402080430d82014403c80570926151c12587851c1a036c2f240578efa1f9c1f9834706d50146028804f81f203dc3f3404388d610c421a8461082a010400889bb003a3d2c29283c71fce010c392876b1ea63f94680810b02261a6c05f8165073602440288205018e0324510813f0d9e05443f940439fce119415740418022130c5148461086a11ac7f280410ed6059443f87ea80830044261843508d628a42308fe509261ae45b989bb003a3d2c044808b0052021c0608331027609dc039840903ca2492008c0ef009e0c34008804100ae004435c804301de0c3402787370ed61e2442387bf159e1184235887f03961fac050879b01b20ff42a38107016624e4405935914821732059c547020e0fca02bc0110d724482020ce9d01ad0046077830d009e3d2c097857d00f20044230842f0862010406680cf01ae1b4c1488a05011a) (ReplayFast.packedGroup 6 0x1a0c683804b1a0101363988bcf07563aea025c1730012199c3ce8bb319d21ac42b188b31162456c15a85cf0bae209466e809112060f5c5e78cce808733cc0b980a1009616e402184ac80970134683804b0d5e138c0b9800b0cce1a0c6808745239e174c674404b82e60284025873102e6002c65f8ccf0d0609244028d01012202b466e404b82e6013468380570016199c0b980a10e0a2ecc09b804a80af05cc0268d0701421c1402b8667096a2eca02bc173001501360b9868d001500c64358ad280170084005886b19e600841e480310b0e12b2018c02100163b243a68cd30e361e5c768804d0062015c5d483d307ae0f3c6108b1b19460d6444582b3148a215c66f85df127e175c10a81f71a59015e768805719d900c6010800b1da233b4026803100af0d5467882c919d602f402b40318042002c0268ba90062015e1cf8c2080633b243a68cd30792154438b871b0566161c08f8cc501a61ad435b8ceb146232d2005c031001602540268ed11d921e5c1e4874d0aa2015c397805906b2161c13e805d01160d5405980c71992005c666408b80ba016401887970792161c764874d0e360acc768804d012a002c02b872f0aa21cd4425808b0126036410b80b3018e0e1c1e78c9c8167335c1648cda8127002c01883c900b2161c764871b10960acc08f804d00ae15443a687151da225b40498cd71962330433684c08127013404a80311d921d341e485510042002c02b872f00b2161c02e808b0e36212c3cb80c7070e0f3c00a8c9c81172e940638ba280bb0164018879706b2215c1e485871da22914010804d0016015c764874d0e361c5435a86ad00ba022c1aa8afd12da212a045c6ad19b6175433685df144901660268095001600c402b8ec90e9a1c543cb80590d5a022c1aa809319b5022e35a808b0099024e35683550a0e30a440e80d7199901765d6835519fd016602680311d921d3407e804d012a002c01880570e5e0f242a88059018e0e7c60d4059816600c202bcec90e9a33541e48587009f03fc6634031801600c40d484988063002c67d80311a02185404a804d00420b243368d0706aa2ecc35a828314560f5c025c3cf012200546564031801633ec39789c3012a01340498d050d4e00c4683879b06aa2ecc0258cdd0e9e115c1f082b32372016422589e30c45012e2ad838707ea0f5c025403181260254026803101de009c07f823d0097333c021c249012100c636b89c3012634140058cfb0cee02541808bb300622aa430b86a70e9e115c1f082b32372047c3ea827d03c63b642a7862d0aa215bc2e78897199e1c0446c40318e7600847ab80310e9e115c5cd833707c2197c391818f23723aa491a8a571e2d00c604a804d111603bc586823b004f156c2ea88328017017405e89df004e0f0432a800b0f3621fc00f400b80ba02f44ef802712ae0df415980dd00420f044dd8295051a29241538655009e195c0268091047a015c3f48095006203bc2ea80fb0016221c66788bf179d00c621787e90d960f040108011006241ec0c18f7c806346d48d98566804f037402e80bd13be0134010810702020ef40088043004e0c341468109054e015c01882f7072a213c062403180ba03740838101004202f44ef83bd02120a9c013828d052a010c186804d0566012c11d80c50d7221fc0d58031026a09848d9822913fe0ed2062c3a51a02341c33880248097017415980dd020e0404013828d00ae02f44ef83bd02120a54021830d002201340108189127e031402580db0a9a25ca025c2b3017a277c1de8109004e0a3414a879b035604ac09a804a818b277c53d86b902c606ac09a85cc80af02f402b82b30faa1f640b7883107dd015e05e89df0e4a0df417b81690b060314113805706cd042e013828d0022160c23b83e88213009c146856f10d1040606e805d017a277c04a804d004221d444580ef0baa04042ad842b0862024411e89e707b204240a681390ed62b3c1b3877d04ca29ec24141098566099c1be8a3e820303bc15385950202047c0bc818b04ce03b483a82950fed041e3108cbe82030e945d98ccf0d6e0fd406940ef874a337206ec05d017a277c04a804d00423b44764879707920e647a583590e361c5c2a8827d052a0a34159811f1462036435c81ab187a1b6c09a841506ae083406e8ba519822c5c35b8ac881bb040407f8773162a17d44f08ba281b3086c08f80f7104e32c466d84e3023e086c07b88270aee3342049c0a10099017602680a101b2025402680211d921e5c1e483991e961c5c2a880dd06aa28a461e8e1904fa017420a842508d62164045815502da024c23183e70d9a1684003820d05321adc14340dd879215447a583991da2036404a804d01ba03bc0c9817f0316041c07b810909c6336c06b8c288213306406b8cb0820f3d842ec8f6a81df03bc07b83f501fb0e7c60e40f7995e333466482b7198103be075839f18321b6461440eb8e621ccc60d40dd87923b2438b879708d6215c18e40d98d7e013421783670e2e3b24050400b8016000c4ac40d78ac217543a3919501ae21740bf8e8281af04248ca40c787ea0eb204ac021095a16e42d68095071e02ce2c383c8812b01343a983a3012206a424c842b183d013604a804d150a13e40638a9303522a2c480856f11ba187c4348088809b031c54981a91516008454480b3012a)))) (q (q (ReplayFast.packedGroup 6 0x1abc2718e970682473a033cd0f0f2e47a438d811f05664624333873d0e323844614806710361fb46108c1904422042033c9870f2e47a438d811f056630946878c291c2230748c486670e7a03ac60d80c50b7a1a3c61181ef026e004c40f8b89183200fc61040278f2e47a438d8e11004e093c22c83f70362019c1a380f91c7208cc00d8b8306d622ec18d90ac81a3049408f80cb1522009c12783d90cd606c2065c5d50aa60ad413188eb09c62244023890907220be2062c79723d21c6c1598e111836307457c84ef113a30842ea8553110612ec14c40c19846049c58e40678f2e019c1f940bf914201bc1a38306817b1e742b940b389f21d9a055c0a5073e2a22052c0a519e60e6467580ab19e219442088797184233b4056c285002d02ae052858b19e502963288c4281432eac0d48bb28133028435784e307a2125c2dc85d50e8e14942f5881f071223c438f85fd1e82077404c8f4709be179c1188ea503be078473684d71c9d02860558697014a028467a872f0d5a19bc67140ab87a202ac0508cfb0e5e1ab43378ce8814b028405283d1015616e459782f911d623c4439871f136e03ec0238dd91af62b0c78287191d5502860568399014a1fa41e885b90baa1d1c05980a11bb635f435280be816714942f585df0dae02943f480ad0d960e6431283d10b7217545978f5111d6456c29088730d4a26dc0238d7e815b02943f483d10156340459788eb10e626dc67440ab86e227da052c5b9196602860df8710813f10dc66e40958496059a049c6b90e6e2902048c55305350106020847a811b1a3c1e4408b88620ca2044c5bb014901ee2d78a7280db3ae44ef40698e1e326202fc6a5067d01762d780d080b30a5452f40578b760d0a029ca2d146d012e2b780d4808b16443e340438c5a00ee2df81f48063138c20d40278f2e3aba012c4e50049008621688050b02073c10581d9236a107a00cc0190b12161c54940198b12006440c879b035215bc2c48a8b0d1a146c4078431008900662c085870b1200c42a8873f003219ec3ac88c922b6008440f84310ade16242a88a991576171c35f87e902522ae2010c1a90aa21cfc33d87591192456c2b78589103e2ada00cc5810ade16242a8867b09c616dc37086f68027106430a86690f6601a444880ca8023004400c868d0c1e0082008c03b002600441ba852f0f3200641f940138d721e6400880130bb61a3455640138cfe177435c879907fa1be407c8a4e8023342c35c868d00260044527802680771ae43468012806700ec61540198d1a00642c7802080331ae439b8799003218043c886f9011a29e441540198d721e6400c86ee805b02840444025804a0222013c0cd019e1b52006c5cb0d8603a2004c009152630ac0068cfb0e0a009c615800915260de471b81c3193e0a341df40278e0a2ecc4e18cad004e0acc8dc814102620a3402981ab1a0d009e3828bb3195a270c17b80531a0d00366158009001a2ecc0048a93185600cc6568c9f06f2009c2108d050d4e185c59291ef199e16f408f81c304fa10e448d873b005a32fc06f8cf312c60b74406888f10b618b447b86670cda33742428d00805b1a9c3b489470616223c277915b0c7e337401684911a0100ce0138b25074e0f443288ccf0b7a010c65f86b30832012c68386770065012e48f8a2f03ce092c12c86e30af5010e1d386c301be010c683879b06ca247c51786f504964c2a021ccf3164a16f41e880ab10e2190c67440278c4a257c71b827d0e42045402186251a0e19dc01380a9022232fa021c6c3008632fa013c04b1a0e04f4312873b0152093c47d84cf197e33cc032841909c6023c257400d8c4a2a4c17e800d0b56009c02b8b25027a257c1288af71069015e2df85bd197e017c667402799e612b42dc87c916490036549800d0cda0b5c680802703f62c92013c6b505060bf4397862503ba0f5c8b482dd1a0a0b940e98cac801b2a4c013800d1649012e3288cce801b0f5c141800c804f0a0c09e8c9f195a0f3c006c34f1a0900260b980a10e7600240058cfb0e5e00345d986b5004a1f24667802701821e6c3438d01232219040218cbf0d0232b41e7851e808701ec682402780da16ec0834025801233ec0068bb3004a341c11a83011a0900960068bb301220f5c0048cfb0d6a1cbc0b9800b0d0e34048c88641004a33cc2dc851e804b00345d9800919f605cc00580a10d0e34048c8888f0c7e009465686951a0900960058687148a1e6c3b483790386212c42b8369088900364e1817301420034012879b0d7a0d9448f8a2f0bd2097c3f780e10a5e00643b488e8804b0034048800919f605cc00586670142341c349804319e616e411e804b199e009465f8805004e3372012ccf302e6138c01285510ab634142518cdc804b08f4012404b801a02440b980a1001233ec683804319e608f4091856119e6159467440438d5a1cbc005866713861cec3ce848f199e16f402186c30b86341478480c3195a0f4428f40439386123c0258cce801b002467d817301420924667800d1a0e010c04f804b8372041a021c9c302e602840c7800b00120924006869308a2341c67d8489199e1cbc67982a7095a031c66e874f048e039c234846f0632041a006c00b0d0e0d9448f8a2f1a02003411d83d919d233cc25682a70ba6142a004c17301421c1402180090d1a) (q (ReplayFast.packedGroup 6 0x33e467382850a0e43148a4405587b21ccc1c1873d0e362c1c44a89eb223e33c445b8ce680a30e0c152827d02f601ac44a911f19f232ac72e8392809b343c010839f1521011e66d8a910ab633c2018c79723121a4401880210f2e462401fc68f19f100c60108d0f0f2e384466d841500022a9c447915b103e33c41cf804715210086010879723121a3c018839f151500e62eb8ce080631e5c00091890062105433386ad0f66223c448915b11660142010c79723121a3c0188055008e105439980010f2e384401c805b00420f541648b1c804312b43cb91e923120004333873d0ef600840688b1d007e013202dc4150e6610b405285d504a62c7465b83d50b0901563cb91891c22093c0a440478f2e46247088bd504ba11b405b4039815a3352018c0010f2e4624708868f00620b2466a403180621e5c8f487192312004c000868f0e6600fc01c83d50716005c58e889d1e3633ac7238cc680731e5c8c4866723d21cf401c85ab05bd00fe38c86ad0d5e32dc907803f198e011c67540398f2e462433391e90e7a1c5438c82e70402388435182df006e22742f140318f2e47a438c91890cce000434787330706279400b8bab073e0f4c25a8a8b0b5600dc12e804480432c745d58cc70b7a12d2000c79723121a3c3cb91e90e320084000803700be004c4c391890062199c22d8cf4806f16ac17384ac8063008402f87972312199c8f4873d130e384466b8cf519da2eb42ea828519fa3fbc46c888f19fe456c7168a2e8003343c000802100be004c3cb91890cce261c3478cff19da2eb435883d30e660d6c67a845b006212b42168cb88003008402f83830f2e47a438a89872312384439a802708da01540468001007210fc50d85df045e00dc4ae40398f2e384453584e9049e27ba000c08d00aa1e5c8c4846d130e38440008071028e05b40768a8c80030bf401080130f2e47a438a89871c22125c10084b90bbe08bc00090671eca065c01c40558f2e462434887972312261c365846d004e00840098e1100b6177c11782a50f2e261c013805480b714642ef822f12e101563cb91e90e2a388419282d48043017c1c187972312199c8f487150e32261c44e8061103605642e0805b097e053c17f8021005e043440e80870c2212043d882af00aa16841f382ce80ab33d467e83af132e0fea010c05f07061e5c8f4871900c205648c4881b113a016c0a7802f053e343c2e08715130e1cd456b82af059e06dc2e0882b0c6e008467f8cf5163e32e402a8bac80c301843cb898723121a4467f4061930e018435786b11972261c3cb91e9007e2eb2030c79723121a3c03089871991018644e805f00261e5c8c4866723d2261c70880c100ce22740308b5909de08741e98af1007e2d0c1c580c48183261c67a40678b7a16bc5b1406187aa087202fc7972312199c4c380c100ce0d44347827d00c2363c02f8fef1b2d017e030898701821e5c8c486911b32199c8f4873d1122017c6cb406180ce0d4413e879723121a3c34891e9130e2ac4030889d0cce1cf438c81590b821bf42478f05082a208c1368af30b9e33d40e0888f22b6032a069c35b158d032e3c783d9113e0a848d38cb90b7e2c7a030c0c1130e018462d80cb0732321a065c98700c2034c6258c21019617543cb91890cce47a439e86b30d22345c64840d380c2261c0608c5b0f2e20f48f44061819603043cb91e90e7a1c644c3918906a21a44347827d00c2483c6628d991b1e17540694061930e32e44c38ced0b6e1e5c8c4868f0d2247a438d82b306a2261c52280cb0182199c70885d519fe33d42838cc909c605144458a8d10ae156c02982bd00c1034e46c8d9681971e5c4c38e1119ad03063cb91890cce47a439e89871c22030463483510d221a3c13e8dc31b723704424805e8183141400987972312199c4c384ef00ce0d44348868f04fa02740608df11bf602ac48a80c51ac503063cb898723121a3c67a8797130e4624333801306a209f48f484ef0e7a1ab406080c521da224402f8d60818b1064184808881831e5c4c391890cce004c1a8827d23d2027428280ab01823fbc6f740c18e7a1e5c448805f1bdd02ae3cb91890d1e47a438d8715113a08fc315409d91ee217444385b50aa6175471f85fb07b208ec2434067930e309201bd1870549009e158918b07e1004e3cb8e111a1e019c04e80ab004e00dc0938b171646004c25680cb1635004e687802700ce00dc0938b230f2e384458b8125148e02ac8f4871b023e0acc8c4825d00261a3c0604013802612dc5894037804e02ac04e80671a1e1e5c8c48e111982333458a83d502422a0c068825d018a00dc25b85e2806f1ccc142803681a312b466282f9018b1a3c663402781560274687879723d21c6c08f82b30e2a261c8c48e110e6a227401384ad018a33046668cc515061a3c2ad8cc701ee005c50d89e4818b027444e84ad023e343c01380ab00ce1e5c7088125150a034454440ab813a019c687811f130e33240938125163e009c546409d80ce1ccc687811f0f2e47a438c89871c22027440d87ed05d221ec20a80ab19ae2c7c65c8cff19da338c1ea86af09c628643fd40ab8f2e47a438c811f0fda206c174809d00ce343c39e91891c2202ac20a887b0e66031466d8b23197a087c67383d509e645d468140c58cce031465885d504a61a3c65b40c58e66) (ReplayFast.packedGroup 6 0x108c48e80050056005a009c63500262c2c00280210f621d743c2802504322c2c002863500260f6c3bf856f02ba215c2278472804315bc0008005004100960098005009615bc05c800106ca11ec349802189ca00b200bc56f029a20fc8dc401380262c2c402800f000a012c31a856f00020d941b180250d261f3423d40138eba1e145858805000a012c1968333037a20ec16740058ade201427c91a30bda00142b6875d0c6a0f7c3c28013004e086400b811905da25ac3bf87850042272473e80f306bd008619984d704060d7a00bc785089e00840358333002e0672013c02708ae114c22784f90bda20148d18c5f0ade001431a801302660f7c2b6800106ca1534017800300620edc7588c4913ae0f6438780af062a310a018c00f051602d2017c9c302320bb434989cb05e9009e27c88050ade001431a80130eba11cc0d2807900e6151c2a5871b160e22544608254802712344a68f4f08e6464c0648072800b10c427c85ed234615bc4028005001e0004328802704b62cac00987850062276a009c6f3100a468c27c85ed000a009c2188013001e15bc00086511666096c5958415005e00c616e8cfb05763412017ca2f001e000412d8b2b13b61df41f98d651db234044e58a5319f5009e2b7800123462014002800f0026108c218841509f217b462485a10e96168c44682dd05e2225476c8a39166a110419a89cb0eda3412002c013084610c427c85ed000a1d2c1368651053900160028013005e108c27c85ed0ade1ce401891a1006a050c0b28027036500c68d1856f006205940998aa50f26467c8c9822508c206ba018c74d100a468c009802f04fa108c21884f90bda00d414480b51666096c3a7874d1a02468c4028b2b086210541778cfa805f15bc27c8c4903423b641db4013a34615bc402802f00c6004c01886e3006d00c6211856f005e018c00980312346201400780390002270a01cc42323461fe2018c4f90bda468c40286f30f0a25fc4ed886304f20d341f282f1149a00d2009c56f005e018c21184f90bda468c018846d007200ec76b85e5019e1b8c6428012807700e42b7802f00c610c427c85ed234600ec37184bf0bc900ee0a2896b053900e62b7802f00c6108c8d1880509f2464c2a2871b0072282c44a92370dc64d64426857b04e500e60b28423086213e42f691a3100a1bcc01c923726b2213432889c8807328ec009c013006900c62b7802f00c610c427c85ed2346201401886f30f0a00e48c98545111a1c6c159829d0c4e09b491b9359172500e676b856f00c613e42f691a30bca033c37181f1053a461c00940318ade00bc0318423086213e42f691a3000a201439c8133028a03d438d829d04da00c40d2883b00720d1c1394039912a0f92018c56f08f200be2b78461005e08a40da402f8062118422f843109f217b42118039007600bc137826b04da25841e59359127d00ee27c85ed137d00e601580cd07ca324c14e403188c2117c22b80310056033415684bc806320148d18453006200dc21184f90bda168c01c81bb028600d43c28165023a043c4ed403989f217b421185a3005e0bc44b083ca806f48dc9ac884d0af60caa018c4610ade0252002c56f100a13e43b487770e2a1c74390877906421ca43ae8967084612cc00286e3247200c48d181910072135c4ed833318f60d2c01b4039896600143b482e104d64d6401bc19f08c2018a018c56f0ed220143bc875d0966001400086e30e2a13e4390871d0e52487c2a180b313e6117c2308a6f02ed009e230846b04d1008630e8a58802f028c07885cd0ade11ca009c26f04da290c8e240018f2e4624348802106a209f400087970062005c8c4868f0026199c8f487191c2233540138ceb165e02744778cc70f6a483c2238cb6804f00841a8827d00021e5c018801723121a3c7088cd523d2261c55886670e7a22740138b1d151600dc01c878a806f23ac477885d0f6a26542b18cc7091e2eaa010c0210f2e462401b868f184500de01882c9000100c63cb9189007e00c401b800100261e5c8c4866723d21c644c38e110c2a01140268ab106a2222c13e88570076243c678889d0086333405584ef00ae32f2021cb230c4a123c9078af317622d2c0218cbc807701341a8827d130e2ac402280010c2a189401880130f2e462433391e90e322b4444e8a55008e2abc2e0848f241e184421e8a67153e08ec31683d70075011e018804515a201340008615006e004c3cb91890cce1414277805701562a7a022c021185200dc4c380310baa17ac009879723d21c6c7088a4506a20acc445809d10ae2a440238ccd03ae014c0a58213058500c601b800100261e5c8c4866723d201341a88651004e011413e84ad00a2194404e80311b390146026802719e101360108c28808b00dc009879723121944022868f013a364a022c7972312009c3478dea806f1e5c7088cda80631c6c1a7830f0751009e3cb91e90e360acc1a88bd504ba01bc4508045046e4d640ff81048043008468787971c22336c0268001004e2f5412e85cf11b632f46738d030c3213f2013c0270042343c66687971c22336c018801323d21c6401b887919e1009e0268d0f0062008400080130f2e462433391e90e361c644c38e1102b20ba43d58f1b006e087c2ef868f004e01442338079034a0fdc1f983d9068e0dac02a847d19b6))) (q (ReplayFast.packedGroup 6 0x46006800100120014036800b000e1fa400d895700222c7c591803d1641004609e8e3701c6093c2e581ad040e08b471e400b800e00340008009000a194400584ad0022008c1b0828d04fa000c009821b002a2e8c5d88ba11752138c2af81db0dee2eb42ea83ed1749005639f84ad0e5a0f5c45187a709fe14dc1b683ed1971004e00187e90e7e12b400983d7002a33346788d0316ea42c200ac35b0d620ec2009cbb1175a00f45d74011800a001c328800b0002003400481dd0092260c67c8ceb0cf63b84464915b17e200ba005c00d000200240ee8049000a001c45080df001e01bc1a3800b19f219ec05e8cf68017163c00d806d06c20fa414680bf01b629ec22783ed0216068c0144007801a000400483a50352206400584990d062a3401e8a8e8003001c010800b0d222a448f6800119b616342c38cf101fe3332003c02123da1a5c000800b0aa216342c3868f000e0b240088a8a800f001c2568cf5151a335c6768cc90d5a031a008c2c919aa013c67540078e5e1cc46634005801a004c5348005004230aa002c02f000a00343a9801100d2005405780070cf6004c53480170f3a09740b5401798362be42df8c2109c6157c2844005816a005400e827d015e00343a9801100d21cb40038af9002629a44aa80190a6e2e24002808b0061005600680b50fd230943a98011064601a2008c0b5001a001c57c801314d22554346801102fa0d5461084ad18362e242af8015017610bc2be8040802b0f5c39f80af0d6e000c4514007801a004c53480151842005c615824f016a22a460d801f0d1a1cfc3cd891f080e2e2404980af0d6e001c00190b0803f003400a8c21002e30ac0098a69016a22a460d855f00d219ec01287e90d0602bc00f82430afa180a012c00d002e30ac33d80151842004c53480b51152306c2af91e10eb2234412187b5015e205c2b18b88803f19ec0068c21016a1fa405784e32271005e0068013004900361d0800c802b004c46f8a68801b00341cf80210d2e002c54686910d1e2a441648a8a801b005c6838d05002a2ecc0198cf3003e00346808035004e0ad201ac6710d4a23b447787a50f6a2f1c327401f8d821b0c67d8cbf050a19dc326400d802e341c019801f19e634143528015176600d467d82850cee030c1d980e509c62c940068cbe806b0e0c019801f19e600545d98b7b0b4a24ac667809f082a0242013c5d3005d007e01a8cf2802f00545d98a2f139a0d542b483d90d1a340467d82850526341200ac03319e633a42d6839f1526009c683879b0e66005c12783f307b20054656836f0772341200ac2fd0029005e019839f1526009c683879b05fa270c01b8769002e33ec0be887f10aa007c2e64017802e1ccc0198cf319d216b41e98d050d56147c096851d0f422c9414089bd069e245c16b8415099224ec18b82e3197e023c04b85d3083a040c23e8076806f2c940198cf319d216b465681bf04223412013c03319e6009c01ac5ad005d009e019835b0d620a041e982fd0e66147c0968317006a19dc3388cfb1a021fa465f809b164a341400a8026806b1ccc1114033806a2c9401c8ccf0b7a0e0c01980371a0e0f541cf8a930e66037c65f86af0c522f3c28e812d11d6217c01d8bb300de33a41ec84f100f6022420a8cfb0d8224ac73b8d0080770a040694039873e12fc5494037873e2a4c01b8beb199d00de0088cfb073e2a4c12e891f17661ad41c18385006a2c941ea87330b7a049c28f822b025a0b5c56380df197d00d61cf88df152500c60188021013e00bc39683a1016a1a14621855912aa174401a806902fa1a341aa8c1b01762e2405786b7093e0174003801515f100d62e885ad0ab202d41d0867b0be61d644ac84e3119608ec057885d036201d408f8ec1183500c60178021013e13cc0ad8031188615642e88003063d00c671c8021013e00bc67980370072154c667803500622c9201ac021013e270c39983d500760f6401a8cad0cde0264683817d145e2d8201dc021138616b404f92b90df623ac0df8cad006a0f8c3fe811703020ba465f8431093633ea01cc02f004233cc04f85d102b613cc44140378042002201ace39073a1c9c1bf8381072e05c412582548063093c3e5401b80360712017c02f19ce00c4674803519c20b2434b8ce2806b00c467480210d1e002a018c02f19ce0e840d483a50cf6307c6708a870ca20d846618ba70ac622d445888cd22b63b845af855f07b201bc66f402f933600bc67483a103520e9460f8ce1150e008c02c8295038900be3488853001500ae64f923680531a4c31d8472804f0b4465683111765005e0138029002d009e013801700fa00ac4dc802d80460a3414a868d0356071400540279332005c0d489a501020214015836100460e94494827d11fe1ac43288027014e2632015c0170742254a014c1a91349009e03f80830625005e01380171381009e4cf89c1000215448f686970b0e164c4d584ad11fe264c3a489990baa020427984cb03fa26340ba88d6804b00042c98a688043164c00040178b1a0002009c39f02e600b400586890d221a3c6128c290592308a002c013002e00140164013802600142b784f90e9a0ddc3bf86f30ece117c1204017800a005c0148c930e260eda00bc0170512004c211891d03e1005e0098433084600144f68ab10bc200144f68ab10026) (q (ReplayFast.packedGroup 3 0xb2001c007001a000400483a5000a06a43cd8a8b0ca2331c0058b1d0006037c4c18ceb005e13c45e583051949000e0068001001206a400280070f360e94545800b163a1cb40078cb704fa000c00884eb114213840504003801a00040018008802306a46758651130632dc3cd800b163a1cb477088cb0f8a028451783d92451002e05484ce800f00340008009000a001c00580110ca206a458e8cf90152133c33d8cb70f3a260c1798cea80230044002800d00020024011829506c2001c009813d049e133c032827f016200ac1f74013801a00040048005000e000c328836100162c8c5728b1506b62c8405e8e1d0235) (ReplayFast.packedGroup 0 0x6800500020024003800300da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41664 : (runProg 6 (evenMask 217) (s41664,get4 s41664 0) p41664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h55 h63 h64 h84 h91 h94 h96 h100 h104 h109 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41664 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z6968,(R u1 Z5 1)⟩,⟨Z687,(R Z4624 u109 109),Z687,Z687⟩,⟨(R u65 Z1689 65),Z5296,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,(R Z5858 u117 117),Z2484,Z2484⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3755,(R Z7247 u55 55),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z875 20),(R (R Z4802 u27 27) u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1885,(R Z5399 u117 117),Z1885,Z1885⟩,⟨Z2694,Z6200,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3992 u27 27) u91 91),(R (R Z7626 u55 55) u104 104),(R u1 Z389 1)⟩,⟨Z1078,Z4943,Z1078,Z1078⟩,⟨(R u121 Z2125 121),(R (R Z5501 u27 27) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2940 57),Z6488,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z553,(R (R Z4314 u27 27) u91 91),Z553,Z553⟩,⟨(R u121 Z1280 121),Z5049,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2279 100),(R Z5765 u109 109),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3204 126),Z6795,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3591,Z7049,(R u65 Z24 65)⟩,⟨(R u7 Z723 7),Z4663,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1739 100),(R (R Z5320 u27 27) u91 91),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2547 121),Z5976,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z3794,Z7303,Z270⟩,⟨(R Z916 u84 84),Z4857,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1931,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1931,Z1931⟩,⟨(R (R Z2745 u55 55) u61 61),Z6268,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩⟩,⟨⟨Z452,(R Z4107 u117 117),(R Z7816 u55 55),Z452⟩,⟨Z1112,(R (R (R Z4962 u27 27) u91 91) u117 117),Z1112,Z1112⟩,⟨Z2187,(R Z5563 u109 109),Z2187,Z2187⟩,⟨(R u121 Z2960 121),Z6596,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z579,(R (R Z4344 u27 27) u91 91),Z579,Z579⟩,⟨(R u28 (R u20 Z1409 20) 28),(R (R Z5211 u27 27) u91 91),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R Z2316 u61 61),Z5786,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3318,(R Z6838 u55 55),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z7087,(R u1 Z40 1)⟩,⟨(R Z779 u32 32),(R Z4714 u117 117),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1765,Z5363,Z1765,Z1765⟩,⟨Z2608,Z6052,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z318 71),Z3837,Z7464,(R u71 Z318 71)⟩,⟨(R u20 Z977 20),(R Z4876 u109 109),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1974 u104 104),(R (R Z5464 u27 27) u91 91),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2816 126),(R Z6332 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z480,Z4231,Z7849,Z480⟩,⟨(R u7 Z1146 7),Z5006,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2233,(R Z5717 u109 109),Z2233,Z2233⟩,⟨(R u57 Z3020 57),(R Z6677 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,(R (R Z4363 u27 27) u91 91),Z615,Z615⟩,⟨Z1484,Z5232,Z1484,Z1484⟩,⟨(R u126 Z2386 126),(R Z5807 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3712,(R Z7163 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z806,Z4777,Z806,Z806⟩,⟨(R u100 Z1848 100),Z5380,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2663,Z6124,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z335 7),Z3877,Z7543,(R u7 Z335 7)⟩,⟨Z1027,Z4901,Z1027,Z1027⟩,⟨(R Z2024 u104 104),(R (R (R Z5482 u27 27) u91 91) u109 109),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2902 u55 55) u64 64),Z6416,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩⟩,⟨⟨(R Z518 u27 27),Z4279,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u96 Z1217 96),(R Z5030 u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2255,(R Z5743 u117 117),Z2255,Z2255⟩,⟨(R Z3119 u92 92),(R Z6743 u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z654,Z4546,Z654,Z654⟩,⟨(R u96 Z1581 96),Z5275,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2449 u109 109),(R (R Z5832 u109 109) u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3427,Z6920,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3527,(R Z6977 u104 104),(R u1 Z12 1)⟩,⟨(R Z702 u94 94),(R (R Z4635 u109 109) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1698 65),Z5301,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2502 u104 104),Z5866,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3760,Z7280,(R u71 (R u65 Z231 65) 71)⟩,⟨Z895,(R (R Z4806 u27 27) u91 91),Z895,Z895⟩,⟨Z1897,(R Z5404 u117 117),Z1897,Z1897⟩,⟨(R u100 Z2700 100),Z6220,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4035 u117 117),(R Z7632 u55 55),(R u1 Z405 1)⟩,⟨Z1084,Z4947,Z1084,Z1084⟩,⟨Z2151,(R Z5534 u109 109),Z2151,Z2151⟩,⟨(R (R u57 Z2948 57) u61 61),Z6508,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z557,(R (R Z4329 u27 27) u91 91),Z557,Z557⟩,⟨(R u28 Z1291 28),(R (R Z5193 u27 27) u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u100 Z2283 100),(R Z5770 u117 117),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u63 Z3230 63),(R Z6805 u55 55),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,Z7055,(R u65 Z28 65)⟩,⟨(R u71 Z739 71),Z4668,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,(R (R Z5324 u27 27) u91 91),Z1744,Z1744⟩,⟨Z2576,Z6004,Z2576,Z2576⟩⟩,⟨⟨Z291,Z3806,Z7329,Z291⟩,⟨Z956,Z4862,Z956,Z956⟩,⟨Z1945,(R (R (R Z5427 u27 27) u91 91) u117 117),Z1945,Z1945⟩,⟨(R u62 Z2780 62),Z6280,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z461,(R (R Z4195 u27 27) u91 91),(R Z7829 u55 55),Z461⟩,⟨Z1121,Z4969,Z1121,Z1121⟩,⟨Z2194,(R Z5573 u117 117),Z2194,Z2194⟩,⟨(R u121 Z2964 121),(R Z6628 u55 55),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z587,(R (R Z4350 u27 27) u91 91),Z587,Z587⟩,⟨Z1448,(R (R Z5215 u27 27) u91 91),Z1448,Z1448⟩,⟨(R Z2321 u61 61),(R (R Z5792 u109 109) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3322,Z6866,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,Z7091,(R u1 Z45 1)⟩,⟨Z788,Z4737,Z788,Z788⟩,⟨(R Z1789 u36 36),Z5367,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2613,Z6072,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),Z3858,Z7484,(R u71 Z322 71)⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z4881 u109 109),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u7 Z1981 7),(R (R Z5468 u27 27) u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2858,Z6352,Z2858,Z2858⟩⟩,⟨⟨Z484,Z4244,Z484,Z484⟩,⟨(R u71 Z1165 71),(R Z5013 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2238,(R Z5725 u109 109),Z2238,Z2238⟩,⟨(R u57 Z3032 57),(R (R Z6688 u55 55) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z624,(R Z4392 u109 109),Z624,Z624⟩,⟨(R Z1497 u94 94),(R Z5260 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2393 126),(R Z5812 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3382,Z6893,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,Z7168,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z828 1),(R (R Z4784 u27 27) u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1858 100),Z5385,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2667,Z6144,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z340 7),Z3881,(R Z7565 u55 55),(R u7 Z340 7)⟩,⟨Z1044,Z4926,Z1044,Z1044⟩,⟨Z2054,(R (R (R Z5486 u27 27) u91 91) u109 109),Z2054,Z2054⟩,⟨Z2911,Z6436,Z2911,Z2911⟩⟩,⟨⟨(R Z540 u91 91),Z4287,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1228 96),(R Z5034 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2266 u36 36),(R Z5748 u117 117),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6751,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z663,Z4563,Z663,Z663⟩,⟨(R u96 Z1641 96),(R Z5281 u117 117),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5839 u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3445,Z6932,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3534,Z6990,(R u1 Z16 1)⟩,⟨(R u7 Z707 7),(R Z4643 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z5307 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u104 104),Z5910,(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨Z259,Z3776,Z7288,Z259⟩,⟨Z908,(R (R Z4810 u27 27) u91 91),Z908,Z908⟩,⟨(R (R Z1921 u109 109) u117 117),Z5409,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u100 Z2709 100),Z6236,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u65 Z422 65),Z4056,Z7675,(R u65 Z422 65)⟩,⟨Z1098,(R (R Z4952 u27 27) u91 91),Z1098,Z1098⟩,⟨Z2161,Z5548,Z2161,Z2161⟩,⟨(R u121 Z2952 121),Z6528,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4334 u27 27) u91 91),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1305,Z5199,Z1305,Z1305⟩,⟨Z2287,(R Z5775 u117 117),Z2287,Z2287⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z6814,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,Z7068,(R u65 Z32 65)⟩,⟨(R u71 Z746 71),Z4684,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1752 100),Z5331,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2585,Z6020,Z2585,Z2585⟩⟩,⟨⟨Z296,Z3826,Z7384,Z296⟩,⟨(R (R Z968 u84 84) u91 91),Z4866,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1955,(R (R Z5455 u27 27) u91 91),Z1955,Z1955⟩,⟨(R u62 Z2787 62),(R Z6292 u55 55),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z469,Z4215,Z7837,Z469⟩,⟨(R Z1127 u94 94),Z4974,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2210,Z5584,Z2210,Z2210⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6644,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z595 u92 92),(R (R (R Z4354 u27 27) u91 91) u117 117),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1455,(R (R Z5219 u27 27) u91 91),Z1455,Z1455⟩,⟨(R u62 Z2356 62),Z5797,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3328,Z6878,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,Z7104,(R u65 Z65 65)⟩,⟨Z797,Z4746,Z797,Z797⟩,⟨(R u100 Z1794 100),Z5371,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2643,(R Z6084 u104 104),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z327 71),Z3862,Z7498,(R u71 Z327 71)⟩,⟨(R u28 (R u20 Z985 20) 28),Z4886,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u7 Z1992 7),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6376,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z488,(R (R Z4254 u27 27) u91 91),Z488,Z488⟩,⟨(R u71 Z1172 71),(R Z5017 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,(R Z5730 u109 109),Z2242,Z2242⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z6705 u55 55),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z631,Z4526,Z631,Z631⟩,⟨(R u62 Z1510 62),Z5265,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2402,(R Z5820 u109 109),Z2402,Z2402⟩,⟨Z3388,Z6897,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z7176,Z141⟩,⟨(R u65 Z847 65),(R Z4791 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5390 u109 109),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u20 Z2673 20),Z6160,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z361 71),Z3885,Z7582,(R u71 Z361 71)⟩,⟨Z1054,Z4932,Z1054,Z1054⟩,⟨(R u57 Z2089 57),(R (R Z5491 u27 27) u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2926,Z6452,Z2926,Z2926⟩⟩,⟨⟨(R Z545 u91 91),(R Z4297 u117 117),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u57 Z1244 57),Z5039,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2271,Z5755,Z2271,Z2271⟩,⟨(R u62 Z3193 62),Z6762,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z676,Z4584,Z676,Z676⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z5287 u109 109),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2461,Z5844,Z2461,Z2461⟩,⟨Z3454,Z6947,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R Z7026 u55 55),(R u65 Z20 65)⟩,⟨(R u7 Z716 7),Z4654,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R (R Z5316 u27 27) u91 91),Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z5960,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z266,Z3784,(R Z7292 u55 55),Z266⟩,⟨(R Z912 u84 84),Z4850,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1925,Z5415,Z1925,Z1925⟩,⟨(R (R Z2740 u55 55) u61 61),Z6248,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4064 u27 27) u91 91),(R Z7729 u55 55),(R u65 Z430 65)⟩,⟨Z1103,(R (R (R Z4958 u27 27) u91 91) u109 109),Z1103,Z1103⟩,⟨Z2180,Z5556,Z2180,Z2180⟩,⟨(R u121 Z2956 121),Z6580,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z573,(R (R (R Z4339 u27 27) u91 91) u109 109),Z573,Z573⟩,⟨(R (R Z1337 u92 92) u94 94),Z5203,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2304,Z5780,Z2304,Z2304⟩,⟨(R u126 Z3304 126),Z6833,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z7078,(R u1 Z36 1)⟩,⟨Z754,Z4704,Z754,Z754⟩,⟨Z1756,Z5335,Z1756,Z1756⟩,⟨Z2599,Z6036,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z308 7),Z3830,Z7412,(R u7 Z308 7)⟩,⟨(R u20 Z973 20),Z4871,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1968,(R (R Z5459 u27 27) u91 91),Z1968,Z1968⟩,⟨(R u126 Z2809 126),Z6308,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z476,(R Z4224 u109 109),(R Z7844 u104 104),Z476⟩,⟨(R u7 Z1135 7),Z5002,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2226,Z5711,Z2226,Z2226⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6660,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z599,(R (R Z4359 u27 27) u91 91),Z599,Z599⟩,⟨(R Z1469 u61 61),(R Z5227 u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2364 62),Z5802,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3341,Z6884,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R Z7147 u104 104),(R u65 Z69 65)⟩,⟨(R u96 Z801 96),Z4768,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1805,Z5376,Z1805,Z1805⟩,⟨Z2658,Z6108,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z331 71),Z3873,Z7510,(R u71 Z331 71)⟩,⟨(R u20 Z989 20),Z4892,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2019 71),(R (R (R Z5477 u27 27) u91 91) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2890,Z6396,Z2890,Z2890⟩⟩,⟨⟨Z492,Z4271,Z492,Z492⟩,⟨(R u20 Z1189 20),Z5024,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2248,Z5738,Z2248,Z2248⟩,⟨(R Z3092 u64 64),Z6713,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4539 u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1553,Z5271,Z1553,Z1553⟩,⟨Z2423,(R Z5826 u109 109),Z2423,Z2423⟩,⟨Z3415,Z6911,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3739,Z7200,(R u100 Z185 100)⟩,⟨(R u65 Z854 65),(R Z4795 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5394 u109 109),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u20 Z2681 20),Z6180,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z366 71),Z3986,Z7586,(R u71 Z366 71)⟩,⟨(R Z1074 u117 117),(R (R Z4937 u27 27) u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2112 121),(R (R Z5496 u27 27) u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2930 u104 104),Z6472,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u28 Z549 28),Z4303,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1268 121),Z5044,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2275,(R Z5761 u109 109),Z2275,Z2275⟩,⟨(R u126 Z3198 126),Z6790,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z680,(R Z4607 u117 117),Z680,Z680⟩,⟨Z1659,Z5292,Z1659,Z1659⟩,⟨(R Z2475 u64 64),Z5850,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3470,Z6956,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z6970 u55 55),(R u1 Z6 1)⟩,⟨Z689,(R Z4628 u109 109),Z689,Z689⟩,⟨(R u65 Z1692 65),Z5298,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z5860,Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R Z7271 u55 55),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z877 20),(R (R Z4803 u27 27) u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1888,Z5400,Z1888,Z1888⟩,⟨(R u100 Z2695 100),Z6208,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u1 Z392 1),Z4014,Z7627,(R u1 Z392 1)⟩,⟨Z1079,(R Z4944 u109 109),Z1079,Z1079⟩,⟨(R Z2131 u109 109),(R (R (R Z5503 u27 27) u91 91) u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2945 57),(R Z6489 u55 55),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4316 u27 27) u91 91),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1288,(R Z5051 u117 117),Z1288,Z1288⟩,⟨Z2280,(R Z5766 u109 109),Z2280,Z2280⟩,⟨(R u126 Z3205 126),Z6800,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7052 u55 55),(R u65 Z25 65)⟩,⟨(R u7 Z725 7),Z4664,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1740 100),(R (R Z5321 u27 27) u91 91),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2548 121),Z5980,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z287,Z3801,(R Z7306 u55 55),Z287⟩,⟨(R u20 Z921 20),Z4859,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1935,(R (R Z5424 u27 27) u91 91),Z1935,Z1935⟩,⟨Z2772,Z6272,Z2772,Z2772⟩⟩,⟨⟨Z453,Z4115,(R Z7817 u55 55),Z453⟩,⟨Z1114,(R (R Z4963 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2188,(R Z5564 u109 109),Z2188,Z2188⟩,⟨(R u121 Z2961 121),(R Z6600 u55 55),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z581,(R (R Z4346 u27 27) u91 91),Z581,Z581⟩,⟨(R u28 Z1410 28),(R (R Z5212 u27 27) u91 91),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2318 u61 61),(R Z5789 u109 109),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3319,(R Z6858 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,Z7088,(R u1 Z41 1)⟩,⟨Z780,(R Z4715 u117 117),Z780,Z780⟩,⟨Z1779,Z5364,Z1779,Z1779⟩,⟨Z2610,Z6056,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z319 71),Z3839,Z7465,(R u71 Z319 71)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z4877 u109 109),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1975,(R (R (R Z5465 u27 27) u91 91) u109 109),Z1975,Z1975⟩,⟨(R u126 Z2818 126),Z6340,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z481,(R Z4239 u117 117),(R Z7850 u55 55),Z481⟩,⟨(R u71 Z1158 71),Z5007,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2234,Z5718,Z2234,Z2234⟩,⟨(R u57 Z3021 57),(R Z6680 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z620,(R (R Z4364 u27 27) u91 91),Z620,Z620⟩,⟨Z1487,Z5233,Z1487,Z1487⟩,⟨(R u126 Z2388 126),Z5808,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z6889,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,(R Z7164 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,Z4778,Z811,Z811⟩,⟨(R u100 Z1852 100),(R Z5382 u109 109),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2664,Z6128,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z336 7),Z3878,(R Z7545 u55 55),(R u7 Z336 7)⟩,⟨Z1030,Z4921,Z1030,Z1030⟩,⟨Z2044,(R (R (R Z5483 u27 27) u91 91) u109 109),Z2044,Z2044⟩,⟨(R Z2904 u64 64),Z6424,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4282 u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u96 Z1222 96),(R Z5031 u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2258,Z5744,Z2258,Z2258⟩,⟨(R Z3120 u92 92),Z6744,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z655,Z4554,Z655,Z655⟩,⟨(R u96 Z1582 96),(R Z5277 u109 109),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z5833 u109 109) u117 117),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3430,Z6925,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3528,Z6979,(R u1 Z13 1)⟩,⟨(R Z703 u94 94),(R Z4639 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5303 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2503,(R Z5869 u117 117),Z2503,Z2503⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3762,(R Z7284 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z897,(R (R Z4807 u27 27) u91 91),Z897,Z897⟩,⟨Z1898,Z5405,Z1898,Z1898⟩,⟨Z2703,Z6224,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z415 65),Z4038,Z7641,(R u65 Z415 65)⟩,⟨Z1087,(R Z4948 u117 117),Z1087,Z1087⟩,⟨Z2154,Z5542,Z2154,Z2154⟩,⟨(R u121 Z2949 121),Z6512,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4330 u27 27) u91 91),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1299 28),Z5194,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2284,Z5771,Z2284,Z2284⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6807,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3608,Z7061,(R u65 Z29 65)⟩,⟨(R u71 Z740 71),(R Z4679 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,(R (R Z5325 u27 27) u91 91),Z1746,Z1746⟩,⟨Z2581,Z6008,Z2581,Z2581⟩⟩,⟨⟨Z293,Z3808,Z7337,Z293⟩,⟨(R (R Z964 u84 84) u91 91),Z4863,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1948,(R (R Z5428 u27 27) u91 91),Z1948,Z1948⟩,⟨(R u62 Z2781 62),Z6281,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z462,(R (R Z4196 u27 27) u91 91),(R Z7831 u55 55),Z462⟩,⟨(R Z1123 u94 94),Z4970,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2196,Z5574,Z2196,Z2196⟩,⟨Z2965,Z6632,Z2965,Z2965⟩⟩,⟨⟨Z590,(R (R Z4351 u27 27) u91 91),Z590,Z590⟩,⟨Z1449,(R (R Z5216 u27 27) u91 91),Z1449,Z1449⟩,⟨Z2348,(R Z5793 u109 109),Z2348,Z2348⟩,⟨Z3323,(R Z6868 u55 55),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,Z7092,(R u65 Z62 65)⟩,⟨(R u96 Z790 96),Z4741,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1790 u36 36),Z5368,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2623,Z6076,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z324 71),Z3859,(R Z7488 u55 55),(R u71 Z324 71)⟩,⟨(R u20 Z982 20),Z4883,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1984 7),(R (R (R Z5469 u27 27) u91 91) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6356,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z485,Z4246,Z485,Z485⟩,⟨(R u71 Z1167 71),Z5014,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2239,(R Z5727 u109 109),Z2239,Z2239⟩,⟨(R u121 Z3046 121),Z6692,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z625,Z4396,Z625,Z625⟩,⟨(R Z1498 u94 94),Z5261,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2394 126),(R Z5817 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3384,Z6894,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,(R Z7171 u55 55),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z840 65),Z4788,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1859 100),(R Z5386 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2668,Z6148,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z341 7),Z3882,(R Z7566 u55 55),(R u7 Z341 7)⟩,⟨Z1047,Z4927,Z1047,Z1047⟩,⟨(R Z2055 u36 36),(R (R Z5488 u27 27) u91 91),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2913,Z6440,Z2913,Z2913⟩⟩,⟨⟨Z541,Z4288,Z541,Z541⟩,⟨(R Z1231 u84 84),Z5036,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2267 u36 36),Z5750,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u62 Z3190 62),(R Z6759 u104 104),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z664,(R Z4575 u117 117),Z664,Z664⟩,⟨(R u96 Z1642 96),Z5283,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2454,Z5840,Z2454,Z2454⟩,⟨Z3446,Z6933,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R Z7021 u55 55),(R u1 Z17 1)⟩,⟨(R u7 Z710 7),(R Z4644 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,(R Z5308 u117 117),Z1706,Z1706⟩,⟨Z2507,Z5926,Z2507,Z2507⟩⟩,⟨⟨Z261,Z3778,(R Z7289 u55 55),Z261⟩,⟨Z909,(R (R Z4811 u27 27) u91 91),Z909,Z909⟩,⟨(R (R Z1922 u109 109) u117 117),Z5410,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2714 u84 84),Z6240,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u65 Z424 65),Z4060,(R Z7679 u104 104),(R u65 Z424 65)⟩,⟨Z1099,(R (R Z4955 u27 27) u91 91),Z1099,Z1099⟩,⟨Z2162,Z5549,Z2162,Z2162⟩,⟨(R u121 Z2953 121),(R Z6532 u55 55),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4335 u27 27) u91 91),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1313,(R Z5200 u109 109),Z1313,Z1313⟩,⟨(R u100 Z2288 100),Z5776,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3301 126),Z6815,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,Z7069,(R u65 Z33 65)⟩,⟨(R u71 Z748 71),Z4688,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1753 100),(R Z5332 u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2586,Z6024,Z2586,Z2586⟩⟩,⟨⟨Z297,Z3827,(R Z7387 u55 55),Z297⟩,⟨(R Z969 u91 91),(R Z4868 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1957,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1957,Z1957⟩,⟨(R u62 Z2789 62),Z6296,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z470,Z4219,Z7840,Z470⟩,⟨(R Z1128 u94 94),(R Z4975 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2212,Z5708,Z2212,Z2212⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6648,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z596 u92 92),(R (R (R Z4355 u27 27) u91 91) u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1458,(R (R Z5220 u27 27) u91 91),Z1458,Z1458⟩,⟨(R u62 Z2358 62),(R Z5798 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3333,Z6879,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,Z7112,(R u65 Z66 65)⟩,⟨(R u96 Z798 96),(R Z4747 u117 117),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1796 100),Z5373,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2644,Z6092,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z328 71),Z3863,Z7499,(R u71 Z328 71)⟩,⟨(R u20 Z986 20),Z4887,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1995 7),(R (R Z5474 u27 27) u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2876 u127 127),Z6380,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z489,(R (R Z4255 u27 27) u91 91),Z489,Z489⟩,⟨(R u71 Z1174 71),Z5018,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,(R Z5734 u117 117),Z2243,Z2243⟩,⟨Z3071,(R Z6706 u55 55),Z3071,Z3071⟩⟩,⟨⟨Z646,Z4531,Z646,Z646⟩,⟨(R u62 Z1518 62),Z5266,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2404 63),(R Z5821 u109 109),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3390,Z6898,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3735,(R Z7187 u55 55),(R u20 Z158 20)⟩,⟨(R u65 Z849 65),Z4792,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5391 u109 109),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u20 Z2675 20),(R Z6168 u55 55),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z362 71),Z3886,(R Z7583 u104 104),(R u71 Z362 71)⟩,⟨Z1060,(R Z4933 u117 117),Z1060,Z1060⟩,⟨(R u57 Z2095 57),(R (R Z5492 u27 27) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2927 u104 104),Z6460,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z546,(R Z4298 u117 117),Z546,Z546⟩,⟨(R u57 Z1245 57),Z5040,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2272,(R Z5757 u117 117),Z2272,Z2272⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6775,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z677,(R Z4590 u109 109),Z677,Z677⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R (R Z5288 u109 109) u117 117),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2463,Z5845,Z2463,Z2463⟩,⟨Z3456,Z6951,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R Z7035 u55 55),(R u65 Z21 65)⟩,⟨(R u7 Z719 7),Z4656,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1732,(R (R Z5317 u27 27) u91 91),Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z5964,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,Z3786,Z7293,Z267⟩,⟨(R Z913 u84 84),(R Z4851 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1926,(R (R Z5420 u27 27) u91 91),Z1926,Z1926⟩,⟨(R (R Z2741 u55 55) u61 61),Z6252,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4078,(R Z7732 u55 55),(R u65 Z431 65)⟩,⟨Z1105,(R (R Z4959 u27 27) u91 91),Z1105,Z1105⟩,⟨Z2183,(R Z5559 u109 109),Z2183,Z2183⟩,⟨(R u121 Z2957 121),(R Z6584 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z574,(R (R (R Z4340 u27 27) u91 91) u109 109),Z574,Z574⟩,⟨(R Z1339 u94 94),(R Z5204 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2306,Z5781,Z2306,Z2306⟩,⟨(R u126 (R u96 Z3305 96) 126),Z6835,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,Z7079,(R u1 Z37 1)⟩,⟨Z758,(R Z4711 u117 117),Z758,Z758⟩,⟨Z1757,(R Z5336 u117 117),Z1757,Z1757⟩,⟨Z2602,Z6040,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z309 7),Z3831,Z7420,(R u7 Z309 7)⟩,⟨(R u20 Z974 20),(R Z4872 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1971 u104 104),(R (R (R Z5460 u27 27) u91 91) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2812 126),Z6316,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z477,Z4226,(R (R Z7845 u55 55) u104 104),Z477⟩,⟨(R u7 Z1137 7),Z5003,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2228,Z5712,Z2228,Z2228⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6664,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z602,(R (R Z4360 u27 27) u91 91),Z602,Z602⟩,⟨(R Z1470 u61 61),Z5228,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2365 62),(R Z5803 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3351,Z6885,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R Z7158 u104 104),(R u65 Z70 65)⟩,⟨Z802,(R (R Z4769 u27 27) u91 91),Z802,Z802⟩,⟨Z1808,Z5377,Z1808,Z1808⟩,⟨Z2660,Z6112,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z332 71),Z3874,Z7516,(R u71 Z332 71)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z4894 u117 117),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u71 Z2021 71),(R (R Z5478 u27 27) u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2897,(R Z6400 u55 55),Z2897,Z2897⟩⟩,⟨⟨Z493,Z4274,Z493,Z493⟩,⟨(R u20 Z1195 20),(R Z5025 u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2249,(R Z5739 u117 117),Z2249,Z2249⟩,⟨Z3105,Z6731,Z3105,Z3105⟩⟩,⟨⟨(R Z651 u109 109),(R Z4540 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u63 Z1568 63),Z5272,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2432,(R (R Z5828 u109 109) u117 117),Z2432,Z2432⟩,⟨Z3422,Z6913,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3741,(R Z7201 u55 55),(R Z188 u84 84)⟩,⟨(R u65 Z856 65),Z4796,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5395 u109 109),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u20 Z2684 20),Z6184,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z368 71),Z3988,(R Z7587 u55 55),(R u71 Z368 71)⟩,⟨(R Z1075 u117 117),Z4938,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z5497 u27 27) u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2935 57),(R Z6476 u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z550,Z4306,Z550,Z550⟩,⟨(R u121 Z1270 121),Z5045,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2276 100),(R Z5762 u109 109),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3200 126),Z6791,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z682,Z4614,Z682,Z682⟩,⟨(R u1 Z1663 1),Z5293,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2477 u64 64),Z5854,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3471,Z6957,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,Z6974,(R u1 Z7 1)⟩,⟨(R Z699 u94 94),(R Z4632 u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5299 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2493,(R Z5863 u117 117),Z2493,Z2493⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3758,Z7275,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z879 20),(R (R Z4804 u27 27) u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1893,Z5401,Z1893,Z1893⟩,⟨Z2697,Z6212,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z398 1),Z4026,Z7630,(R u1 Z398 1)⟩,⟨Z1081,Z4945,Z1081,Z1081⟩,⟨Z2136,(R (R (R Z5504 u27 27) u91 91) u117 117),Z2136,Z2136⟩,⟨(R u57 Z2946 57),(R Z6492 u55 55),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z555,(R (R Z4326 u27 27) u91 91),Z555,Z555⟩,⟨(R u28 Z1289 28),(R Z5052 u117 117),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2281,Z5768,Z2281,Z2281⟩,⟨(R u126 Z3207 126),Z6803,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,Z7053,(R u65 Z26 65)⟩,⟨(R u71 Z733 71),Z4666,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1741 100),(R (R Z5322 u27 27) u91 91),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2560,Z5984,Z2560,Z2560⟩⟩,⟨⟨Z288,Z3803,Z7321,Z288⟩,⟨(R u20 Z924 20),(R Z4860 u109 109),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1936,(R (R Z5425 u27 27) u91 91),Z1936,Z1936⟩,⟨(R u62 Z2774 62),(R Z6273 u104 104),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z456,Z4116,(R Z7822 u55 55),Z456⟩,⟨Z1115,(R (R Z4964 u27 27) u91 91),Z1115,Z1115⟩,⟨Z2189,(R Z5568 u117 117),Z2189,Z2189⟩,⟨(R u121 Z2962 121),Z6604,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z583,(R (R Z4347 u27 27) u91 91),Z583,Z583⟩,⟨(R u28 (R u20 Z1414 20) 28),(R (R Z5213 u27 27) u91 91),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R Z2319 u61 61),(R Z5790 u109 109),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3320,(R Z6864 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,Z7089,(R u1 Z43 1)⟩,⟨(R Z783 u32 32),Z4724,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1787 u36 36),(R Z5365 u109 109),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2611,Z6060,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z320 71),Z3840,Z7475,(R u71 Z320 71)⟩,⟨(R u28 (R u20 Z979 20) 28),(R (R Z4879 u109 109) u117 117),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R Z1976 u104 104),(R (R Z5466 u27 27) u91 91),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2821 u117 117),Z6344,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z482,(R Z4240 u117 117),(R Z7851 u55 55),Z482⟩,⟨(R u71 Z1161 71),(R Z5008 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2236,Z5719,Z2236,Z2236⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6684 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z621,Z4380,Z621,Z621⟩,⟨(R Z1495 u94 94),Z5258,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2390 126),Z5809,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,Z6890,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3715,(R (R Z7166 u55 55) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z817 1),(R Z4780 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1853 100),Z5383,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2665,Z6136,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z338 7),Z3879,Z7554,(R u7 Z338 7)⟩,⟨Z1032,(R (R Z4922 u27 27) u91 91),Z1032,Z1032⟩,⟨(R Z2052 u36 36),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2905,Z6428,Z2905,Z2905⟩⟩,⟨⟨Z523,(R Z4283 u109 109),Z523,Z523⟩,⟨(R u96 Z1223 96),(R (R Z5032 u109 109) u117 117),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2261,Z5745,Z2261,Z2261⟩,⟨(R Z3121 u92 92),Z6745,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z657,(R Z4558 u109 109),Z657,Z657⟩,⟨(R (R Z1605 u91 91) u127 127),Z5278,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5835 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3441,Z6928,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3531,Z6980,(R u1 Z14 1)⟩,⟨(R Z704 u94 94),(R Z4640 u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1701 65),Z5304,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2504 u104 104),Z5874,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3763,(R (R Z7286 u55 55) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z899,(R (R Z4808 u27 27) u91 91),Z899,Z899⟩,⟨(R Z1919 u109 109),Z5406,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u100 Z2704 100),Z6228,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u65 Z418 65),Z4042,(R Z7673 u104 104),(R u65 Z418 65)⟩,⟨Z1088,Z4949,Z1088,Z1088⟩,⟨Z2157,Z5545,Z2157,Z2157⟩,⟨(R u121 Z2950 121),(R Z6516 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4331 u27 27) u91 91),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1300 28),Z5197,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u100 Z2285 100),Z5772,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6812,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,Z7064,(R u65 Z30 65)⟩,⟨(R u71 Z742 71),(R Z4680 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1749 100),Z5329,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2582,(R Z6012 u104 104),Z2582,Z2582⟩⟩,⟨⟨Z294,Z3809,Z7340,Z294⟩,⟨(R Z966 u84 84),(R Z4864 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1949,(R (R Z5429 u27 27) u91 91),Z1949,Z1949⟩,⟨(R u62 Z2783 62),Z6284,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z465,Z4211,(R Z7832 u55 55),Z465⟩,⟨(R Z1124 u94 94),(R Z4971 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,(R Z5581 u117 117),Z2198,Z2198⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6636 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4352 u27 27) u91 91),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1450,(R (R Z5217 u27 27) u91 91),Z1450,Z1450⟩,⟨(R u62 Z2351 62),(R Z5794 u109 109),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3324,Z6871,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R Z7094 u55 55),(R u65 Z63 65)⟩,⟨(R u96 Z794 96),(R Z4743 u109 109),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1791,(R Z5369 u117 117),Z1791,Z1791⟩,⟨(R Z2634 u55 55),Z6080,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u71 Z325 71),Z3860,Z7490,(R u71 Z325 71)⟩,⟨(R u20 Z983 20),Z4884,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1986 7),(R (R Z5470 u27 27) u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6360,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z486,Z4247,Z486,Z486⟩,⟨(R u71 Z1169 71),Z5015,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2240,(R (R Z5728 u109 109) u117 117),Z2240,Z2240⟩,⟨(R u121 Z3047 121),(R Z6700 u55 55),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z626,(R Z4408 u117 117),Z626,Z626⟩,⟨(R u62 Z1507 62),Z5262,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2396 u109 109),(R Z5818 u109 109),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3385,Z6895,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3729,(R Z7172 u55 55),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z843 65),Z4789,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1860 100),Z5387,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u20 Z2670 20),(R Z6149 u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z343 7),Z3883,Z7576,(R u7 Z343 7)⟩,⟨Z1049,(R Z4929 u109 109),Z1049,Z1049⟩,⟨Z2083,(R (R Z5489 u27 27) u91 91),Z2083,Z2083⟩,⟨Z2917,Z6444,Z2917,Z2917⟩⟩,⟨⟨(R Z543 u91 91),Z4291,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1235,Z5037,Z1235,Z1235⟩,⟨Z2269,(R Z5753 u109 109),Z2269,Z2269⟩,⟨(R u62 Z3191 62),Z6760,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z669,Z4579,Z669,Z669⟩,⟨(R u96 Z1652 96),(R Z5285 u109 109),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2455,Z5841,Z2455,Z2455⟩,⟨Z3447,Z6934,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z7024,(R u1 Z18 1)⟩,⟨(R u7 Z713 7),Z4651,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z5310,Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R Z5934 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z263,Z3780,Z7290,Z263⟩,⟨Z910,(R Z4818 u109 109),Z910,Z910⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5412 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2729,Z6244,Z2729,Z2729⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4062 u27 27) u91 91),(R Z7687 u55 55),(R u65 Z427 65)⟩,⟨Z1101,(R (R Z4956 u27 27) u91 91),Z1101,Z1101⟩,⟨Z2171,(R Z5551 u109 109),Z2171,Z2171⟩,⟨(R u121 Z2954 121),Z6572,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4336 u27 27) u91 91),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1322,Z5201,Z1322,Z1322⟩,⟨Z2291,Z5777,Z2291,Z2291⟩,⟨(R u126 Z3302 126),Z6816,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7075,(R u65 Z34 65)⟩,⟨(R u71 Z749 71),(R Z4696 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1754 100),Z5333,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2596,(R Z6028 u55 55),Z2596,Z2596⟩⟩,⟨⟨Z298,Z3828,(R Z7394 u55 55),Z298⟩,⟨(R u20 Z971 20),Z4869,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1959,(R (R Z5457 u27 27) u91 91),Z1959,Z1959⟩,⟨(R u62 Z2790 62),Z6300,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z472,(R Z4221 u109 109),(R Z7841 u55 55),Z472⟩,⟨Z1129,Z4976,Z1129,Z1129⟩,⟨Z2220,(R Z5709 u109 109),Z2220,Z2220⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6652 u55 55),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z597 u92 92),(R (R (R Z4356 u27 27) u91 91) u117 117),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1461,Z5225,Z1461,Z1461⟩,⟨(R u62 Z2360 62),Z5799,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3335,Z6881,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R Z7144 u55 55),(R u65 Z67 65)⟩,⟨Z799,Z4748,Z799,Z799⟩,⟨(R u100 Z1797 100),(R Z5374 u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2645,(R Z6100 u55 55),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z329 71),Z3866,(R Z7500 u55 55),(R u71 Z329 71)⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z4890 u117 117),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u71 Z2016 71),(R (R Z5475 u27 27) u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6384 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z490,(R (R Z4256 u27 27) u91 91),Z490,Z490⟩,⟨(R u71 Z1175 71),Z5019,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,Z5735,Z2245,Z2245⟩,⟨(R u28 Z3080 28),(R Z6708 u55 55),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z647 u109 109),Z4532,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u62 Z1519 62),(R Z5269 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2407 63),(R (R Z5824 u109 109) u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3412,Z6899,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3737,Z7198,(R Z163 u36 36)⟩,⟨(R u65 Z851 65),Z4793,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5392 u109 109),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2677,Z6172,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3914 u27 27) u91 91),Z7584,(R u71 Z363 71)⟩,⟨(R Z1072 u117 117),Z4934,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2100 57),(R (R Z5494 u27 27) u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2928 u104 104),Z6464,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z547,(R Z4299 u117 117),Z547,Z547⟩,⟨(R u57 Z1253 57),Z5042,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u100 Z2273 100),Z5758,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3195 126),Z6780,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z678,Z4594,Z678,Z678⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5289 u109 109),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2465,(R Z5847 u117 117),Z2465,Z2465⟩,⟨Z3458,Z6953,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R Z7036 u55 55),(R u65 Z22 65)⟩,⟨(R u7 Z720 7),(R Z4658 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1734 u36 36),(R (R Z5318 u27 27) u91 91),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2541 121),Z5968,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z268,Z3787,Z7294,Z268⟩,⟨(R Z914 u84 84),Z4852,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1928,(R (R Z5421 u27 27) u91 91),Z1928,Z1928⟩,⟨(R (R Z2743 u55 55) u61 61),Z6260,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩⟩,⟨⟨Z436,Z4086,(R Z7809 u104 104),Z436⟩,⟨Z1108,(R (R Z4960 u27 27) u91 91),Z1108,Z1108⟩,⟨Z2185,(R Z5561 u109 109),Z2185,Z2185⟩,⟨(R u121 Z2958 121),Z6588,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z576,(R (R Z4342 u27 27) u91 91),Z576,Z576⟩,⟨(R (R Z1340 u92 92) u94 94),Z5206,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2310,(R Z5783 u117 117),Z2310,Z2310⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6836,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R Z7081 u55 55),(R u1 Z38 1)⟩,⟨Z771,(R Z4712 u117 117),Z771,Z771⟩,⟨Z1758,Z5337,Z1758,Z1758⟩,⟨Z2605,Z6044,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z311 7),Z3833,Z7428,(R u7 Z311 7)⟩,⟨(R u28 (R u20 Z975 20) 28),Z4873,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R Z1972 u104 104),(R (R Z5461 u27 27) u91 91),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2813 126),Z6324,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z478,Z4227,(R (R Z7847 u55 55) u104 104),Z478⟩,⟨(R u7 Z1141 7),(R Z5004 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2230,(R Z5713 u117 117),Z2230,Z2230⟩,⟨Z3018,Z6668,Z3018,Z3018⟩⟩,⟨⟨Z606,(R (R Z4361 u27 27) u91 91),Z606,Z606⟩,⟨(R Z1471 u61 61),Z5230,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 Z2367 62),Z5804,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3353,Z6886,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7160,(R u65 Z71 65)⟩,⟨(R u96 Z803 96),Z4773,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1817,(R Z5378 u117 117),Z1817,Z1817⟩,⟨Z2661,Z6116,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z333 71),Z3875,Z7520,(R u71 Z333 71)⟩,⟨Z1023,(R Z4898 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R (R Z5479 u27 27) u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2899 u55 55) u64 64),Z6404,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),Z4275,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1206 u32 32),Z5027,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2252,Z5740,Z2252,Z2252⟩,⟨Z3114,Z6733,Z3114,Z3114⟩⟩,⟨⟨Z652,Z4543,Z652,Z652⟩,⟨(R u63 Z1569 63),(R Z5273 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2434,(R Z5829 u109 109),Z2434,Z2434⟩,⟨Z3424,Z6918,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z194,Z3752,Z7223,Z194⟩,⟨Z864,Z4797,Z864,Z864⟩,⟨Z1871,Z5397,Z1871,Z1871⟩,⟨(R Z2687 u36 36),Z6188,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z3990 u27 27) u91 91),Z7615,(R Z386 u104 104)⟩,⟨Z1076,Z4941,Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R (R (R Z5499 u27 27) u91 91) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2936 57),Z6480,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z551,Z4308,Z551,Z551⟩,⟨(R u121 Z1271 121),(R Z5047 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2277 100),(R Z5763 u109 109),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 Z3201 126),(R Z6792 u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z683,(R Z4622 u109 109),Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z5294 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2478 u64 64),Z5855,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3472,Z6960,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3522,Z6976,(R u1 Z11 1)⟩,⟨(R Z701 u94 94),(R (R Z4634 u109 109) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1695 65),Z5300,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u104 104),(R Z5864 u117 117),(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3759,(R Z7277 u55 55),(R u71 (R u65 Z221 65) 71)⟩,⟨Z882,(R (R (R Z4805 u27 27) u91 91) u109 109),Z882,Z882⟩,⟨Z1895,Z5403,Z1895,Z1895⟩,⟨(R u100 Z2698 100),(R Z6216 u104 104),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u1 Z404 1),Z4030,(R Z7631 u55 55),(R u1 Z404 1)⟩,⟨Z1082,Z4946,Z1082,Z1082⟩,⟨Z2145,(R (R Z5506 u27 27) u91 91),Z2145,Z2145⟩,⟨(R u57 Z2947 57),Z6500,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4328 u27 27) u91 91),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1290 28),Z5054,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 Z2282 100),Z5769,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6804,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,Z7054,(R u65 Z27 65)⟩,⟨(R u71 Z736 71),Z4667,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,(R (R (R Z5323 u27 27) u91 91) u117 117),Z1743,Z1743⟩,⟨Z2563,Z5996,Z2563,Z2563⟩⟩,⟨⟨Z289,Z3805,Z7328,Z289⟩,⟨(R Z943 u27 27),Z4861,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1937,(R (R Z5426 u27 27) u91 91),Z1937,Z1937⟩,⟨(R u62 Z2777 62),(R Z6276 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z459,Z4192,(R (R Z7826 u55 55) u104 104),Z459⟩,⟨Z1118,Z4968,Z1118,Z1118⟩,⟨Z2190,Z5569,Z2190,Z2190⟩,⟨(R u121 Z2963 121),Z6620,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z585,(R (R Z4348 u27 27) u91 91),Z585,Z585⟩,⟨Z1447,(R (R (R Z5214 u27 27) u91 91) u109 109),Z1447,Z1447⟩,⟨(R Z2320 u61 61),(R Z5791 u109 109),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3321,Z6865,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R Z7090 u104 104),(R u1 Z44 1)⟩,⟨(R u96 Z787 96),(R (R Z4736 u27 27) u91 91),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1788 u36 36),Z5366,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2612,Z6068,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z321 71),Z3854,Z7476,(R u71 Z321 71)⟩,⟨(R u20 Z980 20),(R Z4880 u109 109),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1977,(R (R Z5467 u27 27) u91 91),Z1977,Z1977⟩,⟨Z2857,(R Z6348 u55 55),Z2857,Z2857⟩⟩,⟨⟨Z483,Z4243,(R Z7852 u55 55),Z483⟩,⟨(R u71 Z1163 71),Z5010,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2237,(R Z5721 u117 117),Z2237,Z2237⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6685 u55 55) u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z623,(R Z4390 u109 109),Z623,Z623⟩,⟨(R Z1496 u94 94),Z5259,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2391 126),(R Z5811 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3380,Z6892,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3716,Z7167,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),Z4781,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1854 100),Z5384,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2666,Z6140,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z339 7),Z3880,(R Z7558 u104 104),(R u7 Z339 7)⟩,⟨Z1038,Z4923,Z1038,Z1038⟩,⟨(R Z2053 u36 36),(R (R (R Z5485 u27 27) u91 91) u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2908,(R Z6432 u104 104),Z2908,Z2908⟩⟩,⟨⟨Z526,Z4286,Z526,Z526⟩,⟨Z1224,(R Z5033 u109 109),Z1224,Z1224⟩,⟨(R Z2264 u36 36),(R Z5747 u117 117),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R Z3123 u92 92),Z6749,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z658,Z4562,Z658,Z658⟩,⟨(R u96 Z1640 96),Z5279,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2452 u127 127),Z5838,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3443,(R Z6931 u55 55),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3533,Z6986,(R u1 Z15 1)⟩,⟨Z705,(R Z4642 u109 109),Z705,Z705⟩,⟨(R u65 Z1703 65),Z5305,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u104 104),Z5890,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨Z247,Z3775,Z7287,Z247⟩,⟨Z907,(R (R (R Z4809 u27 27) u91 91) u117 117),Z907,Z907⟩,⟨(R Z1920 u117 117),(R Z5408 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u100 Z2706 100),(R Z6232 u55 55),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u65 Z421 65),Z4055,Z7674,(R u65 Z421 65)⟩,⟨Z1093,Z4950,Z1093,Z1093⟩,⟨Z2159,(R Z5547 u117 117),Z2159,Z2159⟩,⟨(R u121 Z2951 121),Z6524,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z561,(R (R Z4332 u27 27) u91 91),Z561,Z561⟩,⟨(R u28 Z1302 28),Z5198,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2286 100),Z5774,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6813 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3610,(R Z7067 u55 55),(R u65 Z31 65)⟩,⟨(R u71 Z745 71),Z4683,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1750 100),Z5330,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2584,Z6016,Z2584,Z2584⟩⟩,⟨⟨Z295,Z3823,(R Z7342 u55 55),Z295⟩,⟨(R (R Z967 u84 84) u91 91),Z4865,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1950,(R (R Z5454 u27 27) u91 91),Z1950,Z1950⟩,⟨(R u62 Z2786 62),Z6288,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z467,Z4212,(R Z7834 u104 104),Z467⟩,⟨(R Z1126 u94 94),Z4972,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2207,(R Z5582 u117 117),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6640,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z594,(R (R (R Z4353 u27 27) u91 91) u117 117),Z594,Z594⟩,⟨Z1453,(R (R (R Z5218 u27 27) u91 91) u117 117),Z1453,Z1453⟩,⟨(R u62 Z2354 62),Z5796,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3326,(R Z6875 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,Z7096,(R u65 Z64 65)⟩,⟨(R u96 Z796 96),Z4745,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1793 100),Z5370,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2635 u55 55),(R Z6081 u104 104),(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u71 Z326 71),Z3861,Z7495,(R u71 Z326 71)⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z4885 u117 117),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u7 Z1990 7),(R (R Z5471 u27 27) u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2874 u117 117),Z6368,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z487,Z4248,Z487,Z487⟩,⟨(R u71 Z1171 71),Z5016,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2241,(R Z5729 u109 109),Z2241,Z2241⟩,⟨(R u121 Z3058 121),Z6704,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z628,(R Z4524 u109 109),Z628,Z628⟩,⟨(R u62 Z1509 62),(R Z5264 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,(R (R Z5819 u109 109) u117 117),Z2401,Z2401⟩,⟨Z3386,(R Z6896 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3732,Z7173,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z845 65),Z4790,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1864 100),Z5388,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2671,(R Z6152 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z344 7),Z3884,Z7580,(R u7 Z344 7)⟩,⟨Z1051,Z4931,Z1051,Z1051⟩,⟨(R u57 Z2086 57),(R (R (R Z5490 u27 27) u91 91) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2925 u104 104),(R Z6448 u55 55),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R Z544 u91 91),Z4292,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u57 Z1242 57),(R Z5038 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2270 100),Z5754,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u62 Z3192 62),Z6761,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z675,Z4582,Z675,Z675⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5286 u109 109),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2459,(R Z5843 u117 117),Z2459,Z2459⟩,⟨Z3451,Z6939,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,Z7025,(R u65 Z19 65)⟩,⟨(R u7 Z714 7),Z4652,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,(R (R Z5313 u27 27) u91 91),Z1720,Z1720⟩,⟨(R u57 Z2512 57),Z5956,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z264,Z3782,(R Z7291 u55 55),Z264⟩,⟨(R Z911 u84 84),Z4849,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1924,(R Z5413 u117 117),Z1924,Z1924⟩,⟨Z2738,Z6245,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4063 u27 27) u91 91),(R Z7717 u55 55),(R u65 Z428 65)⟩,⟨Z1102,(R (R Z4957 u27 27) u91 91),Z1102,Z1102⟩,⟨Z2177,Z5553,Z2177,Z2177⟩,⟨(R u121 Z2955 121),Z6576,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z566 28),(R (R (R Z4338 u27 27) u91 91) u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5202,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2297,(R Z5779 u117 117),Z2297,Z2297⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z6817 u55 55),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R Z7077 u104 104),Z35⟩,⟨(R u71 Z751 71),Z4700,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,Z5334,Z1755,Z1755⟩,⟨Z2598,Z6032,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z304 7),Z3829,(R Z7397 u55 55),(R u7 Z304 7)⟩,⟨(R u28 (R u20 Z972 20) 28),Z4870,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1960,(R (R Z5458 u27 27) u91 91),Z1960,Z1960⟩,⟨(R u62 Z2792 62),Z6304,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z473,(R Z4223 u109 109),(R Z7842 u55 55),Z473⟩,⟨(R u7 Z1132 7),Z4977,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2222,Z5710,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6656 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4358 u27 27) u91 91),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1464,Z5226,Z1464,Z1464⟩,⟨(R u62 Z2362 62),Z5800,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3337,(R Z6883 u55 55),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3692,Z7146,(R u65 Z68 65)⟩,⟨(R u96 Z800 96),Z4749,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1799 100),Z5375,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2646,Z6104,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z330 71),Z3868,Z7506,(R u71 Z330 71)⟩,⟨(R u28 (R u20 Z988 20) 28),Z4891,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u71 Z2018 71),(R (R Z5476 u27 27) u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z6392,Z2878,Z2878⟩⟩,⟨⟨Z491,Z4270,Z491,Z491⟩,⟨Z1182,(R Z5021 u109 109),Z1182,Z1182⟩,⟨Z2246,Z5736,Z2246,Z2246⟩,⟨(R u28 Z3091 28),(R Z6712 u55 55),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z649 u109 109),Z4536,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u62 Z1520 62),Z5270,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2413 63),(R Z5825 u109 109),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3413,(R Z6900 u55 55),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3738,Z7199,(R u100 Z182 100)⟩,⟨(R u65 Z853 65),Z4794,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1868 100),(R (R Z5393 u109 109) u117 117),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u20 Z2679 20),Z6176,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z365 71),Z3983,Z7585,(R u71 Z365 71)⟩,⟨(R Z1073 u117 117),Z4935,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2102 57),(R (R (R Z5495 u27 27) u91 91) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2929 u104 104),Z6468,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z548,(R Z4300 u117 117),Z548,Z548⟩,⟨(R u57 Z1254 57),(R Z5043 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2274,Z5759,Z2274,Z2274⟩,⟨(R u126 Z3197 126),Z6789,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z679,(R Z4606 u117 117),Z679,Z679⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z5290 u109 109),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2472,(R Z5848 u117 117),Z2472,Z2472⟩,⟨Z3469,Z6955,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z7038,(R u65 Z23 65)⟩,⟨(R u7 Z722 7),(R Z4659 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1735 u36 36),(R (R (R Z5319 u27 27) u91 91) u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2542 121),Z5972,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z269,Z3789,Z7300,Z269⟩,⟨Z915,Z4856,Z915,Z915⟩,⟨Z1930,(R (R Z5422 u27 27) u91 91),Z1930,Z1930⟩,⟨(R Z2744 u61 61),Z6264,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z440,Z4099,Z7812,Z440⟩,⟨Z1109,(R (R Z4961 u27 27) u91 91),Z1109,Z1109⟩,⟨Z2186,(R (R Z5562 u109 109) u117 117),Z2186,Z2186⟩,⟨(R u121 Z2959 121),Z6592,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z577,(R (R Z4343 u27 27) u91 91),Z577,Z577⟩,⟨(R u28 (R u20 Z1408 20) 28),(R (R Z5208 u27 27) u91 91),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2313,(R Z5784 u117 117),Z2313,Z2313⟩,⟨Z3317,Z6837,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,Z7084,(R u1 Z39 1)⟩,⟨Z773,(R Z4713 u117 117),Z773,Z773⟩,⟨Z1763,Z5338,Z1763,Z1763⟩,⟨Z2607,Z6048,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z317 7),Z3835,(R Z7463 u104 104),(R u7 Z317 7)⟩,⟨(R u20 Z976 20),Z4874,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1973 u104 104),(R (R Z5462 u27 27) u91 91),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2815 126),Z6328,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z479,Z4228,(R (R Z7848 u55 55) u104 104),Z479⟩,⟨(R u7 Z1143 7),Z5005,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2232,Z5715,Z2232,Z2232⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6672 u55 55),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z609,(R (R Z4362 u27 27) u91 91),Z609,Z609⟩,⟨(R Z1472 u61 61),(R Z5231 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2368 62),Z5805,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3355,Z6887,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z7161,Z87⟩,⟨(R u96 Z804 96),Z4775,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1847 100),Z5379,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2662,Z6120,Z2662,Z2662⟩⟩,⟨⟨Z334,Z3876,(R Z7521 u55 55),Z334⟩,⟨Z1025,(R Z4899 u117 117),Z1025,Z1025⟩,⟨(R u71 Z2023 71),(R (R (R Z5481 u27 27) u91 91) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2900 u55 55) u64 64),Z6408,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨Z515,Z4276,Z515,Z515⟩,⟨(R u96 Z1210 96),(R Z5029 u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2254,Z5741,Z2254,Z2254⟩,⟨Z3118,Z6734,Z3118,Z3118⟩⟩,⟨⟨Z653,Z4544,Z653,Z653⟩,⟨(R (R Z1574 u27 27) u32 32),Z5274,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5830 u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3425,Z6919,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3753,Z7224,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z868 20),(R (R Z4799 u27 27) u91 91),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1879,Z5398,Z1879,Z1879⟩,⟨Z2693,Z6192,Z2693,Z2693⟩⟩,⟨⟨Z387,(R (R Z3991 u27 27) u91 91),(R Z7622 u55 55),Z387⟩,⟨Z1077,Z4942,Z1077,Z1077⟩,⟨(R u121 Z2123 121),(R (R Z5500 u27 27) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2939 57),Z6484,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4313 u27 27) u91 91),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1279 121),Z5048,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2278,(R (R Z5764 u109 109) u117 117),Z2278,Z2278⟩,⟨(R u126 Z3202 126),Z6793,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z685,(R Z4623 u109 109),Z685,Z685⟩,⟨(R u1 Z1677 1),Z5295,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2480 u64 64),(R Z5857 u117 117),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3501,Z6965,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41664 ok41664)
