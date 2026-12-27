import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s35002 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 90117) (lf 90117)) (node (lf 106113677861009) (lf 1035953265466703912) (lf 106113677861009) (lf 106113677861009)) (node (lf 11953940559313576148996) (lf 1103503965234642976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13208400242012121219110) (lf 8191075026037589147668) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 110511187370117) (lf 1026904286984699928) (lf 110511187370117) (lf 110511187370117)) (node (lf 1333088032240467976) (lf 126456051843126) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1679437) (lf 6124949611188743929864) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 747680004737122326) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 13690830855) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 9150620998433449492552) (lf 12282388643) (lf 12282388643)) (node (lf 14966907031) (lf 7969741112153366380552) (lf 14966907031) (lf 14966907031)) (node (lf 3449251) (lf 891800691847594016) (lf 3449251) (lf 3449251))) (node (node (lf 119307817394325) (lf 8633977029991542095896) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953559213) (lf 1103463281693196296) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701855) (lf 7453178237092054122508) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375413) (lf 7969885243834116915238) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 7527172396562072010796) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 1103490771497566246) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876169) (lf 8191102047635353419796) (lf 1876169) (lf 1876169))) (node (node (lf 1155085) (lf 125353386082344) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 9150639002936354357302) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 7010429355525432049672) (lf 121509793800333) (lf 121509793800333)) (node (lf 2040055) (lf 7231979443291280621590) (lf 2040055) (lf 2040055))) (node (node (lf 1220629) (lf 15704580202) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 8634103159368411021388) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900407449987383320) (lf 909828288926007304) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244303) (lf 747687701318516772) (lf 3244303) (lf 3244303))) (node (node (lf 10404368998033136959498) (lf 8634085116382599184408) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200686117047) (lf 1103463281961631756) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587295) (lf 7453223273088327909388) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 118759604551728) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 6778298373) (lf 126455380754476) (lf 6778298373) (lf 6778298373)) (node (lf 14564270279) (lf 134704670638128) (lf 14564270279) (lf 14564270279)) (node (lf 129207784521898) (lf 999900282278887444) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 385035) (lf 1026915279751708683) (lf 385035) (lf 385035)) (node (lf 846771849111306380) (lf 136352327729216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695949) (lf 5903651732698609958920) (lf 1695949) (lf 1695949)) (node (lf 1040507) (lf 7969714100451206758426) (lf 1040507) (lf 1040507))) (node (node (lf 10268893331) (lf 1117018061242564708) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925158) (lf 126459138850916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 5534689831825006821388) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375389) (lf 882806693040783396) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 1144008871808172072) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 1103469879568367636) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101272225) (lf 882806691430170636) (lf 15101272225) (lf 15101272225)) (node (lf 3342663) (lf 108864000081990) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 83571943604235) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 105565330604086) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 134703328641092) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007735) (lf 7231817313704694988822) (lf 1007735) (lf 1007735))) (node (node (lf 1695903) (lf 12885426187) (lf 1695903) (lf 1695903)) (node (lf 104465350082726) (lf 9372062987713613070400) (lf 104465350082726) (lf 104465350082726)) (node (lf 1728659) (lf 720650714552205320) (lf 1728659) (lf 1728659)) (node (lf 14093884496544365527102) (lf 7010501426313609642016) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 48930482233365) (lf 8043555118842196099096) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819341483) (lf 9371972930014716657754) (lf 12819341483) (lf 12819341483)) (node (lf 990912328639266970) (lf 6051207673089068548108) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408169) (lf 882796790993518630) (lf 3408169) (lf 3408169))) (node (node (lf 12819095707) (lf 1053954470104891432) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 1103490770423824406) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 675621315348185108) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 8191264204709729747014) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3359079) (lf 155659) (lf 155659)) (node (lf 1008894837821472912) (lf 7527091331768779194412) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026932878649893058) (lf 134702523777060) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781959) (lf 828752501322055700) (lf 16577781959) (lf 16577781959))) (node (node (lf 900799099506311300) (lf 94560953106443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 8265123229802647207990) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249052438445024641036) (lf 7231754255613330292744) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1108019663920054450) (lf 7969741119849947774998) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812127763) (lf 1008918475777507404) (lf 1812127763) (lf 1812127763)) (node (lf 3422855189) (lf 119860458373196) (lf 3422855189) (lf 3422855189)) (node (lf 999917878626533526) (lf 7305676339897124077576) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3178761) (lf 972878685319921696) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349897) (lf 123155503644696) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956087) (lf 1103472077786349576) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321435) (lf 6125039685380314759180) (lf 15101321435) (lf 15101321435)) (node (lf 3506485) (lf 909818391576526886) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 8412616112101741101100) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 1103503965637296166) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 7231889370199221420052) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 136348502523944) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416805) (lf 109964048269376) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989323) (lf 7969660047360073564168) (lf 6375989323) (lf 6375989323)) (node (lf 17114783927) (lf 7969876227838769135638) (lf 17114783927) (lf 17114783927))) (node (node (lf 83572884127876) (lf 17046757502) (lf 83572884127876) (lf 83572884127876)) (node (lf 101717107957911) (lf 9150639015030982262860) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885001) (lf 7453340364479616499720) (lf 16711885001) (lf 16711885001)) (node (lf 3162391) (lf 7453232293481722200100) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 9371981900930087698456) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819292319) (lf 1103469879031496716) (lf 12819292319) (lf 12819292319)) (node (lf 53332690018337) (lf 747674507178983436) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506497) (lf 972885277557686320) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 125355869642914) (lf 8265123224305089069100) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125705) (lf 134703329247300) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693645) (lf 7453367392674450538516) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723245044590002182) (lf 864791188308672523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 8486484164185122619456) (lf 3288719399) (lf 3288719399)) (node (lf 13758963857) (lf 7453178234893030866952) (lf 13758963857) (lf 13758963857)) (node (lf 1007709) (lf 7305649328194964455450) (lf 1007709) (lf 1007709))) (node (node (lf 100615985488019) (lf 1117021359777448042) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 128658296356966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350227) (lf 6124985642184786214924) (lf 122610379350227) (lf 122610379350227)) (node (lf 3490077) (lf 101166076510244) (lf 3490077) (lf 3490077))) (node (node (lf 6375612447) (lf 1053942375476805672) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171361) (lf 134702523645972) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181475939) (lf 7453376395475658784780) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 7305793463174249873470) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 136348502523915) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 8633941017687197483062) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 134703462858822) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007715) (lf 6125039690877872898070) (lf 1007715) (lf 1007715))) (node (node (lf 1140957193) (lf 1035933476472012864) (lf 1140957193) (lf 1140957193)) (node (lf 35737416572945) (lf 8633995070778330677320) (lf 35737416572945) (lf 35737416572945)) (node (lf 14564352199) (lf 828752500516749320) (lf 14564352199) (lf 14564352199)) (node (lf 17114579134) (lf 7969732118148251156512) (lf 17114579134) (lf 17114579134))) (node (node (lf 88520954929301) (lf 8633895965198249279512) (lf 88520954929301) (lf 88520954929301)) (node (lf 12684976283) (lf 9372063002007264231514) (lf 12684976283) (lf 12684976283)) (node (lf 6241869901) (lf 7231799293808627335180) (lf 6241869901) (lf 6241869901)) (node (lf 3162411) (lf 855785095410728998) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 15301640232) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 1103469879971020826) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 7231817312605183361044) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211615) (lf 999907976310145094) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548883) (lf 3539303) (lf 548883) (lf 548883)) (node (lf 1008911880453030032) (lf 8486322023603420708908) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1026932878448541828) (lf 1103492970386636836) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 738671710131486740) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 106507) (lf 105562176487464) (lf 106507) (lf 106507)) (node (lf 11611234467) (lf 9150566945342316298294) (lf 11611234467) (lf 11611234467)) (node (lf 13758980293) (lf 630578722004631560) (lf 13758980293) (lf 13758980293)) (node (lf 8523817079) (lf 882787994900496406) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 15033491552) (lf 12013707411) (lf 12013707411)) (node (lf 20669825044) (lf 128656551526476) (lf 20669825044) (lf 20669825044)) (node (lf 1108007568218308758) (lf 882780298319101960) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293449) (lf 7453367399271520305184) (lf 3293449) (lf 3293449))) (node (node (lf 6789122479188201341064) (lf 136349643374616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11732696719620923834398) (lf 134702523547656) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101321375) (lf 7305631306099873546252) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 972870983906361386) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 8043699245025388494892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 1103489672254357546) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609002) (lf 909808493555744788) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 918813498284261508) (lf 819749693805658123) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11068532857727317475340) (lf 112163071557696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449862223) (lf 5903633718300100444168) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 8191327228716233981974) (lf 2039929) (lf 2039929))) (node (node (lf 10201768068) (lf 1144034160575987723) (lf 10201768068) (lf 10201768068)) (node (lf 135802102669479) (lf 128657491050586) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930329) (lf 7453367386077380771848) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293463) (lf 7453250307880231714852) (lf 3293463) (lf 3293463))) (node (node (lf 2214764557) (lf 918828887084204072) (lf 2214764557) (lf 2214764557)) (node (lf 140200551833775) (lf 134699570036748) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457315872) (lf 7453232280287582666764) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195205) (lf 108859033698352) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 9150566939844758159404) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 134705074077790) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 7453376399873705295892) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433745) (lf 1026920777309929483) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 8634085138372831739968) (lf 4228243499) (lf 4228243499)) (node (lf 1646737) (lf 720650710391455752) (lf 1646737) (lf 1646737)) (node (lf 2007229) (lf 891797393312710682) (lf 2007229) (lf 2007229))) (node (node (lf 1253401) (lf 864774695634141208) (lf 1253401) (lf 1253401)) (node (lf 136902151184537) (lf 139653681234026) (lf 136902151184537) (lf 136902151184537)) (node (lf 121510733373595) (lf 7010429357724455305228) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277089) (lf 7969876235535350530084) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 1026926274868150312) (lf 4228112407) (lf 4228112407)) (node (lf 106115490054304) (lf 1103490770289606676) (lf 106115490054304) (lf 106115490054304)) (node (lf 15369789635) (lf 6124994653782087483412) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 8191246185913173721150) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1630343) (lf 819738704125280280) (lf 1630343) (lf 1630343)) (node (lf 1035927981061849222) (lf 112162400469046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314784459) (lf 1103503968992739416) (lf 129207314784459) (lf 129207314784459)) (node (lf 679987) (lf 7231844335302459260950) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 13422878792) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 125357748158536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967054487) (lf 7969732104954111623176) (lf 14967054487) (lf 14967054487)) (node (lf 3195139) (lf 7231871362397781671968) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929289) (lf 8412580072309605793816) (lf 88520954929289) (lf 88520954929289)) (node (lf 12013887643) (lf 9150639028225121796196) (lf 12013887643) (lf 12013887643)) (node (lf 761933) (lf 8191029985643268849676) (lf 761933) (lf 761933)) (node (lf 3326251) (lf 972878685722574886) (lf 3326251) (lf 3326251))) (node (node (lf 6509830169) (lf 17046683688) (lf 6509830169) (lf 6509830169)) (node (lf 15235375299) (lf 1103472079396962336) (lf 15235375299) (lf 15235375299)) (node (lf 15369789605) (lf 6051252713483388846100) (lf 15369789605) (lf 15369789605)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 3422855203) (lf 7379562415175108132908) (lf 3422855203) (lf 3422855203)) (node (lf 12027628456416746422278) (lf 134701314867238) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040039) (lf 7231871355800711905300) (lf 2040039) (lf 2040039))) (node (node (lf 1155211) (lf 1105960) (lf 1155211) (lf 1155211)) (node (lf 15772016811) (lf 8634103147273783115830) (lf 15772016811) (lf 15772016811)) (node (lf 121509793849485) (lf 6051198663690790535176) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800631) (lf 891813891356016662) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 15301640203) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161703) (lf 8412697194487219961932) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769369) (lf 74774173057032) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 7453376406470775062560) (lf 3244301) (lf 3244301))) (node (node (lf 7969822190145161576584) (lf 8486484142194890063896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953575583) (lf 1103492968507588616) (lf 12953575583) (lf 12953575583)) (node (lf 17114587355) (lf 6272631652368769122316) (lf 17114587355) (lf 17114587355)) (node (lf 3244351) (lf 891806192090267690) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 3020234789) (lf 9371864818334892130348) (lf 3020234789) (lf 3020234789)) (node (lf 1477229061188648968) (lf 134702925594672) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 15772434634) (lf 882806691967041556) (lf 15772434634) (lf 15772434634))) (node (node (lf 139275) (lf 11543085063) (lf 139275) (lf 139275)) (node (lf 103915460010125) (lf 123158187999296) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 828744803935240200) (lf 13893198023) (lf 13893198023)) (node (lf 25233924184) (lf 828750302701420570) (lf 25233924184) (lf 25233924184))) (node (node (lf 10256524826167014998022) (lf 1053965465221333003) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642742935) (lf 126458870415456) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398278219) (lf 7969885227341442498568) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490073) (lf 891802890870849572) (lf 3490073) (lf 3490073))) (node (node (lf 1279072873855795220) (lf 1026915279751708712) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 35738356162593) (lf 1103492968776024076) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321433) (lf 101164465389580) (lf 15101321433) (lf 15101321433)) (node (lf 3211591) (lf 107764488454212) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 8634103141776224976940) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270217) (lf 1103490773510832196) (lf 14564270217) (lf 14564270217)) (node (lf 13503584176538450182190) (lf 8191264177221939052564) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1302663) (lf 900825487650652224) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 9371972915721065496640) (lf 7449600047) (lf 7449600047)) (node (lf 6107586579) (lf 7305631303900850290696) (lf 6107586579) (lf 6107586579)) (node (lf 69826438225983) (lf 6125057710773940551712) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768329) (lf 1026904284635398168) (lf 18143619768329) (lf 18143619768329)) (node (lf 136351858475160) (lf 9150593986731289870426) (lf 136351858475160) (lf 136351858475160)) (node (lf 120410684874907) (lf 7969660049559096819724) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 8191246171619522560036) (lf 3260711) (lf 3260711))) (node (node (lf 10805829783) (lf 1053952271081603112) (lf 10805829783) (lf 10805829783)) (node (lf 5570601027) (lf 1103473178237517846) (lf 5570601027) (lf 5570601027)) (node (lf 15504007331) (lf 7305586274501646270484) (lf 15504007331) (lf 15504007331)) (node (lf 3342675) (lf 8191246189211708604484) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79790579942186610048679940) (lf 10201653272) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 9150503894947532996662) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634004080183119200394) (lf 5534653800828964536328) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007251) (lf 738672805482364950) (lf 2007251) (lf 2007251))) (node (node (lf 1187981) (lf 1026930675263766600) (lf 1187981) (lf 1187981)) (node (lf 417827) (lf 139651399532616) (lf 417827) (lf 417827)) (node (lf 14967005383) (lf 7010510420318724866056) (lf 14967005383) (lf 14967005383)) (node (lf 3293443) (lf 7305676353091263610912) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507017) (lf 9371810764144247308312) (lf 119307280507017) (lf 119307280507017)) (node (lf 103366039781530) (lf 9372063010803357253738) (lf 103366039781530) (lf 103366039781530)) (node (lf 123160135155916) (lf 6272586616372495335436) (lf 123160135155916) (lf 123160135155916)) (node (lf 3178801) (lf 7453367402570055188518) (lf 3178801) (lf 3178801))) (node (node (lf 87046201075363972919787536) (lf 1117012562409111592) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530505183301) (lf 1103489671583268896) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365639) (lf 7231844334202947633172) (lf 61029808365639) (lf 61029808365639)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 123708011454617) (lf 1144039658134208552) (lf 123708011454617) (lf 123708011454617)) (node (lf 11953940561512599404548) (lf 134700912721952) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13208400238163494748198) (lf 720657311621971988) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 110511187435657) (lf 1035911486239457304) (lf 110511187435657) (lf 110511187435657)) (node (lf 1333091880732491784) (lf 128655075131446) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 42336231399437) (lf 6272523563778688778248) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 828753600967917590) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 13691314252) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 9371981927318366765128) (lf 12282388627) (lf 12282388627)) (node (lf 16577716375) (lf 747672312316477448) (lf 16577716375) (lf 16577716375)) (node (lf 3514795) (lf 909815090625511456) (lf 3514795) (lf 3514795))) (node (node (lf 101715094446217) (lf 112160387203096) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 1103464381204840456) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 7969687071156861091852) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391797) (lf 8191246172719034187814) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 109962706092076) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 1103492970520854566) (lf 15503794375) (lf 15503794375)) (node (lf 16711983305) (lf 747678909386244116) (lf 16711983305) (lf 16711983305))) (node (node (lf 5167751181) (lf 125351036780555) (lf 5167751181) (lf 5167751181)) (node (lf 26941055131661) (lf 9371999931821271629878) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 7231790284410349322248) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130743) (lf 7305766419586253045782) (lf 16712130743) (lf 16712130743))) (node (node (lf 172051) (lf 15704342539) (lf 172051) (lf 172051)) (node (lf 11437512784544503480342) (lf 9150611993433217990732) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272265) (lf 972878683709308936) (lf 15101272265) (lf 15101272265)) (node (lf 3260687) (lf 828753601907441700) (lf 3260687) (lf 3260687))) (node (node (lf 10671579283) (lf 9150593950447406153752) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117039) (lf 666609718919331852) (lf 140200686117039) (lf 140200686117039)) (node (lf 9371954918371161129118) (lf 7969732107153134878732) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375425) (lf 12348932144) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 128654404042796) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646791) (lf 134705073340464) (lf 1646791) (lf 1646791)) (node (lf 7315742821) (lf 101165002768404) (lf 7315742821) (lf 7315742821))) (node (node (lf 647179) (lf 1116987274916986924) (lf 647179) (lf 647179)) (node (lf 103365704188044) (lf 139650862661696) (lf 103365704188044) (lf 103365704188044)) (node (lf 1695945) (lf 6051225685288554807304) (lf 1695945) (lf 1695945)) (node (lf 1007723) (lf 6125057707475405668378) (lf 1007723) (lf 1007723))) (node (node (lf 100615985504407) (lf 1144039658134208523) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 128658162139236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 5682263784414951669772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391773) (lf 891813892295540772) (lf 3391773) (lf 3391773))) (node (node (lf 2214846491) (lf 12214255656) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 1103472078591655956) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714764448) (lf 891813890684928012) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408201) (lf 972888582535184458) (lf 3408201) (lf 3408201)))) (node (node (node (lf 73735) (lf 9060024331) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 8043645207327418089526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 1103492972668338246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 7305604289999667413014) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 12886040640) (lf 1695919) (lf 1695919)) (node (lf 35737416622121) (lf 112163608428616) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569923) (lf 6125057697579801018376) (lf 14698569923) (lf 14698569923)) (node (lf 17114775774) (lf 7231862355198526914592) (lf 17114775774) (lf 17114775774))) (node (node (lf 48929945329673) (lf 8412490000317058220056) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819341467) (lf 9150621008329054142554) (lf 12819341467) (lf 12819341467)) (node (lf 999919527894007962) (lf 6124994649384040972300) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424553) (lf 891803990382477350) (lf 3424553) (lf 3424553))) (node (node (lf 14966579355) (lf 1117004865827602472) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 1103500666028621846) (lf 13624713411) (lf 13624713411)) (node (lf 59930162274341) (lf 6051225691885624573972) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440987) (lf 909835983762571334) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3408231) (lf 286731) (lf 286731)) (node (lf 1008911880453079192) (lf 100067101294636) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 918844288368394372) (lf 101166076616740) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781927) (lf 7010501419716539875348) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803497552822404) (lf 94567328481320) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10994736874783047434250) (lf 8412697182392592056374) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12249124504285601153036) (lf 7305541231908302716936) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2040053) (lf 828755799991205910) (lf 2040053) (lf 2040053))) (node (node (lf 5570224147) (lf 1053954470104891403) (lf 5570224147) (lf 5570224147)) (node (lf 20669939748) (lf 123158993305676) (lf 20669939748) (lf 20669939748)) (node (lf 1108007568621060246) (lf 7453250292487068925960) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3211529) (lf 999900283084193824) (lf 3211529) (lf 3211529))) (node (node (lf 119307817394313) (lf 125354526933016) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956063) (lf 1103473177297993736) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195727) (lf 720652909414711308) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522869) (lf 972868786359828518) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 15235080355) (lf 8633977040986658373676) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 134701315375142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084363) (lf 101165002260500) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112711552868493) (lf 136347495235595) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416781) (lf 8043681241621995257920) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731147) (lf 8191020976244990836744) (lf 7449731147) (lf 7449731147)) (node (lf 2023655) (lf 882787997719232534) (lf 2023655) (lf 2023655))) (node (node (lf 10201768082) (lf 17046683659) (lf 10201768082) (lf 10201768082)) (node (lf 105015777091751) (lf 123159932829786) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564270233) (lf 7969849198544423469064) (lf 14564270233) (lf 14564270233)) (node (lf 3211543) (lf 7969741127546529169444) (lf 3211543) (lf 3211543))) (node (node (lf 2214813717) (lf 819749693805658152) (lf 2214813717) (lf 2214813717)) (node (lf 17114325175) (lf 1103472078054785036) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 828753600296828940) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522881) (lf 909835981346619440) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 8412697176895033917484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512009) (lf 134703463465030) (lf 13490512009) (lf 13490512009)) (node (lf 7315693613) (lf 7969876226739257507860) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187979) (lf 900819990092513334) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 9150566950839874437184) (lf 4228259887) (lf 4228259887)) (node (lf 1843405) (lf 6051252706886319079432) (lf 1843405) (lf 1843405)) (node (lf 893021) (lf 7453223280784909303834) (lf 893021) (lf 893021))) (node (node (lf 12282159251) (lf 1144042956669141003) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719513) (lf 136354877866086) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610379350219) (lf 6272559594774731063308) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 7305766427282834440228) (lf 3522845) (lf 3522845))) (node (node (lf 2080595991) (lf 1116992771199516712) (lf 2080595991) (lf 2080595991)) (node (lf 106115624304824) (lf 101165002874900) (lf 106115624304824) (lf 106115624304824)) (node (lf 7181492323) (lf 7969885229540465754124) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 7969876249829001691198) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 83571943735320) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 9150449851752004452406) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 1103500669518282826) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007667) (lf 720658406972850198) (lf 1007667) (lf 1007667))) (node (node (lf 2214731789) (lf 1035933476740448320) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 9150503904843137646664) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564352151) (lf 7231862342004387381256) (lf 14564352151) (lf 14564352151)) (node (lf 140204243140798) (lf 738678307201253408) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 84122774184073) (lf 9150404799263056248856) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819259563) (lf 9150621011627589025888) (lf 12819259563) (lf 12819259563)) (node (lf 761947) (lf 7305586270103599759372) (lf 761947) (lf 761947)) (node (lf 3195179) (lf 882806693175001126) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 15435874344) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 134702523695130) (lf 14161600707) (lf 14161600707)) (node (lf 13134568224772871192612) (lf 7305604288900155785236) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3277151) (lf 8191327257303536304202) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 8633895976193365557292) (lf 1335331) (lf 1335331)) (node (lf 1026932878649892996) (lf 1103500666968145956) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1108012517094375590) (lf 6272640663966070390804) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 221195) (lf 105557411561483) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 8412724203990356328502) (lf 129204227498147) (lf 129204227498147)) (node (lf 14832738507) (lf 5534689829625983565832) (lf 14832738507) (lf 14832738507)) (node (lf 8121147495) (lf 891795194289455126) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 15033171979) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 136353133035596) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 891787497708060680) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 7969876233336327274528) (lf 3326217) (lf 3326217))) (node (node (lf 7969714099905612644488) (lf 139648178307096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11732696719070564040734) (lf 1103486371437723656) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862863) (lf 7453205258689818394636) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473719) (lf 882806693443436586) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 8412634126500250615852) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 1103500667370799146) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288167125515646877738) (lf 972858889278455828) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7527046280383705464964) (lf 864785690750451723) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068532859376786243596) (lf 8486421113790339317824) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695947) (lf 6051207670890045292552) (lf 1695947) (lf 1695947)) (node (lf 206716307161176) (lf 972859990266806294) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1237015) (lf 1026943867054456839) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 136354072559706) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454455960) (lf 8191237149027105013768) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3326231) (lf 7969759141945038684196) (lf 3326231) (lf 3326231))) (node (node (lf 6241394709) (lf 11543085096) (lf 6241394709) (lf 6241394709)) (node (lf 140200551833759) (lf 134702523580428) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401323098144) (lf 747674511339733004) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3227973) (lf 909831590682116158) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 8412724198492798189612) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270277) (lf 16443179118) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324303) (lf 7969885233938512265236) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695889) (lf 1116992772206690358) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 9150593972437638709312) (lf 7449468971) (lf 7449468971)) (node (lf 1843345) (lf 828750301493461000) (lf 1843345) (lf 1843345)) (node (lf 1810621) (lf 909828290133966874) (lf 1810621) (lf 1810621))) (node (node (lf 18143619768341) (lf 10200875032) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565532897432) (lf 139654620758136) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610245066955) (lf 7231790286609372577804) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 882795694300626980) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 1116998268757737512) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1103500665894404116) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 6272568606372032331796) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 891817187206545470) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 864774700399067160) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 8043699250522946633782) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314800843) (lf 134704670818392) (lf 129207314800843) (lf 129207314800843)) (node (lf 13651140118577370775602) (lf 7305631311597431685142) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 3288604689) (lf 13422362635) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681310224) (lf 126457259802696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16577667271) (lf 738665113061720072) (lf 16577667271) (lf 16577667271)) (node (lf 3227907) (lf 7305658338692754096160) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349911) (lf 8486367048604578218008) (lf 101715631349911) (lf 101715631349911)) (node (lf 104466222563498) (lf 9371999957110039068772) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101305051) (lf 675616917301673996) (lf 15101305051) (lf 15101305051)) (node (lf 3391789) (lf 999900283486847014) (lf 3391789) (lf 3391789))) (node (node (lf 6509830161) (lf 1008926169741606952) (lf 6509830161) (lf 6509830161)) (node (lf 8338874188302428700867) (lf 1103473178908606496) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369543845) (lf 6125039689778361270292) (lf 15369543845) (lf 15369543845)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 105564659515436) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 134702523793446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892553) (lf 7305658332095684329492) (lf 1892553) (lf 1892553))) (node (node (lf 1269899) (lf 327691) (lf 1269899) (lf 1269899)) (node (lf 15771984035) (lf 9371972910223507357750) (lf 15771984035) (lf 15771984035)) (node (lf 14832738501) (lf 6124985639985762959368) (lf 14832738501) (lf 14832738501)) (node (lf 7986798647) (lf 909828289865531414) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 15301959780) (lf 12013756563) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 8486484170782192386124) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426767385) (lf 855785093397463048) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293453) (lf 7969885240535582031904) (lf 3293453) (lf 3293453))) (node (node (lf 7969822190145161560200) (lf 8634058094784834912280) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114341567) (lf 1103500665089097736) (lf 17114341567) (lf 17114341567)) (node (lf 14967070879) (lf 738667307924226060) (lf 14967070879) (lf 14967070879)) (node (lf 3277119) (lf 107764488110128) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 119858310889516) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 134703328297008) (lf 13490512069) (lf 13490512069)) (node (lf 15772434602) (lf 891813891221798932) (lf 15772434602) (lf 15772434602))) (node (node (lf 253969) (lf 11543830572) (lf 253969) (lf 253969)) (node (lf 103365704237220) (lf 125357211287616) (lf 103365704237220) (lf 103365704237220)) (node (lf 14966972619) (lf 7231799291609604079624) (lf 14966972619) (lf 14966972619)) (node (lf 16712130745) (lf 7231844337501482516506) (lf 16712130745) (lf 16712130745))) (node (node (lf 10256632912558071889926) (lf 1117015861950873696) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802505322663) (lf 128657893703776) (lf 135802505322663) (lf 135802505322663)) (node (lf 51133398212635) (lf 891787500392595464) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522841) (lf 909817289648767012) (lf 3522841) (lf 3522841))) (node (node (lf 1279072873855795212) (lf 1035922479140667432) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 1441187619047604256) (lf 1103500665357533196) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321377) (lf 882782497342357516) (lf 15101321377) (lf 15101321377)) (node (lf 3227975) (lf 909835988728627270) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 9150611975841031946284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646729) (lf 1103492972534120516) (lf 1646729) (lf 1646729)) (node (lf 13503516619794991923246) (lf 909808495971876884) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433735) (lf 900825483422728203) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 9371981922920320254016) (lf 11745452199) (lf 11745452199)) (node (lf 1522266157645053970) (lf 7453205256490795139080) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 14093884496544902529118) (lf 6272631663363885400096) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 48930482233367) (lf 1116976278524985368) (lf 48930482233367) (lf 48930482233367)) (node (lf 1116998273120780440) (lf 8486529214475047567450) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 999920078253867210) (lf 8191020978444014092300) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309863) (lf 891802893555384356) (lf 3309863) (lf 3309863))) (node (node (lf 12819112095) (lf 1117002666804314152) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 134700241125398) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 7453160227091591118868) (lf 15772442819) (lf 15772442819)) (node (lf 3178841) (lf 891820485741428804) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79791760533807327459983364) (lf 10200743947) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 119858981978166) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478226456714) (lf 5682227753418909384712) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007219) (lf 7231862349700968775702) (lf 2007219) (lf 2007219))) (node (node (lf 10805715081) (lf 1035937874518523976) (lf 10805715081) (lf 10805715081)) (node (lf 417811) (lf 8265123239698251857992) (lf 417811) (lf 417811)) (node (lf 14967005335) (lf 7231871349203642138632) (lf 14967005335) (lf 14967005335)) (node (lf 3318163) (lf 7453250305681208459296) (lf 3318163) (lf 3318163))) (node (node (lf 119309428007063) (lf 7527172385566955733016) (lf 119309428007063) (lf 119309428007063)) (node (lf 104465551409306) (lf 134699302215688) (lf 104465551409306) (lf 104465551409306)) (node (lf 1826911) (lf 828747003226963980) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 7969876236634862157862) (lf 3211569) (lf 3211569))) (node (node (lf 106113677910169) (lf 1144034160575987752) (lf 106113677910169) (lf 106113677910169)) (node (lf 55530236715013) (lf 1103490771094913056) (lf 55530236715013) (lf 55530236715013)) (node (lf 65428391780423) (lf 7305631310497920057364) (lf 65428391780423) (lf 65428391780423)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (node (lf 123708011454609) (lf 1117021358502264872) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311491) (lf 1103473179177041956) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007367) (lf 6125057704176870785044) (lf 15504007367) (lf 15504007367))) (node (node (lf 684626317392527492) (lf 1116976279532273688) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 630578717843881992) (lf 59928551661581) (lf 59928551661581)) (node (lf 1859763) (lf 7231871356900223533078) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 13690830859) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 9150639012831959007304) (lf 1466531) (lf 1466531)) (node (lf 16577519767) (lf 765686706665242632) (lf 16577519767) (lf 16577519767)) (node (lf 3547567) (lf 882806692772347936) (lf 3547567) (lf 3547567))) (node (node (lf 119307280490633) (lf 9150503878454858579992) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356211759) (lf 1103466580228128776) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357932668928030) (lf 693631315811188748) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3424565) (lf 891803993067012134) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 8043681230626878980140) (lf 15235063971) (lf 15235063971)) (node (lf 13893165251) (lf 1103500667102363686) (lf 13893165251) (lf 13893165251)) (node (lf 2040009) (lf 765693303735009300) (lf 2040009) (lf 2040009))) (node (node (lf 81000834017446539126980612) (lf 126452897726504) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 9372062982216054931510) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 7305577260705321746440) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 8191210135125922136086) (lf 17114783975) (lf 17114783975))) (node (node (lf 204821) (lf 16644104312) (lf 204821) (lf 204821)) (node (lf 105015777091763) (lf 9371972922318135263308) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950553) (lf 101164197462024) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 7231871364596804927524) (lf 3293455) (lf 3293455))) (node (node (lf 14698143899) (lf 9371954879332323426328) (lf 14698143899) (lf 14698143899)) (node (lf 140200686117023) (lf 1103464381473275916) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 738667312084975628) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 891817184522125360) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 136350985551916) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512009) (lf 16442572848) (lf 13490512009) (lf 13490512009)) (node (lf 7315742797) (lf 7305766418486741418004) (lf 7315742797) (lf 7315742797))) (node (node (lf 385055) (lf 1144008872681259052) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 8265123235300205346880) (lf 1433647) (lf 1433647)) (node (lf 1843407) (lf 828747002958528520) (lf 1843407) (lf 1843407)) (node (lf 1007707) (lf 738675004505620506) (lf 1007707) (lf 1007707))) (node (node (lf 10671562903) (lf 1117019160485757030) (lf 10671562903) (lf 10671562903)) (node (lf 9076626847213796245654) (lf 136354743648356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357895706) (lf 5903624713299868942348) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440925) (lf 909828290805055524) (lf 3440925) (lf 3440925))) (node (node (lf 2214846487) (lf 981884780365135912) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421857) (lf 1103473178103300116) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859683) (lf 7305766414088694906892) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 111063023337546) (lf 3490121) (lf 3490121)))) (node (node (node (lf 188423) (lf 1105931) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 8412580088802280210486) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291179273090748661770) (lf 1103500669249847366) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 8191048005539336503318) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 1008911876090232843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 8265060189303468556360) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 6272631650169745866760) (lf 14698569875) (lf 14698569875)) (node (lf 17114775742) (lf 7305649331493499338784) (lf 17114775742) (lf 17114775742))) (node (node (lf 48930482233353) (lf 9150359763266782461976) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685041835) (lf 9150639022727563657306) (lf 12685041835) (lf 12685041835)) (node (lf 1810525) (lf 675616913140924428) (lf 1810525) (lf 1810525)) (node (lf 3457321) (lf 909818389160394790) (lf 3457321) (lf 3457321))) (node (node (lf 12819095703) (lf 14630469672) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 1103503964563554326) (lf 14161584323) (lf 14161584323)) (node (lf 1603340847750594628) (lf 6125012668180596998164) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3490139) (lf 8191327255104513048646) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3424615) (lf 548875) (lf 548875)) (node (lf 1008911880453079184) (lf 8043600165833586163756) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412634141899923931268) (lf 1103489671851704356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 7231862348601457147924) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803498022609030) (lf 100064618266664) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745468587) (lf 8486484158687564480566) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 7453115184498247565320) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007269) (lf 7231889371298733047830) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 14630838362) (lf 10134659219) (lf 10134659219)) (node (lf 20669939732) (lf 125358016593996) (lf 20669939732) (lf 20669939732)) (node (lf 1108004269683425430) (lf 101164196954120) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3227913) (lf 7305766425083811184672) (lf 3227913) (lf 3227913))) (node (node (lf 119309428072601) (lf 126454038577176) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823216672799) (lf 1103475376321282056) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202833862875) (lf 828750301761896460) (lf 140202833862875) (lf 140202833862875)) (node (lf 3359031) (lf 101166478655530) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 9150485875051465343020) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 134701583302698) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 882786895388868628) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 136348770959400) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403915789) (lf 8486403099391829803072) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989319) (lf 666607519023661064) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 7969885235038023893014) (lf 16577781943) (lf 16577781943))) (node (node (lf 83572884127876) (lf 1008926172627337306) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015777091735) (lf 125358956118106) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711884953) (lf 855758703373565960) (lf 16711884953) (lf 16711884953)) (node (lf 3227927) (lf 828755800930730020) (lf 3227927) (lf 3227927))) (node (node (lf 2214813709) (lf 864785690750451752) (lf 2214813709) (lf 2214813709)) (node (lf 17114325167) (lf 738667312957390860) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517664) (lf 7231871351402665394188) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3547567) (lf 972886377069330480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 125355399856260) (lf 8486484153190006341676) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564270277) (lf 134703731900490) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 8191237155624174780436) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187975) (lf 12214919222) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 8412724209487914467392) (lf 7449485359) (lf 7449485359)) (node (lf 1679505) (lf 6125039683181291503624) (lf 1679505) (lf 1679505)) (node (lf 208915397443676) (lf 7969732114849716273178) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12282224791) (lf 1144050654123114616) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184567) (lf 139653412798566) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350171) (lf 666609713886167052) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 7305793448880598712356) (lf 3178785) (lf 3178785))) (node (node (lf 4228112411) (lf 12885426216) (lf 4228112411) (lf 4228112411)) (node (lf 869299194305118368) (lf 1103489670777962516) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504023779) (lf 8191246158425383026700) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 7453376422963449479230) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1237127) (lf 83565568262155) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 109963377180726) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 1103503968053215306) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 828750302432985110) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 1053947874981527616) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681343016) (lf 119860189937736) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967054535) (lf 7305649318299359805448) (lf 14967054535) (lf 14967054535)) (node (lf 3162371) (lf 747685502295261216) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 105563317338136) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819259547) (lf 9371981940512506298464) (lf 12819259547) (lf 12819259547)) (node (lf 6510321741) (lf 7453160222693544607756) (lf 6510321741) (lf 6510321741)) (node (lf 3244331) (lf 891813892429758502) (lf 3244331) (lf 3244331))) (node (node (lf 4362346527) (lf 15704342568) (lf 4362346527) (lf 4362346527)) (node (lf 15235342531) (lf 1103490770692259866) (lf 15235342531) (lf 15235342531)) (node (lf 1603340847750348836) (lf 7969687075554907602964) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3293535) (lf 972888577569128522) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 9150404810258172526636) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1103503965503078436) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 747678905225494548) (lf 1892581) (lf 1892581))) (node (node (lf 352267) (lf 109960223064104) (lf 352267) (lf 352267)) (node (lf 15772000427) (lf 9150593966940080570422) (lf 15772000427) (lf 15772000427)) (node (lf 13758980237) (lf 5682263782215928414216) (lf 13758980237) (lf 13758980237)) (node (lf 8121147447) (lf 972859988790083606) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 15033524320) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 139651667968076) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769417) (lf 909801896485978120) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 8191237162221244547104) (lf 3178765) (lf 3178765))) (node (node (lf 7969822190145161576596) (lf 8265123213309972791320) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953575607) (lf 1103489669972656136) (lf 12953575607) (lf 12953575607)) (node (lf 140202833862815) (lf 7969714092754625363980) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522871) (lf 891813892698193962) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 2751766563) (lf 8633995055385167888428) (lf 2751766563) (lf 2751766563)) (node (lf 48933166948361) (lf 134701583810602) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176132714901618730) (lf 81371242823700) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 918828891648401546) (lf 900814492534374444) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 95119232770189) (lf 9150503900445091135552) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695943) (lf 6124994647185017716744) (lf 1695943) (lf 1695943)) (node (lf 25233924214) (lf 6051252716781923729434) (lf 25233924214) (lf 25233924214))) (node (node (lf 30238650343447) (lf 1026943869403299936) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 139652607492186) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 882780301137838088) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 101166076002340) (lf 3408153) (lf 3408153))) (node (node (lf 6241394701) (lf 981879282806915112) (lf 6241394701) (lf 6241394701)) (node (lf 9371810785588483047582) (lf 1103489670241091596) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321437) (lf 7453250294686092181516) (lf 15101321437) (lf 15101321437)) (node (lf 3293509) (lf 891820490707484740) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199971) (lf 8486511174787770613804) (lf 30239724199971) (lf 30239724199971)) (node (lf 119310502109321) (lf 1103489673596534846) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438291535) (lf 8191246162823429537812) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302667) (lf 1116992772475125814) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 9371954901322555981888) (lf 4228243495) (lf 4228243495)) (node (lf 1008919579920498832) (lf 7010483398720960593928) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16376365244) (lf 7305793443383040573466) (lf 16376365244) (lf 16376365244))) (node (node (lf 13745439023113) (lf 981868287690604568) (lf 13745439023113) (lf 13745439023113)) (node (lf 136352328261814) (lf 8412724223781565628506) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066907) (lf 7305577262904345001996) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 7453376408669798318116) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 13422362664) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 134700107415572) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 828744804740546580) (lf 15772475619) (lf 15772475619)) (node (lf 3490125) (lf 7453376426261984362564) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40134926016521) (lf 864774695634010123) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322024707295297670) (lf 8265060179407863906358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768067) (lf 134705073471582) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023669) (lf 7969714098252183502870) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 981894679258415176) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 128656283091016) (lf 1466419) (lf 1466419)) (node (lf 14564253847) (lf 747672308155727880) (lf 14564253847) (lf 14564253847)) (node (lf 3252619) (lf 7969741125347505913888) (lf 3252619) (lf 3252619))) (node (node (lf 119307817394327) (lf 8633941001194523066392) (lf 119307817394327) (lf 119307817394327)) (node (lf 104466222563482) (lf 9150639029324633423974) (lf 104466222563482) (lf 104466222563482)) (node (lf 14832853197) (lf 6051225687487578062860) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 101166210727974) (lf 3457325) (lf 3457325))) (node (node (lf 6510092321) (lf 1026940568519524392) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 134700912214048) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 6272613642368306118676) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 8412580083304722071596) (lf 3422871587) (lf 3422871587)) (node (lf 12027736542807803314182) (lf 101166210834470) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16711999689) (lf 7453232284685629177876) (lf 16711999689) (lf 16711999689))) (node (node (lf 1400971) (lf 1138728) (lf 1400971) (lf 1400971)) (node (lf 8633859947400709554314) (lf 9150620988537844842550) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758931085) (lf 666607514862911496) (lf 13758931085) (lf 13758931085)) (node (lf 17114800375) (lf 972878684648833046) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 8634058123372137234508) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549291054346862616) (lf 882806691161735176) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3162383) (lf 8191246169420499304480) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 8412724187497681911832) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 1103503963624030216) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202699612367) (lf 828752500785184780) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309887) (lf 108863999754288) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 6778331173) (lf 123156845821996) (lf 6778331173) (lf 6778331173)) (node (lf 13490512069) (lf 134703462531120) (lf 13490512069) (lf 13490512069)) (node (lf 15772237994) (lf 909828289731313684) (lf 15772237994) (lf 15772237994))) (node (node (lf 647185) (lf 11543085067) (lf 647185) (lf 647185)) (node (lf 95119165653132) (lf 126456722931776) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972615) (lf 7305586267904576503816) (lf 14966972615) (lf 14966972615)) (node (lf 16711884985) (lf 7305631313796454940698) (lf 16711884985) (lf 16711884985))) (node (node (lf 10256632915856673923078) (lf 1144037459110920203) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135801968320663) (lf 136354475212896) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 909801898902110216) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 972867685371478052) (lf 3244315) (lf 3244315))) (node (node (lf 1279072873453092876) (lf 1053936877918584872) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 175926223028272) (lf 1103503963892465676) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305049) (lf 891789696731316236) (lf 15101305049) (lf 15101305049)) (node (lf 3260743) (lf 972886383511928902) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 9371972904725949218860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270217) (lf 1103500669115629636) (lf 14564270217) (lf 14564270217)) (node (lf 13503584176538449985582) (lf 8191327227616722354196) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1695879) (lf 12885426183) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 9150639008433912496192) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 7969714090555602108424) (lf 1794259) (lf 1794259)) (node (lf 14093884496544902529086) (lf 738678303040503840) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 48929945346057) (lf 7084324427007554584600) (lf 48929945346057) (lf 48929945346057)) (node (lf 136352328261784) (lf 8634103167064992415834) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253867162) (lf 666609718046916620) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326247) (lf 828755801064947750) (lf 3326247) (lf 3326247))) (node (node (lf 14966595743) (lf 13690830888) (lf 14966595743) (lf 14966595743)) (node (lf 5570617411) (lf 134702523662358) (lf 5570617411) (lf 5570617411)) (node (lf 15772442787) (lf 7969669061156398088212) (lf 15772442787) (lf 15772442787)) (node (lf 3277145) (lf 972885279034245188) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605864921497911300) (lf 10201686040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 123157516910646) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058123378647646346) (lf 5903588682303826657288) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023651) (lf 7305649325995941199894) (lf 2023651) (lf 2023651))) (node (node (lf 1187977) (lf 1117002667811340360) (lf 1187977) (lf 1187977)) (node (lf 3691405331) (lf 8486484168583169130568) (lf 3691405331) (lf 3691405331)) (node (lf 14161600663) (lf 7305658325498614562824) (lf 14161600663) (lf 14161600663)) (node (lf 3326211) (lf 101165807566880) (lf 3326211) (lf 3326211))) (node (node (lf 88520954912905) (lf 109961363914776) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581245) (lf 16443179131) (lf 1581245) (lf 1581245)) (node (lf 53332690034767) (lf 7231817308207136849932) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244337) (lf 882796793812254758) (lf 3244337) (lf 3244337))) (node (node (lf 123705863954585) (lf 1026943867054456872) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953832472922519257092) (lf 1103500666699710496) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029808136231) (lf 7453205263087864905748) (lf 61029808136231) (lf 61029808136231)) (lf 3539297))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (node (lf 864779649745617040) (lf 1144050653250650152) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125907840311429) (lf 134701180649508) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007335) (lf 738671705970737172) (lf 15504007335) (lf 15504007335))) (node (node (lf 7379382255801213173892) (lf 1143997877296545816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994466657705893576714) (lf 139650191573046) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12249124504285601153092) (lf 828739306377019400) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1728691) (lf 7305658333195195957270) (lf 1728691) (lf 1728691))) (node (node (lf 5570207763) (lf 13691347020) (lf 5570207763) (lf 5570207763)) (node (lf 1466515) (lf 9372062992111659581512) (lf 1466515) (lf 1466515)) (node (lf 1108007568621060294) (lf 828755799051681800) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3383707) (lf 891813892027105312) (lf 3383707) (lf 3383707))) (node (node (lf 119309428007061) (lf 119856968712216) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356211743) (lf 1103469878763061256) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913288357382577569822) (lf 6051252709085342334988) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3473717) (lf 7969903258232626429990) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 8265042159511796252716) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 972868787232243750) (lf 15503777987) (lf 15503777987)) (node (lf 136354878750920) (lf 828755799856988180) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 95117487743109) (lf 128652189450280) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 7527172407557188288576) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 7453151213295266594824) (lf 5302214727) (lf 5302214727)) (node (lf 2089207) (lf 7305793441184017317910) (lf 2089207) (lf 2089207))) (node (node (lf 83572884127876) (lf 16643981323) (lf 83572884127876) (lf 83572884127876)) (node (lf 101717107957927) (lf 9371981929517390020684) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272217) (lf 7231979435594699227144) (lf 15101272217) (lf 15101272217)) (node (lf 3326223) (lf 7305658340891777351716) (lf 3326223) (lf 3326223))) (node (node (lf 14698111123) (lf 9150620972045170425880) (lf 14698111123) (lf 14698111123)) (node (lf 12819292335) (lf 1103466580496564236) (lf 12819292335) (lf 12819292335)) (node (lf 53332690051161) (lf 6272640659568023879692) (lf 53332690051161) (lf 53332690051161)) (node (lf 3440961) (lf 891820483057057840) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 94569074278532) (lf 139649520484396) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270279) (lf 134702926594110) (lf 14564270279) (lf 14564270279)) (node (lf 7315742765) (lf 7305793440084505690132) (lf 7315742765) (lf 7315742765))) (node (node (lf 647199) (lf 864791193073483830) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 8412697187890150195264) (lf 3288719403) (lf 3288719403)) (node (lf 1679561) (lf 7305604282303086018568) (lf 1679561) (lf 1679561)) (node (lf 1007725) (lf 828752501724708890) (lf 1007725) (lf 1007725))) (node (node (lf 12282175639) (lf 1117019160754192486) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 139653278580836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584816600607743361050) (lf 6051198665889813790732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3473693) (lf 972878685588357156) (lf 3473693) (lf 3473693))) (node (node (lf 4228128799) (lf 1026920777309929512) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 134700106907668) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 7305793435686459179020) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 118759604731992) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 123154362793995) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 8486367065097252634678) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291233317385788735498) (lf 1103503967784779846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 6051252714582900473878) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 1026926274868150283) (lf 1187857) (lf 1187857)) (node (lf 26941055115281) (lf 8412634141893413404744) (lf 26941055115281) (lf 26941055115281)) (node (lf 14967054547) (lf 738665108900970504) (lf 14967054547) (lf 14967054547)) (node (lf 140204243140798) (lf 7453223284083444187168) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10330573015638421438472) (lf 100065759117336) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12685041819) (lf 9371999951612480929882) (lf 12685041819) (lf 12685041819)) (node (lf 6510321755) (lf 828744804203675660) (lf 6510321755) (lf 6510321755)) (node (lf 3522857) (lf 972868784883105830) (lf 3522857) (lf 3522857))) (node (node (lf 14966579351) (lf 15033172008) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 134700241633302) (lf 15235326147) (lf 15235326147)) (node (lf 1603340847750594596) (lf 828747003763834900) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3162463) (lf 972886378545872966) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 8265006124671624741008) (lf 8412535047308448284716) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1026930679425286276) (lf 1103490771363348516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 127008828350631) (lf 8191093040436098662420) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1138699) (lf 100059182333963) (lf 1138699) (lf 1138699)) (node (lf 129204361732267) (lf 8634058111277509328950) (lf 129204361732267) (lf 129204361732267)) (node (lf 12249124504285601103884) (lf 8190984947447971807240) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2023543) (lf 101165136478230) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 14630469643) (lf 10403094675) (lf 10403094675)) (node (lf 169328146415636) (lf 126457528238156) (lf 169328146415636) (lf 169328146415636)) (node (lf 1108007568620961942) (lf 855758700152225800) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3260681) (lf 7305793446681575456800) (lf 3260681) (lf 3260681))) (node (node (lf 119309428007049) (lf 128653061865496) (lf 119309428007049) (lf 119309428007049)) (node (lf 11732417495893667069982) (lf 134699301601288) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17114603743) (lf 7231844329804901122060) (lf 17114603743) (lf 17114603743)) (node (lf 3408183) (lf 891806189405732906) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 112161729380396) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 134702523826218) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 891794094777827348) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 774698310208405636) (lf 139646432772107) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068262641749675245580) (lf 9150485886046581620800) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 5682272789415183171592) (lf 7449731143) (lf 7449731143)) (node (lf 2023607) (lf 8191246163922941165590) (lf 2023607) (lf 2023607))) (node (node (lf 10000416900) (lf 1053962168901124186) (lf 10000416900) (lf 10000416900)) (node (lf 101717107859607) (lf 126458467762266) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622395033) (lf 7305793433487435923464) (lf 123709622395033) (lf 123709622395033)) (node (lf 3277079) (lf 7305676355290286866468) (lf 3277079) (lf 3277079))) (node (node (lf 1812111373) (lf 900814488306286632) (lf 1812111373) (lf 1812111373)) (node (lf 17114325151) (lf 1103473177566429196) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348640) (lf 7305658327697637818380) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178821) (lf 999907975236206640) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 125355869642884) (lf 8634058105779951190060) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646789) (lf 134704671424600) (lf 1646789) (lf 1646789)) (node (lf 69826438324327) (lf 882786898207604756) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302673) (lf 12214255627) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 8486511185782886891584) (lf 3154468903) (lf 3154468903)) (node (lf 1843401) (lf 6272613635771236352008) (lf 1843401) (lf 1843401)) (node (lf 2007261) (lf 828753601236353050) (lf 2007261) (lf 2007261))) (node (node (lf 6715326495144419672198) (lf 774702701744554008) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136901614297241) (lf 136355146301546) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733439179) (lf 828743704692031500) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244321) (lf 7453367401470543560740) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 1008911876090232872) (lf 6375596059) (lf 6375596059)) (node (lf 106115624304800) (lf 882786899080019988) (lf 106115624304800) (lf 106115624304800)) (node (lf 15772459235) (lf 5903633724897170210836) (lf 15772459235) (lf 15772459235)) (node (lf 3342667) (lf 7969885257028256448574) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 774702701744422923) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 8043681236124437119030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206375243971) (lf 134703731294282) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 7010483406417541988374) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 1144019867529101376) (lf 2214731785) (lf 2214731785)) (node (lf 11215841098488869093392) (lf 123158724870216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577716441) (lf 7453223270889304653832) (lf 16577716441) (lf 16577716441)) (node (lf 3187075) (lf 828753601639006240) (lf 3187075) (lf 3187075))) (node (node (lf 119307280507029) (lf 8043645190834743672856) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819194011) (lf 9372063005305799114848) (lf 12819194011) (lf 12819194011)) (node (lf 794717) (lf 7969669056758351577100) (lf 794717) (lf 794717)) (node (lf 3309867) (lf 909828290939273254) (lf 3309867) (lf 3309867))) (node (node (lf 4362346521) (lf 16643981352) (lf 4362346521) (lf 4362346521)) (node (lf 14161633475) (lf 1103500666297057306) (lf 14161633475) (lf 14161633475)) (node (lf 15369789637) (lf 8191048004439824875540) (lf 15369789637) (lf 15369789637)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 9371765739143089799212) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 1103475378334548006) (lf 56629748359235) (lf 56629748359235)) (node (lf 16711999717) (lf 828753600833699860) (lf 16711999717) (lf 16711999717))) (node (node (lf 614411) (lf 327687) (lf 614411) (lf 614411)) (node (lf 11745452195) (lf 8486529194683838267446) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 5903624711100845686792) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 882806692101259286) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 15301927012) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 8265123241897275113548) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287234073) (lf 972852292208689160) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195149) (lf 882793495277371424) (lf 3195149) (lf 3195149))) (node (node (lf 7969822186296669536392) (lf 8412697165899917639704) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575599) (lf 1103490769484300296) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 6125057699778824273932) (lf 14967070927) (lf 14967070927)) (node (lf 3162431) (lf 7453376411968333201450) (lf 3162431) (lf 3162431)))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 6778298403) (lf 9150503889449974857772) (lf 6778298403) (lf 6778298403)) (node (lf 1477229061188665352) (lf 16443179056) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 129207851638955) (lf 855785094202769428) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 918828891447050372) (lf 900814488306286603) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460059277) (lf 119859653066816) (lf 103915460059277) (lf 103915460059277)) (node (lf 1827023) (lf 675614714117668872) (lf 1827023) (lf 1827023)) (node (lf 206716307161176) (lf 6125039693076896153626) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84022336846697872777953286) (lf 1035951068658057312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 125359358771296) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189259) (lf 7453376393276635529224) (lf 52233044189259) (lf 52233044189259)) (node (lf 3424537) (lf 882795691481890852) (lf 3424537) (lf 3424537))) (node (node (lf 1279039888104259596) (lf 1008900880973791272) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 1581121) (lf 1103490769752735756) (lf 1581121) (lf 1581121)) (node (lf 123710025212065) (lf 7969759128750899150860) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162439) (lf 972885284000301124) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137507) (lf 8486529189186280128556) (lf 56628540137507) (lf 56628540137507)) (node (lf 1777865) (lf 1103500668712976446) (lf 1777865) (lf 1777865)) (node (lf 69826438291503) (lf 891794097462362132) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695883) (lf 1144014369366392843) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 8486529200181396406336) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 7231844327605877866504) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 7969885237237047148570) (lf 2089087) (lf 2089087))) (node (node (lf 48929945346069) (lf 1008889885857480728) (lf 48929945346069) (lf 48929945346069)) (node (lf 1116998273120780440) (lf 8486511200076538052698) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245001371) (lf 7453151215494289850380) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 7969885242734605287460) (lf 3227943) (lf 3227943))) (node (node (lf 10805829787) (lf 981894675969933352) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1103469879702585366) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 7231799298206673846292) (lf 15504007363) (lf 15504007363)) (node (lf 3277139) (lf 7969885260326791331908) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40134926082057) (lf 900803497418096664) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 8633995060882726027318) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 5460866824533992112136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 8191075027137100775446) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 1008916276754251848) (lf 10805715085) (lf 10805715085)) (node (lf 450611) (lf 136352864600136) (lf 450611) (lf 450611)) (node (lf 16577667223) (lf 828753600028393480) (lf 16577667223) (lf 16577667223)) (node (lf 3260675) (lf 7231889376796291186720) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 9150449835259330035736) (lf 101715094462601) (lf 101715094462601)) (node (lf 104466222497946) (lf 9371999958209550696550) (lf 104466222497946) (lf 104466222497946)) (node (lf 15101305037) (lf 6125012663782550487052) (lf 15101305037) (lf 15101305037)) (node (lf 3522861) (lf 7305793449980110340134) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293657) (lf 1035947767908483112) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505150531) (lf 134702523744288) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 828750302298767380) (lf 1892455) (lf 1892455)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 9150449846254446313516) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347334) (lf 1103489671985922086) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040037) (lf 7969741118750436147220) (lf 2040037) (lf 2040037))) (node (node (lf 1663115) (lf 123154362794024) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 9371981917422762115126) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 828743704423596040) (lf 14832738445) (lf 14832738445)) (node (lf 16712130791) (lf 101165136986134) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 15435874315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 9371954907919625748556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549304248486395928) (lf 891813890416492552) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3211535) (lf 891800694532128800) (lf 3211535) (lf 3211535))) (node (node (lf 6107127827) (lf 8486511163792654336024) (lf 6107127827) (lf 6107127827)) (node (lf 106115691372703) (lf 134699302109192) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114587343) (lf 7305649320498383061004) (lf 17114587343) (lf 17114587343)) (node (lf 3326271) (lf 111063023042608) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 6778363941) (lf 125355869110316) (lf 6778363941) (lf 6778363941)) (node (lf 110514274869385) (lf 134703730999344) (lf 110514274869385) (lf 110514274869385)) (node (lf 129207784521898) (lf 972878684514615316) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 253963) (lf 1008900880973791243) (lf 253963) (lf 253963)) (node (lf 103365704237196) (lf 128655746220096) (lf 103365704237196) (lf 103365704237196)) (node (lf 13893214409) (lf 7969669054559328321544) (lf 13893214409) (lf 13893214409)) (node (lf 1121531563521802424) (lf 7453205266386399789082) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256632915856606773254) (lf 1053967664244621323) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 139653010145376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 972852293685411848) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 855785095276511268) (lf 3277083) (lf 3277083))) (node (node (lf 1279072873855746060) (lf 1116987273641295912) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 175926223028256) (lf 1103464382010146836) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101304993) (lf 972854491231944716) (lf 15101304993) (lf 15101304993)) (node (lf 3293511) (lf 999907981276201030) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 9150638997438796218412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1103503967650562116) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 5903651740395191353366) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433759) (lf 12886007872) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 9371999937318829768768) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 8191075019440519381000) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902398014) (lf 828752502127362080) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143619751945) (lf 94568200896536) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819341491) (lf 9150612001129799385178) (lf 12819341491) (lf 12819341491)) (node (lf 999920078253801626) (lf 5903633720499123699724) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375401) (lf 101166210220070) (lf 3375401) (lf 3375401))) (node (node (lf 10671579287) (lf 1026932871938015272) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 1103489670912180246) (lf 6644359235) (lf 6644359235)) (node (lf 8634112179769926238370) (lf 8191029990041315360788) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359067) (lf 7969903275824812474438) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605869320014209030) (lf 1008889888475185176) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1333091880732508196) (lf 125356540198966) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8634058124478159274122) (lf 6051162634893771505672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023635) (lf 7969732112650693017622) (lf 2023635) (lf 2023635))) (node (node (lf 1319057) (lf 1144024265575612488) (lf 1319057) (lf 1319057)) (node (lf 1499315) (lf 9150566955237920948296) (lf 1499315) (lf 1499315)) (node (lf 16577716423) (lf 7453232278088559411208) (lf 16577716423) (lf 16577716423)) (node (lf 3350935) (lf 882793492458635296) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349909) (lf 8043681219631762702360) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548461) (lf 1103458883646619656) (lf 1548461) (lf 1548461)) (node (lf 69825498701915) (lf 7305604284502109274124) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309873) (lf 7453376409769309945894) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454623) (lf 1117015860944044072) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 972865488697360416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219142) (lf 7969714097152671875092) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p35002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3228aac023003a454e2258088a2a312dc07247158e2a0292042c16b0109453e23089d6a29b1edc384514b80b604b286ad0d5019142d616790b48f931ee43ddc8430f9111ee04f847a8e3b018c064871d10821c2403e8005049d1c86064871d0e42210441887090f7601ec003841888ff027c23f5149839a024c8a450bf862e42fa8a4c109062e43628a3c03701491c9606487250fde208c32f51458e1a1db28a0d1410191450e26680e4a2831c84386807c8e4f1c9c06445878db2161a89fc6d9072504e60318159027144f6086812ea27718b423346f580c61bd2415c71d0191093e127825c8eb7212441586728e371c6c3ad5139830e049a89bc06304f200ec03c477d8e1a1df289ac15901de09ec16490bea2670ee417951318db2197a85fc06321d61fbc3ad825b001e001485f50eb80c61c4439890eaa1ab4354130512f80c6056409e479b90421e6a862c0c9218a07e239ec72d0e791dbe3f7876e8f6720c43d9512d84420afa895c10d220144a61e7835c8f831e843e047158e2a0322893c055056a449611082468e3f1c7c0645123843e4332890c70d0e31447e0848136a23b14ac0c94287812a0a1a3c1c8490f05446e17283c2a2331cb43a751178d7a0d7288ac059024d1c6e3f7871aa22720dc3d35111906a1e52887c125131d443635a910b8d9a20d44248846a2131e1c3b2c8270ec9441e84d830c8fc321243f04837907220da882c7250191440e2e3900890a72154429909c8dff03d437f510180da0794196814e8ed321043b450ff80d603f422d808ca1fb0edc179475790621d5a386c8310e1943de033827b21ed43ee0328138a1b3019486c50f981fe170410750e58616426e84d86b48e2f439438b476b8ed6439687282eea08f013482350f7807201e23c1c783061542ce4218716a01742cc17747078ce61b3480588288dbf1c1c36f50ef8e0e427286ec8430ed5435686e8756a1a7019c87747158e3a210438a475381da0a9c17746ff8132434a37dc7c101921bfc39346ef8ea61d6c37786fb0e121efc86a50f58e42032237ac0c90e3a1c8437786f50e121eec86ad0d500f943ce41887baa1e31d6c3f787bea1df086c12e50ed87b61082875c079000604da874c04f2049439e38b90e590861dea871c09f21c312cc07250dfa1be032286dd0db01911cb6418872ca1bf1cb486ec8310e41436e3919043026d436606487210dea1cb409f50d781921c94178877f8df61dfa86ac007083542be04c90ae8e53210439450d3809602ba861c06521854346032803b01de0564867c079216303248588708a19b0b7c037832b04d91cfe410873ea17742ec3a950cb839604da864c8410ea5431e03580848f6f21043db50c5a1621d32861c1092183032439086f50e5a04e2397c72f10421d6285fc13700f242f639490bb90821c2281ac09f206942e637d875aa16f215c40ac8491029093e3ad80c90df61c92124c249003a093a85ac21b04b542ce06487792163210438e50af80a602ba856c06f05be087c136408b80d6022a855c06f05be087c13746b78d221adc36e50a9803e00c4123501580a24052853c6dd0e0f214c3838845908a1b32852c4150a193ffe3488ffe8f2b1a4435a47058e0a1e52851c22904561a2235bc6b710a541e62b79078a143051c1a2509f8d261aca84ec6912109426e41a909990921e0a380c8370e021e9c1de46b78e0e20cc35b509781fe0832844c6cd0b5e422442350958d461a2c1a686bea1271a4435b5091a06e00ca847c6990dbd42360fb83bea1171e8c3c6c8550f19422642487f4a10f07d41df50858d821b7a841c6950d691e163c283bf0e021e9a840c85310aa1e0283fc30d20731b3481c8784a0fb0bdc186507b8aea1b5283cc1f10b5941de17b907584a60c72416c82d0ce51ce634e86e48e071c0c39c47df90aa1f7a839c7010f220c7a838c74520df20e43c2506d805a00bc2ef506b85b60a72834c3fd002a1ebc42086eca0cf16ac832c83710721fda831c69907120c72830c01b005e102a82fc22304420de282ec09d04420b7414e505b87360dd282cc50109f2047a82bc06b08ba022a82ac6d30aee082c10481db0795143e1f4850ea0a7027c25c83e908fd4146177875310821de2827c37f06f11e5e4208796a09b0e0436a504b81a60384104504980e21aac215504780d603ec0be8086a08b1ef4821c8210e5d410621586098c0a1824344503f813a0de281ec0d701ba00ca81dc6cd100640e641c884aa06f088c1128688a06b12ec23f50338d7a40c60c68532a05f19f4341850aa05b15fc2d7502b81f607640b8820888ab03ec035818b08aa021a814c1810a651f9e42087e6a04f0334108c0d90419082e10880cf04154096035845b0111408e345869d0d7d408606f820c8a1f027c25c84768a13143c33f8508a03f16fc36a501d8b6a1b5280dc1dd041216dc36a5011813e0f8c8085019896a405e038843b07c210aa80ac06b01fa1144044501380d612d4222842aa02312442598476a01f1b341de884710921e92273c4fb09ce0652806c5690d8a118432285410d9a1f7c805c8551089402635a85e7200f20d4400c849100140163668775104e2132801c679200315dc36a4fff8d6a1b747fec8331ff721544294ff9823a06a27fbc5150d713fd634a86b69fe71adc7f8c66706153fbe11382db04e9) (ReplayFast.packedGroup 6 0x48f62bf8544a477174c2e88032a47313742ae523786fe1b5291ad2310ab948ce88983bea4630d8c36a522f902620a2916c1f523c60e0c1df522b852a18ea914c6cd0cc21aca913c5990dcd489614a8372a4471a9c1cd86e4a443088414e521f812e0254908521d906e205a90dd10b0d6548662b780930122485e0fa81baa42b12dc909c4d301c948462e48632a41f019c3df90f3217243d4005825ca41b025c25587faa417026407b80e4a413006c12352078aea1582902c0570161480e02c824ca37b03fc8de52018836453403e51ff83ba03fc8a8484380ca210c822813e871f0b2c1dc838ea3fb175431c51fb85960ee4882879d071d47e60768483008602928fbc0ed0906010c38a51f5807a10c420d91f3a29a01ea8f8cfa91f5a10d47d34fa9886210cc7d451efa3de336c0748d92a3df03bc0758c8ca3db15cc2bb81a9003602c28f5c04b016147a601081a8a3cf165c8f2c4dd0ab515562aa8ff8a3c71a9c37251e189d6156a8efc1d1062e04da208c5f30821477626e85730b12156a8edc14f09e2066a3b5c2a10ed5476622c808ca2e717748b951d78bbe1a228eac0df040d0fae1f683eb0d11458e3f585849f67458c7d951d3896a10aa8e8c45b0119473e10a91372176096a8e6c5b70419472e03681e501c947262dd820ea38f1a9c2c786e6a1a3016486851c583ce053a8e1c5670fb145660369158a3830b4c87a51bf81c613528dec5bb041946ee0c685c10d7a14ca8dcc3b505fe0de28dbc39901c946d61ea8418a3670f9c20751b1802610628d7c5cf0c7d3fb639782609fd73fb42588feaa35b03f481251ab8e1246a63949186a34f0c2c84c87a5077946963978262a34743ec8d0d0430ded467e25a84d4a33b0ae436a519b81f2127c058517fa2fe1c228ccc31306a9446688c90faa32f012c07a9024a32b0f8421551938fae1e028c8c04f218d463e14f80aea31b0f1c1a9518b8d4e1b8a8c4c10d029d461e0e5810921f546161f0843d081d460e82190fa8bd740ec2f551818be6103a8bfc729027119ce18e87050ce545f607c849d016545ee1f0840ea2f303fc1045145a28a01f23b5c2c7042e1dac14451618d9a456e3d583bea2a715dc10643e787ce0f94344514980f242f486551478d4e163c371513b8f1a1e0289ac569103144ce0be9131809a431a877c8470ff216aa876c0ff09a943563ac9043027d4346086816d024d423e07c80aea0831abc1a443478d5e0d0219fc33f0d020d1a81fd0f108353ffe25891308e2b024438a424f80ce093a42ac06721a91b7e36086de90a301c482046ef80d21bba427c1c521a1213616591329097025c89d45878962161a424c2d52291210e25490ec90831b0487748398d823ffa418c09b207d20be0e29160905b01c48a94139838a04e2415c1c52269209e04891468d6f1b0435b48258d82423a03ec06300f901e6031807880f7018c03d407f80c601fa31ac6c30c6918ce36186328c631b0c318462f8d8618ba2a2c6c50a891506362854084b7019c12d40a581220292144c0950511068604981a0883b01a420e441b80d2106a232c09708c910660348418884301a4210441f80d2107a12fc06704bd098e033826284bb019c12e426180ce098209fc065027d04ee032813a827b019409e413780ca04da231c09708c50a2e04a828a88cf025c23346db8d821b6a2a3c6c50a8d150e36285428dbb1b0436e46e18d821b82042c06d0109208e0b9915a903b20e4416480d907220323c8c8390f211d8e41c87628e6f20e439b48039072200a40cc849105d1f4642487d08ee721243b9474390921d0a379c8310de51fee420882a8ddb210437647c7908220723d6c8410f8d1eae3d687aa8f171eb43c547778f5a1dda3b3c7ad0ecd1d2e3d6874a8e771eb439d47f98ff61fe23f2c7fb0fc91f563fd87d48f8b1fec3e247498ff61d22409c8271031203e413880e8fa7209c3e94805904e20123ebc8550fad202642a88128f43215440444db8f42136a410c7a110491fc63d087f08fdf1fbc41146fd90421bf23f5c8210fd51f7641087dc8ea320843a846f190861bc23d8c8430f611b3642886cc908f213c366482f908e1b32414c84d0d991f6642586cc8ce720bc33947d7905219ca26dc7d909b51bf63eb84da802b1bf400a46f98df2005237bc6f700291bce37980148de31bc400a46ed8dda005285ac0672169432e0848065219545de07a804b218d41ae04e906a88ef027c23b40b7813202da059c099016509b6037826c88f3027c23c447d813e11f213ac06f04e909c6037827084df01bc137427380de09ca14ec09d053910ae038842a829f01b40a7408780d6021a046c06b011902c604c80b0815f026405740b5813202d22fac68d0be9022603580888d7f1a2c35f4ff981363fe20d4c09b035144ae0b6912aa1d303f4874445580a211527f7c06f1fdd45d603681d902e6053a8b9c5db006545c63c38775904e1dd287bc0f121ed45be1c082baa2db01b40ec8171029d45ae16580f307720baa88fc1cd00ce0c5c88f51698e5a1e628b3c5a322cb13742b0479d8fde1e728b1cf6f062e3a6a3e7c7a10f9d02160268084a2c3040c0a98136a2bf08f4804515d8c4a0d528adc06f03b20cbc0a7515983b20392391c21f04990326064872310421fac2c1453f80d6013c044453b8a7e14ec38351578e46)) (q (ReplayFast.packedGroup 6 0x4e3e3be82eea71722540128017086217f42078fdc9103220443c538181ba0364038806d2702168a9b9c06f00d6340400b80230c3e345c126827719e1224613d80170046187c1268f3c9103187c440938306a60364066820f0d424dc40358017004609349c7938b272a224466e937304ee345a448c06f00da09e444f889126e616c473a87f50ffa055484c87ab061a0efc17a838306914e56036806b1cfe33c40ac8ee8a72709ec0b18e06a71718949c55391996e055c64e538f802e0084441812d2719220e037806d00d6340474481591de922069c1937100de01b40358021002e0d44441938f1a023a2430f888102aa04b470f488190d601bc00b8023049a220411e8f2aa71f008400b812d10f24e36037806d00d64e3465a81631ba14e36037806b02ba055c64d4883a7060d341a888832712187443c938b9222145c4785389913224749c3c2531199220e9c1938526e24e1c036806b197e0d341a880dd01b201c401080170d42143426e812d0b4632a430c888302a633741e38738a70f4e0c9b89387069a0d440368021002e04b46ee93890c32220a9c4c06d252e09ec44c5387869a0d4406c80cd0042005c30c888302aa056409682091bfd4e169b88322910721ac4418870a7074dc4964538189ba14329b8c06d00d64dc40a893770d7a4dec9becdd526fa327c036806b26ff054c65c537d80da37540358cd29bab4df40ac815f1ba94df66fb81551cd9435686a8262a6f7008400b812ca6f30374066907b09a94dde06c80cd04114dd60aa81591c014dce44f81f711214dc62968878a6df1fe42b785aaa6db0e2441283bd26d71eac42f5369820643029b3d06f0fed220e1298882a6cb0e6c9b1c37d079d4d860928878a6bf01bc03683ab05fe0d229aec07100da01ac74c8d1f02b23c1a9adc06f00d633dc7af827d1e454d6613d82791e694d5e44a88cb04a623ea9aac24f26a7004c210535180e201ac68f827b1f394d3e00b802304990e3e0e3838ea17b42f409e534d8592483a9a5c2c9049d1bbe377825ca6930a749a3c2ff268b0dfc1ba534387aa10bc20c5341842a4cfe16b825ca67b012c07a8086a07b40f4215533b8c1a4ae299cc6a90dc94cde16680ed21e94cd6851826c8f9b119432d87ef0f994cce29e81a0a27f075416c913ea66301940e99104a65f0f1c1e48372a65b03dc057532b8aae143a994c1d1027d479e2ba846923cd4c9e07a8088a64b01a42fe82e7812e18b410d82e704ba4b7696e875c85cf0b9c144877125bb208432d42e785ce4b7432d5323a4661ae2990c829102618ba935c37d24d54c7e092898a914308fc11c88a0a63b0df436a531b8d4a1b8a98cc6af0d114c4e3249312a62f013404553158b92179297ac1470d5e4bd426e855b24c61442989c3f90bc91f4e0ed9284891f20a43e9848ea6231abc283530f8ace15fc2a0530d87120efa985c057016d4c267dc8d2508623f02983ccf71ed610c47b64767900e1d9c13f53059eba3dbc3168f74a60715ec2d753018a2a15bc90d52ff8a2a427a97ec6a50dc94bee05182b0a5f3149496452f7903220d435c52f58a56142a6f3cdf71bce06b46a752f3a23207e2978c383238d4bbe34a910ca5db0c34975c78b107e1aca974c09900320274014824d05814b9e2f392e5900a1e1a971c38125c3026404e82bea5bf0bdc092830ca5bb1fbc88252db9be206b46a3487d824a21f296cc03700f1150e2bd8542a5af20a440285e4a5ab1734344522fa45e18c2967d2cf0d694b4e04f809d0c7941ce8398858a5a31acc967c705107d4b362c785c2a59700dc03d9121104d4b2635086bea58f0e041e852c58da60f42961c801103219a42f34ec79b3a06b476352c18d4214b435f4d95835e365295fc2db044e09ba95ed0bd026d02ce02b80b2a57727a44ee83f913a908be84c8819055a0c42116c22d045e1a2295cc21f04dd119e25383db08421f2423352b780ce085437652b589560f6c959c5fd08414ac62fe841ea55f025c25487faa55b03b40798c7ca557057409e52a98c520a72953c6970db94a960ee80e4a32303ec8c8485390a620ca803d0070d690c8e0368322a54701748d952a1a50a039404d8378a5334a641ad529fa2163fd294cc6a103b64a6294ed1f308314a6e6ac815d1a814a66107852525294a5e0aa81631d294a561a986be864701c4284431b8636199c1914e2385920b34711476b8c5a1daa949c53d08c54a4615191f6a51f18b4232528d8ff2211a944cf6125123df2945cf671f164a2607884ab21814a1e316865ca50b027416e80e4a507040c0848d42a18301948605281854649fe10d8286a4fb01742f9824ca4f70174019527981f6062c0435277870202ac15f5275858e085c1508288a4e7038c069826f003a0222931c4b924c5437e0e290df027949c63188383050a0dca937c523081549b683787a6a4d70e5417f8372a4d3094c7b452678b8e179a42ec5ad02631fe442e412b8262006c095526585ba0ed2931c3e908554986401881688271b0441444098812007c209525f8d161b5292ec2f70f160c2a92dc57f0ace16b290fc643243d496634686d4a4af173c92ac4710c71494e0a392518d5e1442927c6af0685493617b8389063d492e41488130c65492635781470685491e14a904ea48b173c31c524387060dd2920c57508e2156a91fc749108d) (q (ReplayFast.packedGroup 6 0x9ec4524e5583a242fa729c8530f29393e2168e4d802e00942054e49885e344a71ac0cd002e02c2713c0cd002e02ba710c2772695380684d907c922f009400b868d081d240e48183f9122d37be354935e82134f0c0844ddf8cce0c32085c835213241f2084c06b00e204246528e55085a042c2dc8e53086a377c7234c959bd632546fd4ddf80e216ec6fd8025002e162420591e9093a37ac64ac1ad1aa9042e085810900d601c4652806f1c36377c7174109992a10c421681091c05377e13d889e821310b464a8431086601bc0368061004a005c7138e5d1c42377c72685270b8249bc8c08e0126ea124470780ef226e21848ee8e590076085438591e907b637bc08486f09c4f162401280170b7216ec7258dff081612748f48d59035a37b264ac06b1956389c3398525195210bc64a8ca29c4f042c0358cab1c4e392471a8c9e9c9301b403585bb1c7b149c0c94e3582a201ac0378c9b00e201b47118cad192e17f40c689370d56184c341850c9c4f01ac713842f1946325443f851b12753256035842d004a005c2c485bb0816325c24e91e91929389e0358ca90b7201ac9d78ca89c2701ac0378c9b05ae32b22d8c6b30fae20ca085c06b0b4a042c3398e130b62327c65493af031a325c0a88e2380da01ac64981c500de326c0388ca500c232746568e2301e612bc2fe8e250842003400890c09c4b1ef4879904321ea002487d45b19c261694085807100d616c468f88691a71384e2d28673276116c633993b10b61309e3c38765050116c69bd8673021616c4037806b184e33dc6748d250bfa38d430a934e984f061c2d8810b00d633c40378d010ce6005c011824d272e185471a48838b92190c2f345b1821619cc44193b100d616c43fb88370e6e059c6138e131a4606046694e13830e05fc66e4c279fee22124a2c6830cfa1432441c10b110621a4431c06f00da01ac67b8cb91a4a343410a81c5095e17f413b80f310c64d2a441c10b0ce64ec4037806b1a02345c13b88988f8b1f1441e410b9c26042c7138869830e4dea085ce2508664dbc08545f985aa42fa085ce25086610c47098e270ce601bc0118869128a042c7ee85f90be6480a434c06f0046185490185f9a6e622a2085c4af0ce621a42198431085a0374066806f0bfa17e42fd8f7b09aa12447b38f87059a042c44293771105042e0378f6701e201b47448c2700c205440bf8ef5038a437c94582f70216464c1864e258ce64ec4339807100de3e047128fac9c6b4dbc4a24e31a1320c42709c6731c264ec40388e2f00de386c712c27b1c4938a624a8d549c4b4dbc4544e1d81b203349d44e13885a10c4701cdd31beb009400b868d081e2f326e9c0dd019a1354240806f002e008c6e98e191c9e38b425780f104f6380c7248493092a1b5498e8d5306fe02448138df5054e091c7064e0380de38642fe82d7095e01b46eb80dd019a135424080db01b201840108023012e0f6c3e686290c5a38a414e829f06fe402c9bc81cb035237a26e9c4810922127424d8dd30da937f60c693769beb01b403080f104f60b2480582ef0ef642cc4138de19a8a07146a04dd381b20334037806d00c20dfc1be820d1ba637cc70a8dd11c3a352407781c51c46129c01b8715035a0a8c6f283691c25374e03680611ba6378471a8e031cb63574078827b059205640e28097094e376e01b90ce9ba701b40358061095e374c8f78dfd1bb638c46ab8159038a09ec04880371c79374e2fe82d7095e036c03680610046025c1ed87cd0c5218b414e8dd31a9638946fa803701d209ec0ac81c51c7b01e438693369c4f10b406e80db019a01c40378023278638ec5e48e1709aa10c42408e390922126c71e86d51c86129c1ed82d70bfa1f34314862d1c4e0dfc14e53c983024dda9e3c88526df1ae49b7883ca78b01c40378431007a3db47838f9d05ae03bc03c87110efe07d41795181804a005c8c0535ba6b24d6a9a6d34d001a10829a8c07100de4d447b653c38042005c097518fa31e0bba9e0c5f3269d4efe9df8ebd035e36429dfc1b1277b06ac6bf53bb80e201b473981551bf54ee62ba91e8a76f1a4436d53b58ade16b29d9c31705aa437a9d8c51512494ebe21685328df71bec21053ad878e083a9d5c18d04114ea60c6820ea74f1ae4323910aa74b0f6c23153a38bfa197a9d0c1cb218547a606c91e8a73f06c4666539d8f0620d29cdc31721b54e6663d8c97192b31dc0d68c9498f731ec63e81af198131ee0d881ab18f54e5606c80cd02a2083c9be538b85ae34929c3c013000a48029c2c03d00f60ffc3d8870aa6fb01b4035937ca7071c243db8418a6e74dcc795827d1ecd4dce13c937184f63cf28d3c2f7234d47d630c88fa921b0f548fa48a580e201bc0358cfd11033c9c13e8f628ce74dc49c1938511020d3c44c88a50c3e4dcc35093810c32135c39c83830b32233448e8917121a1a6c2e382f70d8a19ca9b9c6a11f1701c4036850c914b4e1c30c891c911b4e0c440834f02a24dc4312888c914309dc13c8d1691234b94185488d80de01ac00b80230c3e09344468d011e5600ec4508f671f1609f407882cd271e01e2446c0170046187c1268619111a224413c9372912301ac4488cf0911b01c444688a504b24e5c9c593951f594e5e038806b1a7e17f469c5395802e008c126807101e24e2c7ab88a1226e) (ReplayFast.packedGroup 6 0x334037806d203e0824819815123e203c471a84351d4e3ddc7168fc89c6b03c4038806f00da3ab47c08fcf1c5b09ec1648e549c3b01c4037806d1c3a47c49a78e351d5a3e040aa810321ee1c2439491df1f9e409c80f85bb06c63f947168ed69c6b01c4037806d02c610d47538f77020643dc3848729204e01c40368ea700de3ddc8ef8fc9203e16ec1b18fd91daa38b60e790fa9c3b170470e4e2981b203348a94bed80e22fb4780810900e201b45f68e73020601bc7798121056a4eec87b82c90e121da439491df1e1a38a46c893bf06de4a0477c4e2982120ad45f6807102424eec0378ef321ee1c443bf82c904f603c40668017231d386e0818e1a9c4f040c8bf4e1ba2fe43da167c07105920b541678fa506de3e3a709d0f7059242c2631c1b102112fb6038806d17da07140e181c71cc63a8c1b18bed038a01b403881c31cc6384c036807117c210b406e80cd09aa30869dc86d497db0ad4084842d01ba0364066807100422fb426a8e1b1842318c71386d50aea06a49df4e2780e206c45db4c6381ba033421684d502be01c40368061092a127c36a8be118c6025c61e8c6909564d7a610c0dd019a10b426a8071021201bc61081b11b5e388e24f86d49c370ad4084807100de0ae470d80711c4609ec0d88dbc9c47057c077803900e201e4388877f036236f44268dc506c64ef270dc1b11b5d38660818138914b396403888a5194f09e479c4bed819a005c5f68ca7056a04240af874f0e1a06c4038806f1b5e43dc6de4bed8b4a0ad4084815f01de01c40fc81b117da4efc70983631b8a0ee46de4e1381b20084038810917da4efc0d48573036201c45db86d497db06ac06c80cd0042005c0588577092a0ae45f68e03a3ba06a25f6c07117da1b5215cc0cd002e0dfc05742b580d601c40848d1f057233640d88c8b00d601c40368cbd038a040c0a990fb0e621dfc0668017015e0a7c70182b51a11380e035807100da32f40e2810302a643ec39590dd00de33f4167927e856b033400b80af053e01bc038806b19fa0ad46768d1304ee0b2407982ee856b033400b82b5015d37ae04a821b0de10ae6038806b057234e4434c18d10cf036406688638b82082215cc06b00e20ae44318c8b172e033400b80b1015e127c91b486380d601c48f481af198d0ae6289807100da14242bd8589056f19cc9d8891082134dd443382b9021210b403586bd1bfa21a464b8e2302a214ca084c0dd0572033421684d510ce218c084807100de01b40358061002e2e4468f8cf71972347425681d307aa4e2c9848d0d0bfa10843e08e03190e466c24a86d51a42389c99282b71a0d0ae64339375057237ac03585c110d2325a701c091059203b43934deb8572219c9ba806b0b82334a15cc86700d64f34433937500e201ac15c886919490ae69ba85bd057137661648dd88573042443393751bd60ae436a4deb80d6008400b9139170137661678d04917716f436a42b980da01ac15c93c319250ae625681c911760ae436986d100d6018400b80230d7a21a463b8e13048e0244075904d22ae0d741aa904302a2374e189813c8573005c01182b9048d22ee06680171176329e26580b0917722ec03593c3193922ee653837f1175329e03593c319320a9c63b4867a6ea01c40378ca710ce3db44348e1a90cf329c9ba810900e2219c2e08dd303924f2c2de807110d22f4436a837f00e2033400b80af1aaa01b46ec815927a203bc717827b217e06b472283631bd5374e0388dfb10d23c1a433cca726ea219c6e980711bfa21a46fd4dd3994e4dd40388e3b27923c1a433c42d1ba600f46539375021201c403081eb01de0724701935126ba01e47e093c50e1212c416b88670ff5380e0e480ef01ba033426a807100da01844348dd902b24f4472b8e2f096209ec03c8709255e1fec72880911c5137d63558510910f1a9c4434dd7854e02926e9c07110c6329c7da937510d2391a653cdd302a2329a6e9c431021212b4431937500e201bc03580611ba6074c6eb8f6b26123e6c2fe80f104f64d349af4dd7885a4dd42188ca7030e149c7014ca7885a10c465384cb26f6380a6e9c06d1d2e21a46eb4ca78862218c9ba8109085a03740668ca726f6149c26a4ca7895a01bc03680611bea375c70c8dd303a6170471a8df91c5a354c0ac809126bd218e2168025002e102c43193750042005c89c84cb02124f3c216891707ea374c653424b8be6092a653c06b095a01b464993d5092212740e98ca718ee01ac0378c9b00c232b464e92b521e64cda9eac091012e31dc24b8ca6a7a720fc35c53d180de01c470d82c91c5d4f3e21693cf004a005c265840aa79f10b4038886326ea042406e80cd00da135424888691bb239440e984a900e2037406684d510d212746aa86bd00d601c4652809100da37640378e1b00c214cc0a8935f1c5d218e038886327954ebe3c5831090c710b40359375279e327c0359181275e33a44318cd2a79f10b48c0935b11314f369e18c9ea7974f0c71d53af83024dea9d4d3971a3e10d47da5397886610bc68e537983ea16ca9bac10926df15ec191535f81e209ec16487fb21821c240018078a69f319421a8c58a51717f49a051ef8436093a8c9c64b047e0c447c3d2e50bd93c9e48b8c5c9deb0b3c8694e5d9cb203c4038806f1e4e36bc01d8e5b854e209c89080789cb3)))) (q (q (ReplayFast.packedGroup 6 0x3bc46c493c11c9a03a476c84811dda09f472d441790c2084412a818d0496042443f841701d203c46c54417885a3934248818d02a232e401c81031b16105c9e08edc997300e408190f704f60b2438487110efe0bbc65c8d932782025c1ed92b71b0d32e608190f70e121ca48ef8039082e0a8c0d793c11dc23b6c1b78eb490ff218412584310212084412a818d02a2040c77f86bd21ee09ec16487090e521f1c4548bed23be394c78b84af27452186125843102120544108842d01ba033443085bd09aa126c24f887f1c3632e2430c24b086204240a888611c36331472b8c3b1a370ae436a4cc59c3610c465c8e1b01de3864821870f036244dc9e08d9a997306c46dd4861849610c40848151042210b4293886110fe037406684d5092207140378d1d197206c46d44cb980de346c6628cb89a3b12bc2538f889a37024404b8db0998b01bc16681b11b6532e6077803900de018487a870d03624f0403c827d1b2d21fe03781b11b59218606e80cd09aa0714081806f093a12547bc80971efa3d841669288882f085413c809101d244dc384872921924adc87d8417018a0972108c10904220554090806d00d621fc43048d3836206ac6c1487f9c6a4dbc125887f042204240aa8255024201b40358673110a064c65c8673085a10cc2188f2701ba033426a86d500de38a424d83c706963dec7e5831711a532e606c80cd07920832644c56f0b6521fe084821102aa092c2188433020601bc43f8fa91ef63f7487b82c9095e17f438487290f8e2fb48ef8e530cbd21fe1258211086610b4037918126e62262108c109042221fc71a82b780e201b4284857b056d21fe0ab812100da01ac430486780d631ea167c49519110846084812100da01ac167821110c3064c43c482f85920f1607990c0842301ac0378d0104aa38d410883c71a564ddc18b834b119908460668e3504210b3e035810901b203340a8815319ba0b3c71a820e859f38b49bb42b581b203341034255821201ac12a82b5059e05540ab8d22859f0ad4125806d00d632e42198e9c856b0424090825526fa0544433425584aa0ad416787330f82092c0358d1d07aa01bc67b8071261212bc95942cf80d6095412582b5272e348c21680dd019a21842e084d5049601ac15a8255272e348c43085c1019a01bc67b806d1972042408191df1a362e4406c882f190e0b3c24986d5078a0832417c49f105d21860358255021201b465c810319a6071487d482f8b821b541e29026859f092c03582551a42129c04b848102120ad468e804707aa01b465c810300de33dc5c8806101420b3c25186d3271630846868cc501da072c38f42b5821201ac03682551972040c0378cf71722092c72b8c87007e393c24084910936348425383db059e1cac8ef82b51a36072c9188cc4859f01bc0358cf701b6018401187bb216637ac2328d070c520a7414f80a501da343215ac25500d60424036888d1971095612a80f101d2092c2188f9b1cae36e212ac10904aa092c218806f056a3dac87b8f9a856b042401c825500f24f049ad4255856a095438590b30e121f1c0848039049610cc21680dd01b60334037806d0046395c1678e831d3a359c2e084d50902124474f80a51d363a3c25785fd059a196c316829f0c520a7474542cf885a245c3848729021200e412580dd019a01bc0368103059e170426a849109361b5487d813b017e031c0e5882f1da60d8c7d9482f89021c243d687b70e1601bc03083db08c61084378853504ae47a476742cf80d60424090806d059d095638487290e16042401c824b08660484216806f00da01ac030819110c221fc7848e9d1ee2371441781c502063f0c25383db04a922960e2888d820643ea12ac2550de121fe0358109024201b40c8842d122e092c21980dd019a36f426a887f093a3734452857b111a4f1a6e6ce6d0362359a6dec10900da16f42dc86d5114a39b40d882b91acd229608487090e52040c4528f0b17db074c87d48a59c4e042212ac2550ff50ad6125843100de3dac388877f0e121f1c86480db00e201ac01193091f3612bc2fe82cd04f60bbc869865b053e4aa47c9424b82120364066807100de01b415a8bed04963db474c8155114a17049a88fc11f3a0b3407890f70e221dfc17983b704192296084806d04962fb40358121059f065c71a937684970ad4084842d00da009400b8e1d1c8a092c94b840b00e2395c6de80e900de3d8c24082cf0e1644dc9e08f38859f03a4038806d1d2601bc7b18039216602949e081af114a3ce476882a5059e3e3c8e7836f062e3e92125ce451c3a2fb408482b51cae092a6e2c025002e35ae248840a8497092c2168025002e102c6b593c1114935ae248848102060554078803900e2036403c87090e161ca485993c11cba0b248ef8dcd1b8a35ac1e391bc9b9b01c405281af1bae0a8c7288ec906de3cba6b5c07100c237346e481d3255d092e078803900e210b4037806d002e008c7438ead04f6058c03c870b0e2242cc3bf8e571ad6396424080a5053e0a9c1258e7c9cb301b4038806f1d0e0b240128017081a17cc17782a71cf9395e0668017093a02c272ac1d3026d3946038806d1cfa3d2c08191de9c8b21a45f64e1d97da0ad470e81089c6b16ec1914e2d84064d8270ec0711c6a38741e383c91c5938d621691bb269d38b6038842d01b2) (ReplayFast.packedGroup 6 0x31ee1ea841c98f303e405a4c63854245aa377d3870ddd245e35384dd0b32141a481c059025d234e4698d951d812206397813c82f305e422c933c90d7085416a825a81eb03d48f5416b809a04340b5812890d31764019482f81fa431a39ec22720d51c6e440827b194d1c5e07d91d88e0f12ec2ab85a2859f007c09342b9852a0aea15bc73d0341095617b87068497192480442118b8e1ad441a88010eb61b1c2f241098bfa4cfa030c0dd019a01bc036842d0212092c108806104aa10cc01c84311d123aa472b8d6f1d2a03a413d82b709aa120475985fd278239fc6eb871b26810ade036806100de0844125810904aa10cc744806b1d2a09ec090936f1d6216ec0c98e7502be21aa12ac06d00d632fc2178cbb1cae31e415b832300da01ac2dd81b119610186036806b0422095412580d9019a018415c82cf0e2e4eac6584717885a037406684d50862240c0368869093639c2167c2b900c20844125842d059e10c44178717122e1b54036857523d2126c6b481ad1cc1245e38b849f120710b4218882f0da91c5e21680dd019a1352167c211021201b4035890304220ae4030806b00da2e0c21680dd019a388c26a42b980c2084412a824b021237f41678431057201ac036890319610b3e12a80611bfa01b403582110496042416787171961240e0d88c788e2f01ac108806d18c60ae463c42cf807201b421680dd019a01bc26a886909021c5c72b89031cd2357c9e080e91cd6399c13e82a705920b3a481c06d1cae01bc9e08903122e09e413e8e80922f057c077803900de01b403c8709219206c46b1928b1ae5240e03681b11ac11c5e036886900de39c474280ef02be3a44755827b059243dc2fe87090e2243243bf90d3109a3a341b08ea080c308441258109085a1c5c2188061117620be036891717bd01862dc85c100da018441781c3038e072473283631d4920be0368e77039e075472f83631cdd018621880390b721704036806f00c220bc7388e691cee395c2568d5f1cd60244074827b05921fec384812500f120be21885b900da03bc0af81b1105e240c15c8d68920701b403780611cae12446b18d711ada12b404b8e131ac920be066806d004a005c058926f1ad11c5e036806b04222e0c45d82b918f201b403582110b82318c658421184224d840844417842a3882167c7171bad0846125810904aa084420b82cf120620ba43fc7010d7120be417818d02a221fa610d28d0b6521fe037806b273e00fc050810300d606c46688cdb255a0b2425383db10fe072c0e88cc119aa30843dc92b519c1308603580611bd60dbc667487f80c206c401f80a10122040c03590db10fe0c5c6f58cd5199e0dbc63d482f831a0544081806f00d6395c6468c7d1902025c253882f1909240e167842d1b8921962ab81a8859f105c1088255031a0544084824b10ca308466f82cf085a037406684d5092a01ac48184af03623242481c0dd019a135424a81c500de01ac0d88c81190a0b24079936890cf19e433a8510859f05440c6886519be0b3c08185b919ea323c48188670d1a22ea647c06b092a331425681b1191d33160358cc503623212662c10300de01ac0d88c81198a323a433c0cd002e02c44334cf5838a01bc0358cfb1a2234cc16480f3095a430266fc2cf020610b4066806f00d6005c6668cd1059233d42dc8cdf03a612b486092ad19f312540584cf580d62e1c67a80dd019a135424a8ce1095e0d8c68d4cf581ba033445d84d51993124c36a42cf820601ac16783d519ea031c25790fb0e621e7467c8d0319923382681c06b1a313326037806b1992340a67cc06b1a59332618b838e859f040c21680dd019a01ac66b8d111a4e071407983b9223207e42d281b1059e1352610c24b0422105c4328255031a0544084810300de01ac0308c211992129c1ed8cf519f6335c6888d2705920714079939a99eb040c037806b00c2011c67a8ccd19a2335416481d123be0c5c86d872b255a1bc46f58215199e449c6654cf5808e040c037806b00c2071467c8d0f19ea477c18b82d50e56436c3788deb01d608546828c85224e339a67cc10300de01ac6858cf905960f12685c103105d3326037806b00c2336c67f8d151a52071407982c9062e436c2578d3c9843092c108841704aa06340a88109020601bc03580611842336c67f8d31038a0f54023887f1bd6342c1b781ab1991308612a8211082e042461082b91a3920be0e2882e9a3b063443343c5838a0f12433c36310cd32e612385f49843092c12a8211082e21940c68151021210b406e80cd00d6308465c84d5094615d48f48c7a9a3701ac0378ccd19a2330495682c903964da265cc5bd0daa01ac3468b950946240a610c4a7020601bc0358cb9184216e445d8b9d170e2e2c5c78cc583a620ba610c42d01ba033403584d5093e346c0e28d1d198a03cc5c78c209a3b01bc03586d517160b245c74d1b80d62e1c6104cc5894e430265cc42d198a01bc03585b911762e745c38b8b171e2e140e98cb8998b0374066806f00d6135424f86d5170e2e2c5c78b85038a32e607982c9218521fe39590fa90c341142104417842209540c6815104960424216843110c2105c72b8eff00de395c7788bf90206037406690f70e121ca45f68f150b72135424f8d1a882f21841258431021200e41088255031a0544216806f082e)) (q (ReplayFast.packedGroup 6 0x47363228fcaa37b08fc8dcc2f7061546769d786cca17724448164fcb9052204c7214f1586fa497a742c6c31bfa28ce3218a32922300c400f89109c87172c327862e9b5308fc97d4cb9a4ba1b3252cc37d05fe0e541ba448b908e1f542454a3594b2192c3248a3494b329643268b209467191c3228a3292230fc41f18cb88abb17d4310840a890f121c2b2855d246e19d4371455d9c8611b4243856521760dfc92f86cb0aba132c2b7837f013e2cfc4888b3b167a1a4478a8b370576172411990088abb121c2b78e43090e15942ae837f24be132c59e455d9c86121c2b284cd0d92132c2ae481d80c2232a2aec291051a0a14234846d2176027c22f8b3f12222cec34880e5006636a47e5855d0752135c3418a7d1c420bdc59b85c9103a3a92721c48706fe3a14721919b8ade15c45854e85890e3a141bf856f0ae22c2c15d82bf09a6463e02a80b09d0b121c22f828506fe159492f916b1d0a46062b88b12a2ff15c4558516b8ae22c42742c56f0ae22c2c58a90c30d1a2c347428ea4a1a70bdc869515b83ea45828a9c6431bf944e61c49160a26f1e5459f4e438ae6390a243c37f090e156415d82bf223301546994e8b87123a2a86fc64f1d413a1e3a5837f209e067490b80a1057d39463228643164538b635685070a22051c30d85328a9f193c77844878ab2121c3468e2d246e153c7284e658d261ad2728c68d096611e41f886a71ca138b6243868d21860a44146855906fe187c91b86150aa239945a88b4f16762d243489119157e3a1c7168a8303d60bdc35a90df13d944660fa8e2d96a238b4310851515e9399630a861f050a117c88c8b131cca2d2a88cc6c308be44643228e651bae2ce4331862126022bca88cc45f162a2c2c58786350c42205c571883725fd437e1e7883304a60e0c3c6831ca1a708cc1854e2d9c5a424a861c573246d42ee27281a70ab941ae11e9266a0cb1a04696502d896611e2243c2850ab2117c2438e5d263640b46cd8b4f16222d242e386930496416e11e89eca05b4c6c5a18b411cca2c32736c3ab0d521b9a243c2850ab23f3c22f84dd205a366c5888b510c921b0442387d51d122d3c7368af507f2121a816cb0d168e2d0c73286c10c8a2d046eb86ab0cc6141c30c851324362d12732c6451cc93f3e1f484b908f13f2e2ae868726893f0e8ad885e9f6706a48dc4d1d9a3a1b9a7d4c64310313e9653d838916693e6e17f83a906e512661bf82bb057e130424c919d08fe19ec017904f1f270dcc0f081a89f131a3491b4f159e2a090c15d4f7d847a3de22acc55906fe125415f4f798d863d862e486431e9740ec2f34f3b85ee4e72793c6431b293c560198f0b815a0afa778c6c30b92190c9904ee18126024448f92bf0bfa35da4cec1f503de267276ace630d653b4e260847e9da31a9c3444ec98702497a760c10f024d3ace03088fe91b3018446c4e278712389a758c3af099a4a82755c0fd01110b3e01782ce9d530bdc1874ea78992039274fc0251d3d3a9632192109d47051c67a4ea18d320e2436e4e9f81ba11fa74ec6ab0c253a6e29286a10a0d19b64228dd70fbe19b270dce1b10b13a6629385069d2f06ac1df4e9186863a3e0ef8e8d822a06a2745c78520f93a263608dfc9d0f0e549a44e858d2239f668c88169bbf20643ec883520de377c35a4e7783ea06fa737c52d025539b635085290a0d39ae1d483429cd31e041854e6787064d12732c5cb1bad156626085589cc738c441a4e6180660c1c72fc4e10d11397634e86e29cb7144c2844e439c861b8a72cc14b1caf138408f4e518d120dac3734e4f8afe394a726c1f50786444c35a45598ab20a441bf8495058639343468cc89c9b11fc722c01f0499390e33a86d49c830dfc146809f098211fc012802f1c82124c826867b099a46dc9a24e4186de06a40eb83ce922f108c48b4e3780b20b0a71ad0650d7138b683285b28ab315d42ac923890a7214c35946358b96193c31a4e29844217d2085c10b1fe9389e9198ff49c43101c12285f49c3b38dc72186d91c81386e41b8794903b207440b4e1983ae0392709c7d920de41f26fec819222137ae03290de9baf1b0c9254dcda43a427a6e2c691201125c60f889709b7b01844784dbb8a26245a6dcc1f5037136ce34e86e69b5b043c0974d8b83ae08322acc5590aea11a404f837f0daa362c2668da89b1719d46c54da9851a06940724d9b8d86190c2e4924a9b2b1b046c9c6912435362e03680710a21360e0fa8c208f9b12ac3e6441180ba10426b9c1e723b535c6029812e9adf137497a4d6d81224cda421c1d310850e4e1688392808301046eb4d69839e4cca6b3c4af256135960ee91cc9ac7159c91e484d81e62132425c4ab1095161e0ea85869ac3159c8164ca78452329a38bc18b0e2d1c1e0f187069abf078c4324d3d87122092699c0f9016134c60ee91bc904f03a44134d2d86fa416a695c04b264d34a61a892c08aab078c2aa4d278bfa1bba336c66d0a8d345668a8cef04f63cea68ac27704f23452498c6c10d8a24c268ec68106e5346e11f82b09a3320dc35a4d0f843e09b2685c2ff0681340e11e888887430e8499c4cf58a56142266fc23b0c96499a662c02d00360932390c7210002003494e4cbb803600bc2074ca7864e09c2648c21f04e1323e07886ee991b42ec03c4c818d0e0d1263ec3c72531) (q (ReplayFast.packedGroup 6 0x8fc9254e7d947e291c2be8a409c5b2cb459a857d165d153e8c5854e8fcb15ac2b78b2a8e031c0435a454f890e153c3f2848725a9375e349910c8fcb117c23e83f107c6185431085f5253208cc3f28b3316a62cf45898b4b0afe191485b47e58d861f943ca883521321f8418586711bae191489a93209baf2c249878b0a8fcb1b0c59a8b3f162a2d3457c85670c8a1a4c28a921a8afb1a443218e7d1c85153e2439299090e153c2be8ac315822ae434887e49b9b419c84947e5890e2adc2b3864323d115f632186c320a6117c2be8b3316a62cf42bf8567216e211c4228b4b0fca3fec9878d3d09ae38b454245a785fe0dea2becdcd08be414c2d3856b0af9207e1c491a68afb172432186c31bae3bc43ec82d3106e44dc3ec88370f2a211c3f288190f4a1f6483785f7221a199440f85410afa197a40fc81f0f36199433386950a82151c186913f1d2d373632186c316562cd4420c56f1bf91b7e32190072629169e32186c30b4e4bfc5a68b390d2215fc2b3921b1082146428a8389131a2bcc7518a808b4f190c5958b35165e373432790b70b4e3bc22a7c4870a9e1b0c8298b2d168e2d1455d8b370afe159c97d869124361b7c28c85150712262c5788ea314fd4bee3238559147d153e22f92fb0c86153c5998b53167a15fc2b390b7264e2d2a2a7c6430a9e4c8499293278c861b0c41488050c363de498a823d25754c962b4856716154c865848b2b26422cd22a7c6430a9e4bfc5a68b0f16724c862b68e88a5ff190c36186930d6a20d440a88191c86159c59f454f96122cac59a8b2f0ada153a97dcb2d168e2d1459b8b0d0ace19147444dcd8c86373472150b79c8642dc94e528d8c962062944d28d25114bd636981a906f14b562ac9288935b08fc11e89aca56f3a7c04f86e9075a0ebc8a152b387361ba2958d03b26294abe13686129c53174c7144ff18f163fc2956c8030f4d4aa602e840ea53b193c34b86da8b630bdc2d852998966132c23d5297890e4a362ac925ca5132444940c4b308fd3b4e4888ed2a4ff121c92ec4b308f53ece0d48fb306ed440e5218b4316922a0c5a7823f0d36440a925c23913d11f5611e89c0891b1e844194487890e1f5424652358b8e3fce34990088fab15d43ea481385ee1a6c3eb47d58dd21b8c33f86752469121e24684cb0faa187c24685750faa1a3498e84870c42204c55c8ac115862afc50d8aa90d221b043239300902712342ba87d5090e188422f88130d823fcc9258b4f167a191c2b781f50d9a1eac88d89eea497121c24685750c423fcc9258b3b15ea07d428a8e2724ba2a0a925c45f0c8e1a4436086150d6a20d440a88191c8648762b78b389fe7291451e8a2303ea1454713925d1415204e5a88a47167e2d4c57c86c30c8e15bc0fa85150d9a20a43ec93010f561e2c40988370cc60f0c31982a11fe51f5624684cb0fa947ae41a9099061619bc8044dc5847a26ca3eac48d0aea121c22f92810faa1a2c98e8dc5157e2aec50d927f157137166e28d929e4f28fc2a78a409b8b1b2c2b78b3b166e28f411f85c90c32179c9258b389b271b046c98a4316862cec32581f50d9a1eac88d89ec9b271b046c986471052204c72191cf2439364e51f8ef10c9e47aa3eac45f090e12349408d931b8a117c79392890faa4a345a747d58a261b042ba845f0faa2d0c55f8b3b0c9608fc98e85190d9a19e44c791cd0f1646e454147d58d82191c41488131c86473c2898b4115762cdc98e85150cf219d43ea8af0a5134a5c5a18b4f0c963652793ca3f148629149448f269b2737146c985130d824a2494c8b4316762d3c32581f50a321b344c784dd0f5647349868a82a533364c944928d0d824a2e3238dfca513144c51f8a43148a28f477885150c9e288c9448a409b27364c6e2c6cb0ade2cec59b8b3d147a08fc2e48dc49b271b04945929916862d3c3258d92a5334a2c94bc6471b2a4a368e78b44a5171b0451f8a43148a190c6c9528989ba28d2940cb51148e2d1c59f927f847e15bc7bc4c2183ee308292ec2ff24b949be26e9310a4bb497430a84dd24c64c4292ec68d0a6613746b786af25a9492e3ff88091c853cee79d8ff4a47b1cf4685523189ba473635781470a1542ee343837a946b1aac3eac4230a0d1236243848d217639b498d87d514862d245418a35168608fc2e38e9ba5ce46e2742c2f7146748c43c3830a8fab28cc73687d51d0a3a6c2b891cca463172440285e6a39b1b0c3ec906f0dc61a7454291bd14893a6e72e8b129d0b39745a247d594661b0c98d87d50b923a142b887d9106e1b8c34786b49d0b28bc5878a71047e1a6c80447d594661b0c5868b4114fe15c434d910c891b121c85d848d090e466c2b88b15145e45ac7e78e850faa2c4a742cb0d047e17243658dc48fab12cc23c83ef1d3512362438e8514862d44588864d091a187c7448b4e891b121c7428a431622028c5a8845f1686193436088470faa12341fc8af51d1218945a74e85890e117c3618e850c2a187c91891cd0c8e206441488351026390c3ca8b4aa39b1b0c51791cd148148c630f86c3162a2d4c5a686450d26187c8868b529d0b121c742521180aa02da742ce8523b6117c51986c31052204c7219211239e2d1490ec6191681484652291eb8c322902742ce8523b547a6361910ca3bf0bdc83151db948e2d1c8e7c23f1ef1) (ReplayFast.packedGroup 6 0x164e2c986e2874b0e941d180e4879b0df41e653b583ea4ed2a2cc58928af2bd428a8b3aa8ab15fc4125453872a0f3aa28c0510115513e04c809f0945513604d809f0ac1512e0a5850d2816142aa10c14b0689507ea0f9420a8931abc28654478a4e2512a22c4b309a950bea178a849bbb174c6ee544385fe42829e0c6af2781510681981730a1150fe0ed9264a473162491c537f8d26426a6eacdd519a64dfc64f54358a4e0d7272fc6ab1cbd3e4604f94349e67168c3838dbf83d20dd26dbcdb71f2236fc1528f3c9b6f3ccc15082a71b6d3cce6d182a31e6550f61a0939b06b94c6626e9318a2cf459c2af4479922211e29e5c0cf279550ee1728282a87329641ac543783be04540a751bf81a246fa904c02d241150d61f1803288fb11f42e883e30be9377600e80310ab932fe65f8dff195205646ee4e7593ce094c59c479f8cba20843cf4cbfa86632fc0af8e74a867054c0aa8cdca8630fbc23b542f94fa145453647858f0a0c2a54ed085104a2a72927c1472142493ca16c2df04dd502e25e842aa49b1a64926513ba37244ec9265311a8164c42a15c53327f950a6356941f0d11509e01c807aa6b319341594c218ada3082686cd0d19d24d64791542584720b941575423847209faa10c6af1cbd507e180941ea2fb015c8be540f86521a22686d40f1a19507e1818032a83b12dc26a541b80c22252a0cc97d0a322bba173c2d705cd4d7e033935ea82f15b42d954159ee23d1c13c8d22a79b26449e68b3ca8272b443278acea82313bc2818192a81f09f413b8cf6a6eb1abc27083030d112dae9ba8b5296c7051c8e6850909be10aa370c6e1254e2d8c2bf8b6aa1431abc850540da6221abc3438340a817494c2995369a6d22b0254ec697153934367af93591a191c860348720a8131e4442c54078222044c34453e1a7c23a82a02c25320c5500e4ff825316d5386e70d93b6a36f0e5c8db54019446146c4af53ff95ea146c4c753fd8a1a47142835243847e490a45ac06111694fee06880cf07693cb67968f490c5a3d129fcc4c509a64a82317c5c90c5d4fde1d592fca7eb0eac8e353f38d821b0c5a853f187120ef26e2c23f1b894fbe1cd91c6a7db4f741594fc387123f0c75053eb966615a458953e9875a1b92318c5cb0c61224644885e690d31aac34485d78bae21a2429c69110a516c634a85b0a7cf192c3218a42a01f0bfc8078d0aa7cb0b944f347d5847e1f524dac23d1369217642e9084a7c734f49f0d08123714f7e11e8e84a5631b0c95853dd8eee201a9edc6c50d862d729ecc31121321cd2753c2530c0112fe25f8ea6a7af4b9c18553d581f602329e8c50b0a1a12f42d153cf80a604b29e6c51715ed4f2e07084d4a7930e0c39c53c78f4a446a9e2c4bb08f54f0626f8688a77b1cf49ddc32b06e549961bc926506e92de636086c316f14ee625d8478a76320ec4078600a75f15ec37153ab869649229d1c57b0dcd4e7e83386b2a73b4e74326864514854e765888647145d4e6e0a39040a72f0074018840aa7172b8c2b68aee96cf1b0c5b353878d8a1b0c59853778d2a1a4c5405375967e145457c537385ee1a5418e5369a6d22ae29b7c2e507794da628a8aa890ef018443b535da69e0dca54fc6910d2a1a4c54f535b86ea0ddc04e934ea6a3026c04e8376a69f0c141838032a69b174c1185065a0ca4d321e6c39b079948a641f9228a69b0e6c373533f87c611e299bc68d060a174c3444c218a2e3082938c5cb0c9e49c49534a5f94be19143238a3694bf297c3268b28a6671abc685532784720c2a992c23321c94c8681b8246a5ff1e148dc4b678d821b145b352fb85fe0eac1ba52d585fe0eac1b952b7847246e294bc7a5078544de0fa9137037d48f6935839524794a260928310a4ff0a9c1885243a3d61e52448c6671121476e73186b8a39f07c40dc51378e8a1d2c83786cd0cd60c326dcc56f1b7126de11f823d136d44d609281ef1d152da65488acb07122da2881c23f047a26fa5acc56f0ad62d6285bc07702cd403e39e8372a00f0de41ba82dd05393c9e11e89ba936b08fc4da4ef185ca1c02769c68506e53a7e02d840c964f1a443498b269c031a547004e7d847227f2716c835024a1d0c0dc4b1f85fe0e9c1b945598ade15c458f448783ea4c321f8c48725120fc224cc57f0fc621646b1909d033a490a1f8d27f0932121c5988b431cfa15ac2ac8a43047e192c59886c5096611fc1f783f11c5939f624c8b43252e290c3258b4f090e39f45a8931b1cda440a73eca430c962cc43628dfd0ace4a6459d4e2d8a9e32e454148098712403a24cc4990c3e4a5c24c8809256618641be925f0aca117c71691da90134a5c93f8499090e18644044d9385ca403a404c4b3256e1b0c22f8e7d09961f947938647108a20247218d93157938b679386471c5939f659a8b47148e08fc2b58f789c5b1b0c8ed8fcb1c59390659b8a3d19be279a716cb41239e29022bec6450c862c322a7c68b05fe1a8c3444499890e153c2be925d09323b4a714ce29053915f62a7848724fe1264265857d16662d145228b3d0ace473a2bec4870932132c959837d0d863a7c829809f08be12cc266849308fe4c7401883f10cf619d4720839706e60dd4142873d033a184c73e8e2d0c8e19b42b38b3f166e15f459c4e4186fa039414e839906e5126672084989d2f))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6a5f8c5130d1a19d433c8bf717e205dc124804f049a088428686d10896535e69582be975734ac0d88baa9c07144c36780fd0b86116c69580890036380c5d354d5847a28faa69c68d166e08f44f34211824a084434589908423534c4a9823d042253544c6861b12fa14541fc89890996260aa6ac677246a190c32594d48423254c11e94d7131a1a4c108867121c9535e33b861b12fa14544c4914713261a4492186df29ab257c915898ea9a71a3498f54d18cea19e42218506a29b453481354a98c9652a226dc29524d500561ec84db002908462e386930d6a084441a8309100217a2a67c2d705923112a66c2c904b9532e009825c991b17dca5a860d00ae01746298c1b176630249a080e91919532605582c2a98f127490254c583a22232a61c5c725ad53062c885c2a5630fc42ad4c318c864ac25bac6770c761a2c6188c1f18b63164630862d0bfa2dd2a5fc695246551c62cf86e29f1752cc7c586750cf251c407254bd8d161a34a5dca45047e2d12a5cc68d15e152de28a8b36a96b1a348bd54b38cea19e40ee81d90a1552c659c8519131952be33d86d110613e2e33a86791f1524a60238928a95b1ab41a44ea78d363a9a884d109284541960ee81d720c952ae0878d5e8aa70b7c99a43ef87de154c23f54a9847e2242199c6890c26428c16f833304d9529e11e8890a83f507c01954a58d4e168437354a3897647f26dfc1e31b7d528626e9430a93f15d42ad4cbd80c601940348cbca93b072c0e18cb0a937018c07882c722ad490e348864b2485526635781470a194ede2bf93b6a6d71b4c15f4ebb852a0ddc1b986850236357c31f4eb98baa18ea6c6cebb1d723632828c2a701da414275dc1b11b1935de0d881ab1aed349e2578d269bff0a140ce83769b1f4dac9864be981fe170a5d3cd8f17d206c45d34d8f835e06ac5d44d7d9afa06bc0d58d8e9afb35f40d88eba9bcb37946a44ded9ab237b40d68dfea92f37a40d68df89bcb37940d68df29b1b36340d58d7aa91710bc1ea821b095e40fa6d3c2f105e60a8413b8da69d7306bc75c5321809e4c824a0c941047e230a74ac03b291532de65b816502b23a5265bd499196d23a6a4b816511d152660ad8d16a92f33c40ad8cb2a92b10cc79c549384f6518aa48c5350351523e3be82eaa91b181c344548b84fa01e2a44d4890e1d380e6af81e31c0552263ee851ca90f00dc03d533f89664cfa6bcc095012635e28ecc0fd23b1521611382db04d92b56907841b134b0034009824e92f3269456a81f112f126960fa81ef1349520e032806706414686190948300ca46828f5c471240d22468f58663112147ae8f586b4a71f03c49c7807c8db71a4c32786daa9070c7419081d121f5520635386e30b3251fe25d8476a8fb1a1c340850aa8f7257c28c8a3ca8f312cc31c485b901e216aa3bc5711d1151d61c083cea8e708cc161513b80da4d6c08a8032a0e71a6489d4c8f8592323a5b8c69920e62092594cb710c922ca2a38d1ff096a141a870c1d7013603fc870514180c64502a37d0a304e1222e04e8099057a222aa35c60d202d51a60e9888ca74712b49a1539581fa01ac0f49150a5db027416d80e4a04f129c1ed84189cff04546af4e2783b205cc104493b83a604fa494c3d5085e0ff2490c45901fa16e4a0e48ef81f212cc24a80b1003e11da476c5cf0c7523a60ac8e7e91b30e0c9d148c781e201f2439c7b307fd21c62ea922a86af41c40dc40dd8d420374813889f06ae249428c85130d5e21e4036806b06aa06621abd46b01ba008400b86b1118e21c443986af06ae04b49ca487181ba231c438857b00e201b467a88d8918f227c0fa88c70d5e2332463ce270d4e24a2443c56d103121c634786b310663fec43880dd0cfa0334038806d002e1abc35586a7110e231c46c88e911de0bdc2958cf5253a23b431c922b0e0e409c05788d325d9221e44f868f0d6620f43fc93b490e31abc06e8871019a036410786b10042005c1ab812d26f921c644380dd10e6214c1c486af10e1221e35880dd0d5e0d5c9bd9395110d24762578215207d23c622f86388fdb1e743f640dd81ba1a9c06c88f10646168c355946b1276247443c892100da01ac0108017025e064a490c3230d4e01b40358021002e21e40978197079215ec33e86751252386c32786d528d2248249dc89f28d6036447880cd00da01ac010801702a21464096893aa8d71a84492493b841232fa478c6a1124a1abc466868f0a261acc41a909900c241f49b0852b11e124de353807100da13742cc8510926b01bc03689098d0a19f41a248f799ee17f468f489f91ee227a294c529064523de484893b00c2189447b490980c223dc263806111ee188449a89090c9251ac49b85c70d26457aa36d16322ad51ae030861b11ed48961bf9224a8d3152c31c5467a4560a547694393839a0e4a452c153114918be321862ea62b190c98a42b986fe0ae2020c0ed0081359607b8d64a47315cc91c54658d460d3ca2e4fff85b23ffa9d9c0672765436e03290daa3f7071c8fd4e2580ca38929c9c279272543c62fe92b521e2098281fc5fd207e0422a31c7590e1e01e4002825ca743024c9d0527fa4fe08be36382ab045e4a5a93fc8190fb21e94837927f078504c62d58131210951862b487d8a8bf016c8308128a8bb14c435f5233a4661ad2a2dc12525d9) (ReplayFast.packedGroup 6 0x53c278801b1ab210cc4178c76a3e7353c2a9c17702f631dc2198d58800f001c6a2917502e604546a181cf039a356c6a883c718fa4fec2c7820a800f070c0e481c71a86356c6a884fb0a062e8400385531a91001e280836f1a963554a1b817718ee05ec6ac843302a23574a898d67000e47caa89c4af043640fca88c27b1a99543ea85808caa1b007c8d6550b82ee353aa84c5fd07aa12bc2105507842e54161508286a4db4dbc9369326a83351c407253cda79a1b86a0c851b0a2a262236ec6dd0d221b8251cc64b0c9228e26f3c519166d36366c68de6aa07171c3014dcf82ba058c0b28dcea9a70dfca695501a8f62912a7fc5050d1153f60a28196a9f704944af54e5a9ca313aa7cc04d025d1c8e3468722a9ef184c31354f583e6313aa79c01f085553c660981f3178553be08190daa5b7025496d54ed89621fea965c0e9259553ae02d812ea9d3054409554e78d160d745e454e583e62f22a71cc2503e62f12a70c1f317a1537e5cd81f31701537634583551721536e2e08532a9b306c45fe54b580ae52d2943c2d3250d53568608e2500221062a69d04f03c20dca4e7c0f9093e50724abc9cf12ad52e611982b8939f07c40f789ce92af255c0fa895081af168c06b80e4a95f063c8ec548f885e25f24e8c9ad13a1522632682b09b5319246d451678c9228826f6c571161d234e4698dec9b1f363c69e40d781ae035404f809b22cd4b6e16890daa2b70df44184eb58ade456a6f1d2db1bc5361e6c38eb5035e37c29efc1ef024a37c29dfd0f3204d4d9e17f8830a59f027404d82ff209d36260d78d88992b42648dc4c85a77e3252641c099013a0a9664182a518fe0a8464242a585460a946734d838ade360a932c37f057d46be04f809d0c7d46962fb8420a243027404d8ce49a0b027404d837f06ed33961be83769907320c67282a71a093a5e26e8562984f309c1874e8d847a398e73187949cfb1b0c32285711031380e32193de991b15bc55c4c398d96529a5f8c37f17e20a449ae4bf18066069c9ad4ba98b9e48aa5c9c09d013e46ba413c3710d110bee2cc918a82470bec091830c8f0715bc40c466f8d1a30ec8c28c3c8853183431343bba242209a12fc7830cde17a210ec649112107ce0f984290a2619d433c84430a19084695f837283e708742148bf103e6084428986750cf2142c2bd8c8d0a261a2ca5994b903d603fc1068aef06962754a17823d0ade0bdc18593670b5d087610881f3085210b43458bf10a2619d433c850b0a1a12f4646868d0da2189c3068e03043a307c07f84d5230a127402e82c31752301210ec429085a08440f9868b17e232347018b93043a0d2c1e3942f04be09ec4f7851513cd097e61c831717b50876214842d042207cc3458bf10a2619d433c850d191a380c5c9868d0c4e18342fb81eb02a219ec9b4835506264e6c1c194cf043a1d6486490430e1243dc5ed81030275087612f826304c2087413d830b24da0eea12fc21504f2097a5c9c5130cf219d45f8868b0a1a1a34313860d0bee07cc108818902a22e0c5c58b9f172a040c16b8b93230a0d5402e8313171204ec10a91a49c07144c33c86750d1610b4286868d0c4e18340c4850b086a2e0c5c58d3117270624345834b078e50bc18b8b92991b144c09086d1032e34aca6b8c0905862ea2214c1f3042205440b98171172200e4214821103e6380c100817302e22e4401c81510a261a34a578f8b191a09245d48c08991b0b141db86d1053e0f2c61b82df01e2306c03d827b291d10a65c8868d0d1610b421984350c4e312c6248c8d08524614a35805d1a19380e0f981d9212e2fc60f9821102a2144c2d2820303fa380c0b98171172200e40a38bf1086a14743ee870f00f603c461b4e0383e6144c33a86790b76142a6d3c695213646e25f9c49724092fc68a3867b0da231245f894d10b123a349324bf18d1a2eae265840896e309ec5f94a53936e39f452945818cde0c2a0f9c513042204840f98193033619d434586790b022dc40a38355150a141c2bd8bf10706394c1cd8a8696e3144c108812103e6064c0cd8581175619e433a85130a0e15ec34582f706260d540998bf107062dc41cd8b5297e31b441e74bab85ee144c108812103e6064c189868b03360d5409986950d6a20d441990990f1a0c7c1c191b928ea2ea65d4868d29aa26ca5d4c68d1d2d16065d48513042204840f981930266066c0a886d10d162eac0a383550b022cf453e869505ee4b3c18f8383079d1606346868b17e22e1c600844300c6189c98d860d18062fd45b58bf309620b5c07890f70b0209ec384889b0ff52fc634686d10d1616a4221942f0c4e0bdc98d83cf16d60e0c5b84bab8a26084409081f30a02064a5d4c513042204840f981930d9e170c0f3806d03361a3433b86d10d16051c2808355295e133c31383cf1d3a0b7c90a4ba7a91201ea5d2c1b1176907ce10885130d1a19d43458679175607cc5fb81770a1a112c69586270c1a2fcc5d482330da22fd416182a704ee26ca0f9c45b1c062eac1088d2b03e605dc0d88bb283e734ac346868b0c4e144c33a86790a1a142c306842903e606c45d241f39a56534c03586d10d162294398877f174e07cc0fa81b103c64da45d783cf01fa533c5d892851b4d2eae1088bf121d2116c5d554d78d1a013c126822104921b44a6b47db8f6e)) (q (ReplayFast.packedGroup 6 0xb24079822918ee116c06781c10e5f054404641c181aa35244308d5b08ba070404980091a86077c0f08d411aa2213c18b872e90c321840f38d4090c3078c6a181e91aa203546a48317223e1cbe3978d5101aa35241148c7721d2351ca9f886a838308a463b845b01aa352403381c122ae410c81288611a814096067950e9fff05dc0464861845231dc38f8d4501aa3524427928303c24ecc6a8484f838243ea1c9cd4f295e3562114c2291aa2076c0f281e11a8a350494183930bf3410c09c4393845235440f48d5b03c2076c6a280ef08ba350c04980d51a92019c0e0839322ad11762588d5c8727035419bcd4905923532114cd4d045235040ec8d4501de077c6a1809303ce356c06a8d4904f603546a482d500ce07044268d5d29da1de2114d54f01aa3524a8880d51a92070432f85f8844f03cc0788d450e3e31da0a4c2cd05e504f60788e9481ab089c06a8c770716409206ad54f01aa089c0ec8d4501de07946a8813d01be01e4388877f029209b4a42821f1a96351c6318d4c82930e2c11340d5844e037c06c80d5174200ec01e8d471aa6087c137826d0d5a0cdc0a483e6844f04f46a08d5d08ba31dc1148393109e089a22ecd41019e1c7c6a2845d10c12436a968d5090c340946ae8d41121a21846aa490d81be4554306826e845335746a0813d0382037c63b8393044e03bc4868d592556410c387807f00f210cc01d8d552676351a113cd4503b635440ee8d5b03ae350c06f822704de09b42fb83131aba432c39887ef1ffd089e6a281db03ae08a4113837a921b357463b81592a9a431c01d890d1a8d431e0ac813d109e03bc0e090c700f2002495e50c78726018c09e81c101de213c8a490cf1a860b640f08d50a04b037c1369485045240940f481e306f5409606f826d019e00748639155028a33d4044413d819e037c8128d412a9604f4aa9826d003a542c8635553a04a54d2aa5d0251a82033c06f81512a9e31dc863801d071609b2812d0252a9631dcaa7813ca04b033c06f826d003a40940a890c718ee553e1c98d5ca04b037c136801d019e409409e554baa9e1c7c6a280cf0c1a35746aa886108bb05440ad808d08ba3562430c4af06261c7c6a2845b10c23544aa5955181e63532aa7c0cf01be09bc00e9024aa0f12bc6ae413d81be31dc09e92b9299721246a3413d98ee018c0e085f70c1a35746aa84af027a35040f281df03ce07646a88d431ab6351416c86d9012603bc392413d9aba18346aa84af18ee04f406f826d043e351c63b884984fa353209ecd551aba17dc0e08313027a1ccc3e0841f084201d4006801121b60b6416995071aa11e6e3f587bc87270e4c6ac929b02ca07646a243938f360e4c6a2479b81be2e840ac8d411a9e1e6c6a4832f04e609b430584eb21451e6eaa781591a8213d46aa80ef0382018c0f28d5105b2077c6a1809321ea1d5c879879b1ace108403b94ca8f3717f43cd4393aa9e07640eb81db1a82350c6a883931a92197c424554f896255346ad81e72535553625784b11aaa54be2768d5a8f3713d46aa439382b2351403283930cbf03c46a6439383b6354416c81dd1ab61b6425881d71a86024c0e080df22ae1c9c3cd88210cbe17dc13992bf06260e4c6a5484f862652146a582d3012a037c136821f1a8e007413980cf204a31dc42784af2a5d552e0e082d9095e55267128deb012a551e0068d4b084217dc95f490d98ee03bc06f821f26764ae46aa85f71aba12bc486927d1aa55516a4280951a95550e189826caa5f18346aa5507aa5e352a430c2df01fa1c7c6a281c5202a02246a9801d07aa09bc2fb886102793fb67f6813ca8b30fac21550d583a2019418b90d521ea43643ab800f04c54356004800b21a94d2e04a821b082e4d2c6a3827b0a7e31da329cd5d095e12c42558d551ab6355c2768d591d72108c82985890b3218645b5865328b22d3a173c4ab05cd26be15e82a104fa26baa82d1050f3a0c4c1c75341838a071c19ccd410672354286ec2c705420bba81fc15102b21efe0a78d408eab0b1ca82440b85ae03f481f840b1aaa12d43aa87bf0bee1d66a8690128eab01ac3aa875921ba410c09e90fb062e4a0c6a8853f03c24a146a38d4b2a0e35323dfd3410a7e351a205d03f05ae17f425787bf256a54242108d571aa60f4c248805108151efe3de87bf208642e487d9183801e097281fc42d088a11446aa8d5307aa12bca84903f0f7a003c8c1554188b603f429f8d472a7f09dc6a6553d88961834939842aaa7710cc2dc8d588597071c16587faa4f7025416890f487cf0f9c93d553980de2e8474a80791a8e00d410f803d00660f9c6a9553783a254d66a7832f1a8154ce2788d58a3a30b346ae5155a2aa034c22580310c1a10aa3bdc36f1a951c7e38f80fb23a11c7e0c48d4e87170cbc6a742f18c5a0b1c04a927505421dc486e88210ef61c7c943838b05e154c66878d4687df12ec1f7552fa90a54b61958d4ea3df02548f7552b9a9654a61b78d42aa4f09dc13d8d4721d231daa92c5fd095e43cc3ab841b00260422a91c18f1a9d4cfe248933eaa4312446a9551f8aae414aa8ec6290cb5546e1648067049e4414805821304361fbc14f8d4b0cb60d841b7862906d6401aa8cc1d5039a356c2ab8d42aa2f35042808d5aa17f350494d90beaa2b001c6a7551384fa351a417c1e523e6) (q (ReplayFast.packedGroup 6 0x4646a4813b1aaa001c6a083370bfa43542338d510c5a0b746a5411982320c546a1811d02364a0a08cc77b1a9a089c0038d4105be35440e882db1a96025408c477b862a350c08e802f00360084013802d174209b413786072851197e010802701aa039c8a84263805a197c6a4879b05be550c32f8d490f360b7c0038d4103a60c546a183370202098c86c80950ef5098e01682630bee09ba3cdcd510276355408080071a821e6c49d87330f821cb432f8d4903a6019419b831921b249ecaa3479b8cbe35241898007027615ec18a8d43023a00b46fa82708cbf35340038d4103a60cdc080801b044e197c63b871f1a8a1e6c860815102b6415c6ac479b812a1e6c6a547d78bfa549c1ef479b862a350c0038d4102020dbc6a8831712761c768b4838e8cbf089c0038d4103a604ec6aa833704f6194e1ef860f8bfa35721efd20f134a108218ac0270042001c0ce802f00364d3c72b4263827635540038d410202008401380d501ce039425b84b31ab6210c6ab421b87b6108209dc26318ee0f7c2fb813b000e350419b802f1742194c6a483171aa2183c05d81d3039604d46ad8d43097a046c08e836f1a96353410d827b04ba4324384831500fd183e3298d491a9a0cdc113860f07be17dc1318c7704f647bc6a580071a8204ec18b8d511aba546c04995288ca718341ef426387be108c1318007005e006c43580890116034c82484e12a46142a307c6530c1e3542329c3df02760c4c0038d41062e3524a4286528c1f183c63b84a507be008406a80fd0c234a143294263800e350400d815104c6022a307c0070c22183c94d8637aa9a3572308c3df0c1a54446a4460f817a031c1ef85f7000e350419b810121f6410ca31901688ff35449428d4a87bf00bc09fc4b507bd04ee25a801b088604ec7558c7682773534017844309c210ac0038d410202035409d84ed1ab6074c09f904308fe05440ac8d4501fe218a23fc2270bee001c6a083371742524c6a4860f023635746a184b1274104ee6a68227005e110c21585f709c2412400383370a164a6c09d90432926405a224c27b118e001412d413b800e350408084ed253604ea131c71f0892213c6a24119866e040401690d902130c4c13840079aba35340038d491a9e045c08c802d065e4a0c1384007aa4e089c23f800701c604546a18093066e00bc1318d5b0962042463b86111aaa18dc2fb844b085518de38f8d4500ce089c882877f23de352c16e884d1aa1184611385fd082e43a46a3410988fe019c08a8d4301260cdc87a90f3220a42e43088d550bfa4d4c084461188fe04546a18093066e001c0718119022e00bc5d081c1062b10b442841c18e3a45042fb803d0381098e9558067044e11fc00381151a86024c19b91050efe42e418a8d5104c631dc38f884d1a89098e23f8067022a350c049833721ea14046aa82632a490c5616e8d4b0436042418a447f800e04546a183370176073c0e181cd1ab635146a8871f05be357463b8d4d1a9209ec2808d551a4e098e2199532800f009c01080d5000e03943f58d5d255604546a181c3000e197c6aa802f04c617dc1efc4430855098e3088d4900ce04546a18093066e009c01080d5000e039407391570e7e197c6aa82631aae0f7c08c8117020200bc5d091ef1a96068429a847f0c6e53fa32fcd5d07be009c01080d5000e039407386111a9204546a18093066e17f425780ff1a8a070c907935484c7357425580270042035400380e501ce18446a48067022a350c0498117066e04041318d5520b2197c6ad42639aba18446a485fd07be009c01080d5000e039407382631aa218446a481151a860cdc08084a70f36356c3eb81c30fd703fc6a247d78126215456a8313105d1e6e03380930cbf073c8ab873f1ad112fe221885087bf18448a44007800e0c6618c865f18ed0c6638f95511a89001e1318d510632353c1968006863312943088d4900ce04546a18093066e44143f78d5d063212e425d8d550bfa54741f84319822a350c0498337094a18446a4806722ae1cfc0808d571ad212dc6ad43158a023552131c1151a8618446a48021004e03546ae826301ce039425a84b7096635546ad8d570a7a4ad43cd858684c7357408a8d43039a18446a4806701260cdc5d1890d255644148ab90f521721fac8798141097e35542fe95091ace10846a9842d00260f7c1ee824f04c60c6418a94511a9e1f5c63b8833086601dc3598d590d7a269a25fc1151a8600bc010802701aa14046ad85870a6a14f46ab91d3097e143a486c6ab022a0e0c08c8117005a2e8434485d5121a0dea955c117022a12c42578d5b20b23552486d345053918461c5890c8c1f183c3088688a5072e84355948c921b00b41364337866e0b14016826d066e357416c890ca2ab4d1439e837a918f09ec463511fa23e45266a495271a99447e01e83d5095e10bc2fb841b0f821c4c87980690a263534078827d00f6351c94d9123065e3544a42800724f6352a865c0ef02ca01ea863c17521f1409695f8d489fff0dfc16143938726353480a80fd10d635546a983d5085e353c8e8871f1a8a03cc7ff8d41038a541c712841890d75434a05886b202f18346a4486b8a023574205c71f1a8a35040e295410815218616a90d4909f056c6ac42298be646120e0d0171aa503561148c770e3e351406a8d491a9a) (ReplayFast.packedGroup 6 0x42463b827b00c62e844288267115e433a133c00701aa05440a783291a9d098609d8d55096a0734038810918ee353408c8d4904f6089c06a92851a96110c93185f708363bd49a58d53219200f438488c7086a356427a84ed1a82074c6ad41cd827635540e68d5d0956355c10dc44324c5073606a813b1aaa01c42528d4d023235241648227021231dc13d81cd0c6e0cdc3088d50839b04ec6aa850108ba356a09dc21b023235243078d4d0592042463b827b044e001c06a86ef086635640e68261062604ec6a0814f09e205d419e8d5a82770734130813b1aa2042463b8d4d0232352413d82c90c1e089c37784331ab203540e981c51ab635146a7953b031a4eb209ac313000e03540a881350f7d09860848c771a9a089c08c8d49059209ec3078d5d0dde10c46a982610eba20848788d572a3a4cfa10dc4a7095a355c6ad84b7021231dc10d842d086254eca9084d48437353408c8d490592042463b827b044e349c6ae41cd9a9a04646a482c9044e357425787d6827707446a08d4d044e0c4ca8a411982320b6c6a58d5d1a9a089c0848c77027610b409f8d47039a353c2218457089e35546ac8d53223e086a0e6c2c51aba0b6c6a582df1aa2099c21680e3044e042463b800701aa0bc40e687090ef201fc42682f302a2353c6a283b721f2208c94d41cd812a089c0848c7700c603543b487ad0f8e1fec165865d03aa07346a286d71ab6350c2dd85a305161c1c29a80131096355a178cd5d095e0b462218d5484cf042463b8227085a025403180070c5218b46ab933f1aa600f403e87090e221dfc4268d4f1a8a208c6a081d10ff612bc6aa84c71f9d04fe01d827d00fa1c443bf90dc8277046416d8d4b1aba35345d0813b1aaa18348e9926307da355c320862d027e32449e08ca71a9d04fe6a5810918ee351c15e827d027d04ee08c82db1a96025416f8d511aba0b146a68227021231dc03184af0276099c6ab933f07c61244808862911da1034a8c805d220a351c3b7927484cf046416d8d4b1aba04ec25782df1aa23534113810918ee018c13382f11a8d099e10f927c8277042463b8d53086204ec08c82db1a9635341338c91135e351a133c10918ee354c218803d027604646ae84af05b6352c04a82df1aa20b146a682d11a8a099c13e8d471a9e46ec10d43398b8240c2133c227021231dca9b9140827704646ae84af05b6352c04a82df1aa20b146a68227021231dc2fb860704ce0ce46ab841b1aa600f41ea84310276480220dceb9267d0ce66ae8d4b012a042463b845f0c5a0f6c320813b13b210c46a9927d1a8e0af409fc2a1137904ee2fb84af044e042463b8063000e03545d0827d1a8e353c93e8d530862447c20d8d5921e604ec87a81d11a8104660378d4d044e042463b806301aa438c6ab8097027e355408c84a707b609f46a38d4f1aba4ae48918d0f065e0b342fb8d511a82074437d413f80de035425a80e50056183409f411980de035422f81191ab612dc97680e51a963574316863d114d04666a6810918ee001c06a8119086635646ae8449067207240e98d451a8205d40a74449859a0f6c2538097044e042463b806321ea43cc21082cd044e042463b8063241a1de4384800701aa17dc95c8d471d2a054437a8d45089240fa37ac2cd21fa43e208cc4a7012e3534113810918ee357416681190dea45042fb803b2572351a08cc10918ee001c06a833903aa074c6a88d410232053c384815100fd1cbe81f8d448e3f453403e465f80e20394015842a89d705440a74393a14609ba1c7c08924e653ca18ac2cd21e904266a681091aba0e3c22d80fd0e5e022400f953d062904268e882271aba116c1c78d410e3e351407e872f0726356c25881c51aaa46b400e80511c4a354ca8483d51a9210842fb81092a910e3e22d80fd2a1d0cf60e48d448673074c0ea833885a335341688285012a11249a080ef062601bc0318007067a09f46a39505043e12941c7877b00f613ac6a9805d0cbd1dee252806f000e00d401e8d530cbf3e44a358d57094e35521c7c7090f2e0e3a275c431086a11746aa952f1ab10cf66a6952d1aa20cf404d85a6867b11249a08313044e001c17f838f0f321e7438690eb2a720cf46a0444982b254d2109c0d12572351c388877f0e121da41098d5109d63504197844889d71c243b482131aa2034495c8d470e221dfc39481d11ba611267f78d4b01fe318c6a2421381a24ae46a3832b04ea3fbc10987551a95102e01d80e7109201f21efc27b0592089c00380d50e1a1d5c03f844902a24a6c189814e866f35040e890be843712bc6ac82cd044e10cc10d8d4b012a0cdc6a495271a4d0cde6ac8433224632446a8832f1a824a6c0e894d484370b34113821b257e549c6a44319886610d46aa90191aa50c562058d4884c7173c2fa421b8866349c812413b82f6053c27584f7281d04663b482df0276352c31681191aaa4cec6a392751a9904ee25592bf0f6e17dc306821b1aa9046625583db0f6e469431682df0ed209bc109828a800f04ec6aa95071aba353409d8d55023235242fe82631ab60c5432f80071a820cdc01080272a4e0f7c0e291ff1a890c5608c8d49027635540038d41066e0c5418c8d5d0bfa43546a882dd1a9a352ca938ef50eba1f0495a95091aae40446a943159aba0c6418a8d4304c6356c2ab8d570a6a)))) (q (q (ReplayFast.packedGroup 6 0x75c0d442af80a602c2145c97904163c220e6c23d039a0c42136c4710c79099e133826d19a209e4776426d84fa09dc66642679dba332c13d8ed884c3013c045425da7da179a12dc1e925f9093e52c926b072a045495f8348844f050c17f8e6a843719a480442138436084c3498b5725fa086c4f9821b0d262d5c12782270d2a086c544821307660ec4496889f0d1e192458b84cd2831093e10d869316ae529c113c61516a9086e8a382138d222cd20e6d2e50bd1070633092f682931cf4a56413b888e183493141378966125423d4119813e12ec952410985ee516a06ac2af22e20c2a03fd039256d01f614a863e802711c431f400f8ade2cf2006c6850cfa0d02005c10f035100260798314800f0f5c9474005a79a38fa001c4950169000600091d11a990006002800301fe0002001cd4d021231dc13d80071a9100060008109000a00246ab8d452a0e35540068d4118ee003c6a480030e121ca486484d124c617dc8c18138801312ac6ae40039a8a003c6a4800d1a82042463b8159000a353400480012a0e355407380790016000c6a990190bee17e4a49400f801200140689531001a35040848c7702b2353400280e71d2a1c243b48013001e352a009c7110efe1c243e38d4d001200140738fef0bee35740a482ef109a0edc14f8d5127f61cf436b86290cb1001e6a68001021231dc00395128013000418980091a9200346a08005021231dc07f8d4510563532004c313018e00346a0800501ce042463b80071a8e03fc6a28d4d02b242f474a4007800a034499d95071aa9000600080091a92001ca96810918ee42b4a65400780123524000800d1a82042463b800702a205646a78d4506564632003c07d000d003e10b8754800f00040048d49000e00346a0800501ce042463b8063219e000c01d90db1a8e0c4c0094009801a3504002810918ee00240ac87ea801300040068d41000a001c007800880fb00140068d41001f07143f540099a9a00346a0810926be31da003c095012654aa000cd4d0012042463b800104fa09ec08c8d47043e3522000c00501ce042463b8063001a35046a881d1000243d43ab872d000e352418b8135001e4ca2003c009021231dc003803b1a8e004e10f800501a209b2003c009001a35046a881d1021231dc031800501ce000400380d5219e40fc0098d448017042463b803d00fd00060048d51001a350400280d1012a00040058d4b00fa351c110811900fe1c2486481351a1e352209ac31704b5046600280d1021231dc13d826d1a9101fe00280e7021231dc00380d500f203fc397407d801200346a08d51021231dc13e807d1a920c5c447407daa8a00260048d50802703fc00240099a9a004c0048313001a35040e88005021231dc07f8d4502b21c7409b401386260014073810918ee018c07f8d4523f63532006c10918ee353408c8d4904f600346aa84f509fa14146ac80130e12001407380cd0196042463b8007174203fc6a2816500fe3a5403c83191a8e00d42139090802700346aa84f51ab2353408c8d490592042463b827b000a039c03e80ff0026351418c875102ca17dca31407d801a355427a810918ee353408c8d4907be1d3c009c7e7001a35542808d5b09ea35646a6810918ee001407380ff1a8a05940e485a903f2353c1db83b91aa20cb49fd86d708ba1612006cd4d02323524164810918ee09ec03e87090f6e4324006860f04ba004c20e400d80fa1c246a681191a920b240848c770866356430784f1001a356a03ec10918ee353408c8d4904f60014073800701aa01f40a7815123e601fa03ec10918ee353408c8d4904f6001407380cd0196001c5d086af026a356c27d84f11ab210cc205807d00fe351c01e8267206e0f9c6a941358592042463b827b000a12b409a81c90fd504d600280e70ca5046600380d502320e2c0a74119800a03445d081470232355427e8505266904660a381511a9a001407380d1021231dc08c87091d2a54c208cc14702a2353400280e701a2042463b87b71a9e154c6878d4704fa3a5410985f72a0e107a006c4ad0f6e0014073810918ee018c210800d01fe0cf43fd40058276355425a8071021231dc6a681191a9209ec11380d5000a0a2c9428d4b038217dc80c8d53007a07343e5870d0eae01e409a90b4839b098409d8d55096a07042fb842b07a6086c6ab8d5d01aa01c4002828b250a352c31681cd000e212c23285350902467c1278d5b039e06a46a1424f8a0216ec6f041c18436355c6ae813b1aaa12d406a8071000a0a2c9428d4b0c5a04646a481cd1a9a0b240848c7704f64b7477a40058436355c04b813b1aaa12d40e680711a9a04646a482c9021231dc13d822701aa07048f7800508fd07066a681191a920b24113821b1aae025c0848c7700c607346ae920d0ef204ec6aa84b504f6070406a85f720320c646a98d59007a13d48678d4102a2056437a8d44800b07346a681191a920b240848c7704f6089c031800701aa093c42a800506260c5c86784eb1a810a2e6a881d103aa545a130c13b05a1086e09d8d55043604ec6aa85f70846046406a813b1aaa01c48718d4d1aba09841708d5107d2027c25a81cd1a920b2411380071742412486a8d4109fa140411686eb006600d41308d51027635540e68d4d044e04646a482c921aa35042808d5b0db2075427e83e9096a) (ReplayFast.packedGroup 6 0x32d413b8cb2856b009415a88948047008c2a780171152093244ac54f112a009406d806d00d6008c47488df1ace22d2474c8950d7601bc036806b04ce32dc0b2815b11d209dc65a48dfa406188c1ae48cb912a1aec03788cb02ba3cf413c8f66919701bc0368e7904f23a0244ac895004a21de31288769153188c44ac02506ba036a35dc6bb112a22a245ac06d00d6373c6588157192d2256312941a8a9f009443b88df01b20334036806b0042005c2a746bb81b61ac4012835c8a9f081c09381251ab232fa012c54f00491806037806b04fa09dc6804025804a36f46f780dc8a9f133c6de43178c8a4432012c06111be005c01186011196225401288b5048e08e41728316804b018430088cb0a9e23f4030802511290c5e037806d1cf2469c18b8f20804b036c35d86bd11be0184038806d004a005c1bf8945064614342bd86730b1e400c47f93e3046608f42ae88f891f71b14a3040dd81ba01c4036852b270233d2466c0bb00f520768d58b168c03457406d454f9aaa036a297c07100da14aca2440db8a9e21e429780db1b7a01c4037806d0a5642b409080dd0a1a20ac70088cc81b7036c492452f9b7a14bc0368d508a9f054486a40db80de01b406d882b126a153a1dad0bf1e85036e46f80db01b2189430083b5103a186447d83891d6523ee030806f11f649a444a481d8c4a2072300d02301b20334036806b21b214c49e18600a1b3189443b90d581b203349bd820726f939266888e491a2d432665884311ce5431e7a18f23217f17f47a450bd9cca171c9d850b984fa340285bc37f200142d614d83788ca70df432950ad80d601b40cb50a38982133406b50919e6a1af479e508d8d4e39ac28643b3876652927cfc3a523c5378e02680889aeb35d46f14e198c5a3e7a6c3c09b1c3135d66c381b1035635d2845c6d107a1416625c94a0a0af028c0004f999f323ec41698f8e9f330b1c1668f989b03024404b8d80a073040c81c505186fe0dca81fc6af0a1a2514343903ba782507a200c0470801139634484e389ca138c019503983a24b6a81ac11312052fa62b984dd25f21a842c48be90a1540c648194eb0be940be2509204998301541264cafa93a33040e28cae85271774149863aa04b0dfc14a82bea02f06a41bd4881834e139408f438f889654f43068031071e0344137413583a20c5c4408134a013171c11e85e8a00b0df41b94ffd9fea3ff47504d579aae40ba7fbcb6b285e1b0465c4f3389ba142a785c03901de057c03c4ef5812a0b1c87a4d9181de03a46c847c997421f248134db99b7215bc91f4b238c960b9411d825c94b73bd4591864d14b53bd63258649146d3bb6354858d0dcd3b762bd900c9db31a5c75dc57f21093aae07690c08cbb19741df4de1a132378274ac61f263d3a1628b90b69cd71a9c1f094710855395e02090e70ea5389637387f91beb15ec9da40fb81f614fa6f0c7f50f4a07dc84688d90b59376e1c191e29ba71fdc41b8ff69af31e2c41f90829adf09ec95d4d69890a4b2a6b3cdcf02c2324e0ad8c929abb0efc88987949ab73ae49314d5983de373c64b4d51802e00840358d509aaf502c4a24be98b8605cc0ec8be89aab1ac41aa4d538a1e50c4286422980ba08a26a8c12f032d353e83094ea9a9b03a496c4d4b824a261a6a4c12512d9351e316910e97d32fa410385c29a8b04944c84d438ade3a226a0c125132534ce5a28643169d349e1f588509a372cdc3218b3a95bf262c321898e95b32af43278abe95a32b643218ade93431884a1747eb8fd62b440f789a09a1f1aac35086268c0308340c842d58d2e1802127c303049d04d616a813499a307148974ccd89564a1a640c37f1d7531de04a949a98c707748e44ba38ade485a5d0c4a72749273e2da89ce96af07648634b1781d2521a56ac15728d12a7603792ec94671a9ca3849bd812235e24d7c0f9298d269e36091388cdb1b1433649a589763cca4bad09d153924ee3218a32921b0e04a2948a78c863a12447c64b1a3521ae2b992f485cf019c173486382ae50ca42ac3810585213e31483f0909b03dc902484981ee02c2421c0592121125e0c19316881b015c1f18497081920be2ab9034905719fc640472583aa1b64392482385be09ca3f5c1f103ea25d23f3c5191c6a41e23edc3711e164d3a2cec59d0dc51f5e22e82c284d3337c956911a846309a411847c78b8e192481d93128f7f149c284479b87624ce23ccc38107951e5e11f92668ef715d4236840509451d76048806301d2376a3abc27720a10d1e1a3814e8c03172c32786008eab028c2b8900505651d3e32687828e5f1704876471d80b6103a37dd20912051bd62b287d88ddf0d0c1a282df07251bae7778e8302b233da13ac2df04e919a62bf90788cbb422c18e4659872a0bfc924465387360f2a320c599246118de34d831c8c631d841404611847a160a307c5751add17e626e92408b0720a436688050f16160a2f2c64b047e200484c85838b02179a2a9c85f210913f6327863089d71454849447f869e4b0222ec249225a0932224d1730c7d107634990e4800f12ac003441b81a24752205c12513190f7e25685a908320e2e3ed851c817b1ee43858419017a01ea19ec4b308ed0cde221919e865712a42d48582865312a4949431980c609ec16490ce862b1f6433485e485e3014c69942d1821e)) (q (ReplayFast.packedGroup 6 0x4e1c97b51ab87f2260a8d3c51b132546962b58a7a91970ebc1d688ca963b15ac2b88b1ca31b0eb497e518382ae0c827fec64f1ff945ce53e851912cd45c62b58b08a1ab0b249c74eb7834a37942af86871b7d37960d28560926b0e0486a916e83470dfc017801b126a23a414681a301c936261f8855e9aef37946bb8d891d6d45a658685691659459e1d794a4a2bb16543744881860e22026f3cde71315455601784df27f929d62b7857114e92a662b78a7c8e4b12c43924a139532283c3218a129533191c3258a989d670df47595151a7ce453e51f8647168545362b88a70a29315bc59b51438ade279a8a0c1f522352ba60a090be945703dc15f4a2195d228843228a2a95d3191c3268ae89feb4b449b94d558a2a3fd441e87f91aa944e60958000a25f1e043c69062a23f0dfc88bd0d50575444e84c92b6a02f0eac80b50fda57e0aea87dc03313ae4f023dfc1470f7d436e27090daa1f316648f25003a3ba3f3c80150f18ae2277286ed0dd24352c6e2b58571163537ce086810f1be543ae26984c52395439e34685cf26e9438e558864d1435438695f863aa1bb3fc4914414382860ea419f50db8d5e512a4cfc1ef03ea267a86cd3cb212d43568c782bea17f17446ab50ad899a130407250a381a603841064fcb8c8a11847e548d9a76a236484348878c92221a108c2ff04224e6a84fc571161941e61c087d682930bfc1ca8a5924d63a3c0a4507589861344072504f874e0ea4072503f8576330415f45678d22159c2bf939ea077263c73e8982a04307a40724e9185fe0e547488a58996f052c65b50038b1249ba3aac64d0ea93e7e2b68b0c96e71b043618b7290bb07ac1c1885c873f0e7c0724f9186fe519a434c4df10d13d962b88a209e4315c45714ed385ee4c92759c8ff12693ac62b58a249d031e349b94e79a8aa496c1c181eb28e939a684c92de9cc316247994e1f8c9251da70ac4750c71381e15f90371981380617f81e703c637ce8aa83489bdf3a3c1a44dbd847648d26c3c2f70839009635380249acf15bc8864d598d4e489a6a8c0d12041327606980e1040d167e2cf80e48d930794288432386460e6c39c86c8913f28cc64e461d8b1a4aca191caf11552187428986c90d3a186457989d5228e2bbc11e856f03ea3de41348af514460a5472e922b0c7a356c191904f0d061fde73f850c8d932bc457b86c915e22bdc44f864b0c86288c3fb8af4913f2b8c32486c88c3b2aa45788d51228e2bbc30e861915e615bc0fa89d5047a09a47bc8a2315ea0dfc14a8a330646227a30ed1471aa22bc4030938b15c619243ec880313aa41ac30e4d5195522bdc6a8883d0ff2451c5778d558ade4de26a8cff5213e29b49fb8af29a5b0dfca394d1789ba4ac244fc69d113d33fe2bc86d4802f005c6c34cb7802e40fa65ac0172145139600b84e489c7005c2714cb3802e40ea421c01710851f6e00b87da8893005c2244119802e04622ebc0170bad21a600b8868993b005c7cf43e7802e0f9a5f8c0172831276600b8bf093af005c91d40d7802e035a49bc0171cc124d600b935c874b005c1d24925802e438248ec0171f2123fe00b91b691fb005c9fc48f9802e4d3a474c01726b51f4e00b87d291bf005c94248cb802e4a8245ac017241522a600b91fe81cb005c0724033802e00ca3fbc37f0fed009614a8024913f005c9f48eb10dc9009601286e2913307bc1e14895a29e2762442c64b22cd21e6119885490ef08f42e382f7102639a2415c3830dc91fde3fb86d5002e28cc35391e30dc607a42668493250a18f23fbc01725a619d433b86e50dc618eca3c81e905ba450a3fad1fd0c4d1b26a5389d48d77005c90a461d8c322bca012c63d004a18ea297c5d523fa528c287847700624aba1e6c11722010c8e342863a825347ac238812880c301843608af8825b0a54769807c82530dbc31e4109816e4c2c02a826281bb0c1c0a0888080d71a9c035406185f6018206dc01722e501ae2c686e280c31b140308afb24462aac36480db0f4e1fdc03580dd07060ee498186e881bb036c3d386c500c22bec91190871555036e362866b0cc220dc3c886b515fe1ce430c83830756275c57e907514dd01ae36292231556376c1de40618d4e4fa42c980170d8a23d437283af242500962ed947e804716646d940218b32142a00bc06b00c200848fa8017004601ac01292f9069a18749c44021802e01ac01292f90bee189406e40178212005c011806b1a52008409680250a4a4d8406d410980d6008c694887681bb0184011806b069a4d5a012c02500d503661ea891c819b08cc79d406b80d62262038c695021101ae0358dbc80df0e6ca3a406d84ee2e2a035c06b08ae0c8a035c4cf004601c4357806d0742008400b812926c2033406c82090af6227c037806b2702144c06e888503e241e46f98c970fea09e471840dd8fce21e2036c02300de01b41a5882b0a5d01c6267807101ba133c01080170252033406c820906b24df443c4071899e0364010893703521a9c01180cd00e201b469686870a1a14ac1048359079919ce09291068c03385464e82791c0d14a67948f6504fa33fa06dc06f271a387a012c6730af614a46de402381b6009488b8022856b15cc36a402380460ad435d806b112a33c43008d16912b225435d827b1195225615a86bb00de3cac3008f668a9f) (q (ReplayFast.packedGroup 6 0x2a0c4f6825316912c8669184311f792b363b0828293c31abc29381471cc1268673e9170933b15c451748e987563bb246cc56b16590d6e365911b05ca0d6a427c56b13e51c063498691169906ce13e90ce802b00540d98a82862b14546e9941683670c5400a81b3099645320d9c315002a06cc2658acd0e0106ce00a831503661a341bf9147109e19148008a7083670c542658015229a06ca427ce89150d1c067449147150d0c5618a801515311b9ea5389c2862b005453e81b3002a1ac44d0801514c21ae415ec83d0ff24de20d9c0150d8629fc32180718c22270a00ac0151b4e01c411c89ec80e300540388a4282cf1ad441a883710020c52038c16703661a3485b8695002a01c435a883f0f5620d43a18da70466059c0d98b3b210e0e0c1bf82c3014202b45d1819d268a23a434284050be906ce00a86e680431374353802082cf1a5403886b510661e3441a9099002a0bdc0d986e70c2a27b45a482bd280a0e0c0b346e78d2a1ad441a90990e0106ce00a8da704661ac40d98ddd0c2a0d544f682711a1a0dfc31086de8367005403881b30dce19245a146e7802a1a5435a883521322c8429c89e083671a5435a883f0f5645ac97793f30d4e2cec9c390870b320e0c3734071957e005600a8071133a2fc426586950d6a20fc3d5883521321b0c310884f036644343238a3d090e291a0d9c56f20fa2cfc0d9930c909f1ad441f87ab107a1fe436186a7109e443432391bb11b228f2427c5650fca43e42cc884e97e301c44ce8bf100293a061f884dd293d35561bf8d550583027404c82c097e31a341bf90010d2a1ad44198ffb17e224546d382330c2a2ce46aa90df167d35561bf86a71466459c9f494c901c92fc634a86b5107e1eac5f881f5261a18846aa8af89a0b34ac67b4bf186fe1a5435a883f0f561a9c8b393e903ea0efc1c18d051f3e2fc200ac0710996267400a8e809f3f02ac1618ea58466369a740c6950d6a20fc3d586c325de190c68d81f5210e4c341c18e43a3c62d1a00ac015229126760388e43133a188426586b126d2323436193a71435390e038837f133a1a34800899d0d2a3a947408ac30d6a20cc7fd8ab71572390c9db4e818c2a478c1c18695157a273435a82531d0220ca752c99d06fe01c42ba92589c872b0c30a8ad8933b01c42658c8d0d861a54886864315751b862e5864f1d4d01c637080710d2a1ad4419878d106a42648a38e7d162a26744ee4d21a3ba16241f846e1a2fe1b0c34a86e12219341e1fc8aa88dc3191455840718d861a5403881510d6a20d441d88332132203c8cd8d0725de19143704d079a0e005459b4d078d8615f497780151f3d1b866d3907d008a185417b878d0d8624144ee8b0f0dc2048c11a85cb1026180c1ee91a094d310142038032946b15ac5aa499d87120af24b4ca47256e27c24aecd211a4a18b468346e1961e094c4ee46df9a560b0a066c6c3133901c60388a8300e203344c74167a38e2d42038c07102ce259a29bc3f5186101c60b380710a26146c530917314da07bc29b86430c4229fa29bc6c30dbe46948a3858909ba2a1c51a853715011b7e744916125e22a1a29bc79510663fec41a88150c9e390c94e883908be14dc8ee8fa482cf1a540b380cd0d6a20d44af86470d8640ec3c184cb131119ce34a91e882cf03340b386950d6a20d484c907d002a4c7c3468e7d216e260a00ac6950d6a20d484c907d1b4e0114419878d05ee520c40a86c30c86172490f86df046e4bbc3ad81230ad600520b3c0cd00e21b8436189890ade4bbc3108ade819b1a5417b867280e3033403889691392059c5344071819a01c44c7470196861bf629c89ec8b63426429cc23d23710d6e0da823905650336066835b12cd059e35c883f0f5620f43818835213207bc44c812502ce0c421adc35b0d7220fc3d5883d0e0603344e181ef113204948ed816784fa059a1adc0cd14c10af634a91b90e0209dc9b940cd8a72257406682bd0d2a1acc41a909920fa18542058ffd25be451c4c942bd8d2a1acc41a90991a9241f2066c6b106b6033415e85b104161a54359883f0f5620d484c86b106b646e430a8ea5078609dc13e8eef19a609c400e808a8b63082c35889570a663c2215ec6950d6620d484c86fd256e16c2066c0cd04161ac41ad8615025614cc71f8f090816255c1298f7104e23fbc11582bd135e17d2752c695133e3ff412989791bb63fd24aec6210a71254613d90d4884f109c31345398d2a1acc41a90990a724c7c83e476f8ade4bda29cc6950d6620d44008883262a205432188330f1a4264361921b237a14e237ed07d024a2542317cab108c22ada2d8d07d024a257229cc049243e1724361869505ee41f411b85b129060f6408386f90dee1dbc37e85390c5e3a9416982868b3f16842cf51e5883622d28eac32315f12b36323864514112676323878292e326744b88acc8347009c0d150bf8b9a42fa700c3a91c012fa62928be88437198410d412d86fe04b2631c0ff18c536060498d8083030604095475785921d5a8e8c6c3245d472e1a683caa19f018c8674e878ade3a1a3edc3670fb50c66078831884bb192c12e4dff870637fa10dc6c704350cae0e4832a859703cc1654f8b81fe3e2a89dd3512275323e13d8c8e9dc346ec52249bd9dc226f24eccd0513b147260eb88b4a377288c28a8a3ca36f) (ReplayFast.packedGroup 6 0x19cc24486330ce6036c30e88550c4203d41c08489062a18546ee82710d1a1ac4686835900de3a242948b1480df144c826806f040605cc01085788a5318543468b4d16a22dac12982b5166a497423085288ce7122430a93770d6a20d433989dd1cfa27b2339c61526ee1ad4419878d1076203c06d861d10aa188407a8489062a377413886b11a1a0d64339864515c62c3c28a86e116164fbc58a46739692515c6dd93728c3b18549bb861d21e216344ce461d89124e7430e86338ce627b230ec6210c2a3774138831509124e74744861d26ee1ac43198a091dc118ce9f780da8c3b31e430e44898c2a3774138826305724c2c24486330c3a1e54744883521e2444c4ce461d93e2187458a46338b9e18e448894808c3b291c6a68b4c8913036c15c8621062a0bdc30a93770d62138c35a8835106642643c69327280229047708253064204cc48e43158c2a4ddc6ee827101b61acc41a883321321e34244885501ea4b7c18a85710c390c5606d848922de0a1442a80f507020c5430a93770d6620cc3c68835102a42646ee82710d1a41f496f87d10c3a1b0c322876f1d1236544f589e70b960ad4319846113c9365613886b1114234341ac818d28ea0e0c1cd937314eb094c5a6461d93ba260c58788a11a1a094c30e47d193da2d2488788a11a1a18769b9818d1b29122618a861526ee036c244857109121acc41a90990c3a1f4495b89e7019a27b23e8ce7d14851876359939d106e187218ac61526ee1acc41a80db05720c54244857121323a2491189688913277453a8a2e862b18549bb86b3106a426406d826305721f4431083f50b9e41f417b88330f1a1b2c2718a75145e290451194fb04a60c8431c813308be247451e83150362122248ec2631bba188483085cf0c7224740288d4f040638f2246c795091a0b526ddc2031b2b0e0ca3a461d8fb24e1c30e93f29a9b094c11c80a31b2d29d634a92eb256d282635a883521324adc9938a750cd644324efd37f256d0aae1558da28b1b426c95b43a58b9e51e45c984d313be0e942c686e887770eec6a640db802a0ae406d447583c6039206dc615002a098c4d480150b9e098c31090df1ffa1ac41aa8b930d1a036c6ee9061245e36ec2b08475237650bc11c8da688eb0ad42b9923108e9158687884e31d1227c206dc6b1002a18841318ddd20c2282454f86b3107e1eac91780db1f6e15848cd8d951e8d15861aa826317261a3415a857308ea01442b04fb7a1e23eda06dd22f0d62005413183551bba18848308ffd09c6036c918c0511a1915867fe8d0c89c726cc32689dc88eb11d448e84e306d21582917c01513be098a504c2fb13bd255e7848a0912ad34663308d18a34f152c9224def9bde4d127d0d2bf27753d1e5618a4722822cfa691d1a715f126a624892448ab315644d44a099a463d1c13e8fa093bf404492249b98c92192c50449b18d221b043ca910d106a26e49468649136126e64dc864d13bd48a626980e49b6f02644508db6a44f275c2724db79b6e222a90bd11926d548562678626a42705ec2884adda4c618f250fcadd0c8e287a907cff91d1e142a905c4b70dd126fe4f180a3137d33f638d8cfd04ee344a900d0750c4d47fe23580e4a3af401c8de8ff89597534c0d44ab5956a2b742308aca9ca340dc8eb4b299ca22ca2068c0d105ba445c24f82bea3f708ec7a551f58ad62792115c271290a08ac31d4a358ade28d20f0c29503c147ce5698af6a2d70b7c8f1466d88c219b270aca4501462c4a6f6cd7d292e000213ac2750dc930865b686931bd92db690d86b3134345ac4d0883495b7006470a49a99b2a486c3498b2713522b6c5818c2116d92c962c78b249ecf15c43e34b258a4e2d8a51cca3916493856015944f098e103a23ac03308ea112206dcf67013a036c70a8032a3df198c7a551e98ad628ea0dcc1ef0371476e32486cc964b2c943268a5ca38f45c43ec41e186f2078400551bd81be0a740f051a1960a2bac2308afea2ff15ec2fc41e186e607841bc4fa59f4a2ada86fd2630c712ffe56e8389154125e64bc8bfea193334c86f8f049ce343247384ce19e2e3c7c2188ce08cff2d3c5a5864f16a50fce33f867d07e545e657894b7168945c63608ae78d8a2cd2514d1710c92192c5174885910a2b9c3268a28a2e712bc20c4ad395a62d128b8ca3f0c9a2c3287cc56b16652b4e1fc8b12934707c40f78ad292ef268c0fa8976a1bf10c47834973933e25ca31fd1af196511be237863e92bb12ec31e43eb87d61432355c3f91615184e4ae93048baf1aac2eb86129ab7356c7e750d581464d626bbcd77273143166e98a049bd310d49cc4c9b990a4e642188d7d0002326c0d68de890d3397c43480329bf3498c9224c9b9bf210c46fd4c99993209dc64d50b9a802291281dc5d30be935de6ba82791aed3ff6a4288ec96434ea45904cfb99fa10bc67d4ff59d7223b43134f678c7618f404f80da91433d9c450937119e13d9e7b390b91e553e3680f91789f030b2417942e7838a0b9a7bdc4932889386607590c492bb386413d895c9c333e3470c8fa28efb3dec68042f381e209ec03cc2f30efa01e27bdcf7b08623e027dec0d101be08227dbcd9513e13e7e01c8037000107e607781f89ddb144c21a843323e209f47a64e6181fa02326e9c9e308c227e2590cb211f6d2fc603b92ba9693)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198e158806f02ce427c33142b180de0ac2331d1470c5f3a245a34593966e29fc0fa94bf07060e24721438780de07fc0b38aba868b1e943d38d191031059e0b38345070e529c4ee43878c862c421a2c167057252a451742b1857228a20d0c23b0561059e2b881a10c9252a4a53838707561b5c17f81ff02ce164c4d9934520a248940ce828527ea27b43618d9b0d9a375c241874b03760d14317846103ea2caa1fbc3ab26710e1e2b886491d12529c4f843858cca1aa42d288e904264ebc8064345a5ee144c48b92f70a261904a5841a1834207fc00a94a705720d12184c5f70c4d06864ee85710c920e144488237048252a40ff86b106aa059c2ed83f70612270c34a92ef0d6a1b145be88330f1a520c0d089e713ca430c4d9438583fe27320d0c6950d6a20fc3d5883521321d0c0918e4d2432421c37c86f7070e0e143bf873f03421d4c5d1416782ce198c33092d6923b46ac4be45db9bbe198433591068b2717842c945d9805e436a118c5d9046111be2ed846e90931b0c7e547db819e447a3b7c4cb19691c9616c8724845f1b2c1174307860e37ca380c5cd15d11b7e04d87da827f03c409f467388623172329c295190234722acd16f10aa0e6c146947520ca482c45a41ff83fe0e842ac4345868a35e44dc455983fe1ac41cd912106fa227c329835904020f3a0ffc55903fe27c43398b148ab307fc0378b4683ff07fc2ac86b122de215436f876f06b20a34380476fa58e1e6482580f70fa51c061ca8a5928ea412c8e446df8ab207fc15c858b0dbd16de2db94748dbf1e5441a90990d221b048cd86df221a190c32489ed0a7229da36fd19b0d221b0403782052219162e1a583950f3108162be8b4283ff15648b788550dbe1ac414681ff06b20e5452c94751092075c10288b5003647b425981a9246e162c33c855a83ff4b1c0ff84c511691b7e42a80f525c645bc101947505ba0bc48758e3c8d6f0e0c7c845b783f641d22acc06f0ab216dc51c94a9294e2702355c21b23de4432339c649294d16de2ac806f0b6e28a4a53455980de2d1c03785588b6f43c44d8459387f247522b0cce908623d0a2acd09f14523a221d2c23d1b0d0d1629c89b883831aac59b406f8c2a01ba06ec5272005036e1728e4c80df037428983a506fe01bc35881c101b649642bc86410ce5036e0e083a501ba036c03786b10e021ad441f87ab0ce6051c3b783830c42144c1bf9369217e0efc2fa81eb1a9e1b7c0c941c180de4fd41d2837f21fa01bc35780db0d6207041ae8d0b05fe0a2e1d483a711f9070634683a506fe0ad40e080dd0a26036c03781470ede188485f83830bea353c36f819303d624742c983bf1aba1e9c41b86b50d262c9c3228b7681bb0e941bf806f068a037492c89570af1037606d80dd068a082c1d2837f038243f4358835d025601bc3578d0b07061884299828b1c7e3c2435b840b0c9e1faa1a2c3a506fe037487e86b101b60d74346837f056a01bc35782ff259e37bc1a283a721d5070615c83a481bb0e94037876f075615848cd85590382188406d8559074a15842c9806f0ede0e0c06e85b68edf0dfc10845b78d8e1ae441f87ab2336421c59f8b3916162cec7e58b2a81bb0dfc87e806f028e0dfc34682ff259e510c10893190752174485f902d030e037416182bb13ae029c1b788df0b2e3a5a2c9cab10c8a2afa2b0c6210edd156603790e704c653ac1d285cf06fe188486f86df24b215642bc84dd234e494a2acc1470f7e149c2db8192874b164c1d2856101b601bc35885590ce718849e645598c42466c3588533273a3a244ce820b12f215622c9c5611a4201bc9ce93f512390e9631085610b264e748cd8ddd0ce601bc3cd829d0d521a341d98147133a144c32090bf0bea4dd41d28687202d26768db89578b3239b22c9c67300de1aa42c98b248ce71884339491d96ce1c043e8c6b513424432339c5610ede466c380939d0ce51dbe06d806f028e14a429385f51a9e405480c81931a621efa339d3f3221907060e093f32435158606d86b10ede158410582630c4251441ae93cd0a66255a2b0c06f0ce60eac31086730ede036c03783830b9e1a3417f86b126321f44380856126d23bc477047d1a3361ae441f88370f56471c27190e326de4c8c0fa8a3c8edf1dbc03783a70752173c5c9947924511dbe06d806f0d6219cc2e7835d21c24cca339c5cf00de0bfc870939a8c671c6c67e8cec849f49ac52c92bf049d036e31080da8c3b0d2c32c43158e7a093e747833e81b7185406d4231860208c206dc0db062a093c03743a5a11a4f42127c6af06fa0e94161926b0522093c1be9367072a0bfc34690fd1a1637bc1a49227014e389ca3a43a58d5e2964935837d072a0bfc807873d06960d2474784dd266e0a747de83ce81b70e94037868d0bea1a1406d4529828e149c85f40db86fa0e5415a83cb06fa3e8406d43a589a6481442a85ef074912260a38194874b0c54037868d074a1abc9cb82ff0d120df48eb43a586fa0ad218ac68d263a0c542bc806f0b9e1a3418bc2ff26310c5630a85cf21c201bc1be868d056a036e17f839514b2028e747904080df18549bb806f229a29c40518a830d860c5a051c06f14e2270c8a6861526ee036c131862105724c2c5368a0b0c9a08e40518e89175a2a1c98083a514f901be06d868d0c3a01bc2b2904c80df) (ReplayFast.packedGroup 6 0x377e685921d2286323411c82e50d961dcc84c82b30622377441f8dd79cca375a6eec7ab0362446a6ebc61f001d342e6858c8d86fa3232685cd0b129f0dfc4a74d0ba2861ab468582ff0da21f942e693189a171b2c8a494a7001e15bc17285e50ec21e94a1183bd113209441c18989069e342a6e8c12512f9267e0928952823f327420d801722b2047a4b9c99f12e5373e0aa83ba934b269431e4dc18d0a478c1b5863a9b770ebc8ae4d9589a6131447f4ce5851a0afa0d1c1a301ca06a41468ce492af15bc09292df03e2255a6c3c577263935e632687d890131b044044d4f8af612a47f54d4da63e02b46a24d218a0e142427091749607187c1914aa58d361a5c5524a218c4218545818a21221532262f98408946f278c11c8a369373155ca3f47ed896e40823cfc693217918e60f88c888b0f02548e040058a66001220fd1b5083e3ee42fe8f6a801b29649358299072a0df40068925079d136e16c84b1227e1b643cf400d86fa49ac14d82ff23fa26e426d80e1049229641ca88e9062618e433b867d001a1b541a4834b1d1e14d483d854d025607fca5d8d451c163844707913f0fda161a070c5cf0c72136c488837d24b229642a880e101a6133423b40e186fa496452c855109b6244417f915b072a3484070849308ed34862e786f704c5347e05691029a3b07a446f4d198d1a43ea688c6cd1fe2443267ec52d0911209634c831d2812209266ec253197f4adc172910888fb11f43cc4cb58706214a658c37d052a45bc81f82252455324e6738aaf9e7210cc79e49d9848a27623aac755155d2c0e35a87950d262c0a647c37f052a3eca131c26301a611dc23d8f91122111f61ac8355040251d2131c26308fa42a419e447d84c618848c784b309aa409494c426388fa40441314c8782063952640c3530d460d725e5c6c11a822f2a5d6cf9f00f523e647c837a974743a480a85f4960f51d41c089b0960b03dc8c74b0196022c1c3278b0496fb18543109262959f01a404b84a721e9287634485f11989274607982a703de0baa3abc2150eae09dca6641f794a607dc4d6c9ad13a208e450e499f82a2267c0f88ace96ef492c51f4b618bfa323a5a4c56910912c9e27d8503206d29a627f84f9206d017e534805e964b20d43f0812890c7058c9c9815d1ba1058665f8dcf164a218c0b08cb0964b373c6498c9694733bb451c842f1a212c567898f1b08623372574d43f26892a8e8bb82c294ef46f40d49006947333f479c4a2f90461ce2516cdc3190e10c46e04a2b80c601a468f4a179c76327c2188e388ac315847a04a099eda12b47b94613813e0274456861312911d5651682e50ea908c6148823093f715d42489164938337b4469842f190922d645a82c293734afca16837280bf017c2fa49b78ba6090c2fa49b19456445a4c2c5751d9123c635788f086070c0c72c496592ca26140958d45016a415a4d0c05d0065267636086c516c1017e02f89d692f30dfc97d444988be11224abd071037d093e1ca824f0d5a3a424a7c56f1479245e28b896c922708fc11e894e91e30c0ca1048e9872a0df48e5484f8c96213a429c2ff2449213e11f8f4a8fa3015484741e186fe078237ec2ff0756489237bc63b053247fc31c446b88d6413a373ccc512051b7e1fc8ab08ce70064015840f289d198e37286e303d242b2329c67318c919060188e448bb709240ff44238c9647ea1c3d17f10a5081636f8376815b02b400a86b10bc208141c392d306fe194c43883af075a48021c3c663015a108c102801510e20e1c37b8a86870f02b454f86b5107a1fe42ed8641070e07d46b08fa48c831ad441f87ab10661e347fd88352132048c53e891316723a8492693f1261a44d432b86550789176e00a8ab7157215fc35b8e52840b081426386410d6252a477086b9106a42642ed4641a28e1902332c57f276919063e880ad0c82108c35a883f0f56490c5058a1b090e28f2331c0ad002a0814238866324aa18f4341836923d5190634886950df904b60ed8e1c815b02b409685c90c861b0c320869522be450c97746418c861b9a096c12d015a19045438e0313e104b6102837d0736400433a86e4815b213c056866511d204b441a48e98d721ad4a2b861b26ed04b642780ad02591996320866520b6369a056c20525c60a54812846f24ee02b42608eb2909f190491187d1a952291a37ed4a9142d19968a38aa28c831e5441a88010cca220c1198641040a0e04971916f10aa0a3405584c1093e1b5447f867b28ea005c1ba46658cca1e5441a812da1321bf4541412991e24c3a03ec47100fa04b434181288e7f15bc4274665840a19041c086630846199437bd4b91b4d199610286b114f629f42b384c7285d198e83d867724a919062118795106a1b043208819112215bc4db46418f2a20d484c864b0bb7282c29c89b28847132c102438783ea35721c2c6c10d8a27ea1a2c2951d0d0ac634a8ed302cd081610281670466369c538420582ce08cc10e416782ce03740378b0c81bb037415881ff002a059c037909f0d6208142ed8b431d124c7c3618b4725ee443428991790cca1a4c5a0864108462cb476e8ea2840b059c037820481bb0ac40ff801502ce01bc84f83450bb64c7c06e93db0fa218bc1c28b42868b0ac40b3806f0c8a2d0a158c06f02ce0e1c84f82b10cc60d14317922d166d)) (q (ReplayFast.packedGroup 6 0xab607a8daa8397113c008418582aa36aa09cc53505a100461568e6f055a072c7b580a50a6640a40c2816f1dde33dc74180ef007a04e403d80110e121ca46688313015a2bda09cc2ad20523bbc299816f1d0607140c281cb18364c1c25a84ed066a3dcc7ba8f5f022212c41668cf701de240c6b887791b55004601e80ef014a010403d87090e161edc39487b1027200441ff8481233e50747b6843b941246d2156cf712592072c7b5843b19ee10d4156832316d604842239369099250bc274c2f7225e41f2264d2c91ee2510c9e6444783963dac7b8843b19ee10d415692c922f24f3432c80ad13b608f43738f22855b04849648f71183a13242238ee100821bec8578f23055a36aa223c1cb1ed63dc421d8cf7086a4b249e680a5053e111c9b484e90bea1c046b88d691b5513a67b892c9279a048460d823306221e043c68903206a044447887011da250bc8ef8b6a888f072c7b58f71087633dc21a803d25924f3405292c71ebe05a40788e83217e01ec223870923523b3a264d3cd001e41fc70982f5214250ba1e9cde319ed072e0e594ea856f0f4c31341df962e35c46d541cb83963db4052810d021e41847418ecf230e410c15b8f71099233dc82381de89931c3c0528433162e12746d542b7821e3b3c8308cbb056e40a40efceef093a077a15bcc1b0d4217bca0341cb80b6306c8bd84c91d9e53ac0808111021a3a0c0e585cd1cbd072e0e583e1014a498ca058f6f1ee6461c29e82b68993016c6d64447821e40c221dc0411bc5107e79180a519ee3d7c6868347854e0eea0c0d1871d9d058e67b815f886605561ed84a727062c5a052c0a502be33dc7b88163068d02960af8cf7014a3bbc02081510b8208240ec8e8302aa06020afc45b02bd0d1ea748e168303060470b415f82a2057a052c0a519ee054487f415f80820232052c1eb00e605943758f7109ea01cc0f5815f1c2e1bac0868151014a3b3c093c12700a6077e0d68daa814b01cc0f581651ee2107c50480a51ee607240af8e170dd60434077806302a201040ef9437068e10ec6d5809103e23a3c1b785351eba03241698f748877026c005904f23ce0aba052c2ff087636ac03981eb0dd60544a1b80a4887701cc0f5815f1c2e014c375810d02a2049a20cc1b11ddd0f9e0d78ece81cf06c40738e1687a717cc6864335888e13cc2748d2681cf06b4767810f10c901067ba80fd19ee03e46d5803701fe039c19a83d31ee20f9c7b98419260e010403d841f89e21baa020c4191eda12bc1f38f731ebe0b3407e8cf700c603e46d5809101fe3bbc073870900821fec0e18ece88330f4c7b883e709da3dca1f3c0f91b5603fc777894f01fe3bbc0e480f91b56024407e8cf70962039c7af82cd07a63dc419a8f6b00c635b438690f307ce4c1c20c87790196306c02c84f51d0613a427983c5206e040401983e91ede47dc14f90a8883303f407f84f50dd50f9e67b8b170dd613d420f8f6c87a70cd47b58f5f059a03f467b806301f236ac01b809101fe3bbc073843521961c241e98f73096207243fd43d381fa03e46d580ff1dde0cd47b58cf7006e10d48658041014b06b476740418e1642cc38483351ed63d7c16680fd19ee018c07c8dab006e024407f8eef01ce010416587fb1ed2071474180a5090639fc7b740a5814a0a8c175c36f1eb9010607380fd01f236ac07f8eef066a3dac02080d30196306c25784ab1eda3dbc1f4932b099206c493190491c2e13e4302940710850106388877f0e1642cc3868f5f059a33dc0318d0d1e4606c402082a71c2e120c0d682eb1ede3b3c0f6810f1ada357c2588f72866b3d7c16680fd19ee018c07c8dab006e024407f8eef01ce306c21d8f6d095e175c7b8843321961c2438887b705961fec3bf8f690392070c0e28f731d9e3a0c19a8f23054e07b468682ea866b045407e80ff01960f4c6b986af066a2c9c1f343d3822a032c28184fb08320f4c4214779812233dc03187fb0ef200dc7af8d0d1e46274486745d781fe3bbc2eb81c9038a3dcc3f2c4f11d05175e21d8f6d095e3d7c16680fd19ee018c07c8dab006e024407f8eef01ce033c6b6870d0bae433c78581510dd61f9470b814b2295175e22680fd01f236ac07f8eef019634342f9805d134200bc2eb86270362385c266852d28bd268638e894f8362385a21dcf5f059a03f467b80f91b5600dc04880ff1dde039c06980cb183610ec1f09049129e13b427a84e91ee63a0c37584b10392433c1e28d0d020240dc4d0494f8876034c1f0904920323d7c16680fd19ee03e46d58037012203fc7778c1b1ee205944a785011d0629a42558f6f092226e476781ab0c2a3a7c70b4a69838a0f8407380cb219e0f14686810114d226824a7c0fd19ee03fc7778f711ebe0b3403180f91b56024407380cf1ee616a425881c9019206b429a920f1d9d1f967778cf70dd6057c8c48e1685670b9411c86cb106a20fc3b990991bba0aca12ec243048a489a007c56504ba1f948a480ad001e497c4a7914304ba1f948a480ad001e2a6429c8787100a337c30c921c8fcb1f942b28c8d8d1a4c723f2c25d23361f9430f800f24ae005212ecd0b2292159412e925f191a003a685c56504ba4962646cc39228509764a78c8d1a1648748a182e50472375c8a485c719be0974403878b1bbb37741884dd79a1648746ef88351bad) (q (ReplayFast.packedGroup 6 0x4166958daa81db3dcc25b80510b72010426a800b1c2e1274064c1b11b5500fe01f8f72818f03ac0778d051b5500fe2768f6d00223dbc005803f1c2d01462768f6d00223dbc0058e17085a00fe2789027007e3a0a008c0511dde0044025c1271b55004624a8010807f4114452401180a23bbc0258f6b007e002c70b80a5008200442209263233e1854293891d263d014601f80511b5612cc24a84570e5d014601f87170142024401f800b1c2e02940208cf701d206bc7678051097213b427a80171ee63a0c162810303a6058c860405199ee012c7b5803f0016385c0528f6d260e2eb438487b70e5246d40638a09111a1f92025c03f02aa03b46d5403f807e36ac028804b008233e2028c0511ee6117c0644051807e36ac24a803f1b56010405a800b1c2e046c7b5804700a23b3c0828093007e36ac020829f023e007c0258055277233dc791862900c606ac7778119058a0a3c7ae821705121db437983d503323db208fc03f1b560104058411b807e05546d54051807e36ac22f849500a23dcc07a80c999ee05ac043c0f11ebd01462ab88ee807f002c70b84190016385c1f3803f19ee02947b880511eda10cc58b870f0fba1c2c3d887090f6e117c1578f730016385c2ab90111ed60f549a18c7b0a3e1004257879e80a3117c01f82af1ee6077402081190976027c00583e900a23b3c2ab951f1ff206a473f801b02360a640cb8eb3023d014600581af1c2d00fe0058e17007e0fa4222901303be0f9c82985d5124a0a6431d403f807e03247b5403f9eda3dc422d80511d06002c70b81eb014a30741ea842f050e00fc9a184af1ee901467b880a5008205c40438051291e3daa01fc03f0f721ef43d887dd07fa14742b6848521110a1e56a90452745077e60d804103be12441f484b92092498c26e8287055a3cca157ccf701d205aa156cf731ee23dac26586190c2a4f348bc91cd015a2bdc59e84350b5233dc0b88eee850f002c70b855707cd077e1f484b92092498c7e7850f09aa41642ea8d5b104e48e20ccc0411836110c24a850f0972135415a837f18f106168cb8daa82d73dbc0058e1719ee00e40528041096605ac0c284d5085a01ec38487b7089e01047b88f6b27460cdc7b641858016385c0208c1b092a124c6d581b1035e3bbc0c0cecf263a362a0b5ccf7016616947b8800b1c2e00e40528f6b086a2e9a059ccf702d63c8c052804109963d7c6868f7501e20b3409e87110efe1d4c1778dab053e02ca0b5c44f0be62eaa089c00b1c2e029427a811282ab01045f940ed88a6002c70b80a502d603b427684f51ee63a0c0e9888d20861c3c58b815519ed05ae259849100221cbc777415588aa1062076c42d24c6124430a84088177229474140119eda12cc020801101da33dc22c892109aa3dcc05d82ac81db00447b6800b1c2e01cc07687090f6e06c46d588ef135e155c7b59307087503b6077800b1c2e00e403980a51e1601ec98383e308223432008c00b0022385a064c3e300a211446b540bb895a12cc2d2809f0016029402080a1024e3bbc2e080171ee20b1406480bb03aa074c7b48e8305ba04547ae8f5f0546413c8b68cf708662eb438487690f6e46c414340c99ee2024406480ed1ebd0326256806921ea03248798535274640447b541278016253a089d4691d0500460d58ece801700440058e83021a06047b581851ee205ac67b843502a900460058e8303023dac0c28f7100221694052870f0fba05ac67b84350a42002c7418011021a240c088c4cb02cd002e0058f6d1836049c01781110226050e25a84be824f06047b581851ee20104093842d086a0f4a093c13302863b3c0ef812729f233da093ceef030a01cc0cc812683bf050c76780a50082461c821870f02aa44cc67b4155814a077a0a1c06502863dcc0e9815505a204ac0be8cf70a6a002c7b68041096a005c09782c5002216940298dab012203a4064816389623dd20aac1850266002c7b6804102aa066409541438266002c7b68185008204ac0a1819902ab013441641438b760042073c03d2195010e1bf901c8017002c2658010801706147b880a500820abc6d580e71ede002c741816b02c5002e0738f6f094e01041578dab03023dac241804307aa06147b8842f0022169405291b502aa1f243dc87bd19ee14d43d890430fba44c41ff91870a423b3c05681430015039e02082af1b56105400880e71d0610fc50485bb1dde06b4a558ece81cf06147b881811ed610bc00880a502d633dc58b87090f6e4e8c7b985bb03ce039c777443f830a3dc40c08f6b085e00442d280a5236a1ef482187dd230e14847678167021f043c4814181887e3db40c28f71202a33dc219901519ee26bc6d5805b014a2c5c3848729025e043408781811d0510fea75843f135e36aa21fc10d1d06043c76783e1014a111c216843f103a33da223c1130222306c25a8850830b0044293812a82733dd41668f5e802304e40208011092a0aba008c18519ee116c0084185830a36aa0e5cf5f1eea0b343a9418583963dac00884431eda0f5421680a5162e1c243db91731ee904e60208139010a33dc7b78011085a02942218f6d030a014c89e81399ede072c7b58011085a02940208e8308ae110c22d8f711eda33dc01e8155204e36ac3de87c1055e410c3898481230e432c3e48ecf02723bba19ac4810906) (ReplayFast.packedGroup 6 0x2622073c0ed01ce2cec3258b370c9a2c2c59e8313001e491492b845f16560fdc59f86910f2a20d441f87e10f564f941de83c309b615142a081ab0ce2441a076cb3d001e3a24075c3f7167d039e361864701ce279c00786190c3e2ce459b85cb23f5039e0078b3d1bfa2cfc88683ab25fa1a4c59c40dd8c3228ba064c261192d031e21a90191e6d02f64b1823912b102ce2bb8166814b19ac9eb408799863b0c13d8ec480a33824715827d193d01165a5840b296238fa020c027005a32da01cc9f114ea2a1a005c00708860112003c05119ee01140088f6f012e002c70b80a501663dac05e8f730952001c21a8f7109ea3a0c08181d3027203b2003c0bd1ee6002c70b805119ee011405280070226410c3878087284d001e0598f6b00a201140038eef00223dbc00580a5008225f40cb8505007212042418dab233e1204a2e8af7160a037201cc0a5001602cc70b8f6b12fa01440cb814129fa00447b780bd1ee612a41eb8cf700720ff43d787ad08c60ca429a81a91d9d02f60598f6b00a233dc022800b014a140427681971ee210d44be40b380a2011402080bd0166467a05ec041008a531c6d584810452107c028d015008a11140038eef0022002c70b80511d0605c4815933d23ba36ac74783e680a33dac0228445008214fc79181050016385c081806500223dbc1eb8047012e120c0288403017a1be43bf823d039502f60088f6f07ae120c0058e17008e014411b840280a3002c70b810300ca00447b783d7008e025c3da87af0efe1bb411a81ca808b01147b680071dde00447b780a500a216942e085bb1ee23dcc05e80c702e233dc219838b204d031e0088f6f0016385ca1b91dd1d9e14f46a540bd800e3bbc02885bb008201140ec80bd040e002c2e08e17281a21f41ce90ea817b051c0224051800e3bbc02281d900223dbc7b683db0016385c05280412056082467b817500723dc40af84331b56409c05e89af0f7a1ec47b587dd1252120428f918f01b9011606380511d0600447b78f6d01ce409c064872b0f762e8429a80451ee614f476780071dde075c0e9842d0016385c08180111ede129c04b80a50352006c93c8f71050e3dac4d780eb1ebe3aac6d540459eda00447b783db094e3a0c02880e70842032439587bb08ca172c5d087310f3a409c21680c70016385c0818069012e010460e8f75260a19442fd862b0c9e14fc79180450de2086407a853b1d9d03d60038eef06de3da40e88d31076e0e42064c0111ede3db4741805101ce409c21683db094e031c0058e17020601a404b80a50082461ca628ecf1ed214fc7918045019211943e586f3042e0baa064c0110191039e0058e1700223dbc1ed84a7014a1ee43de87bb208611948c394c51d9e3da4064c36f2609031e7418f6d00223dbc0058e17014a33dc01c80c9018e409a064c0c90016385c67b80511d06040c0088f6f1eda0f6c25380071dde025c052842d08663dc42e08f7501ce3dcc0e98bed0e561ccc3dd87c108ca108432880ed810e4302073c0071dde02940208c1b0176127424d81391b5603a49d081808193002c70b8cf71d0600447b78f6d094e02940648f6a80a3002c70b8e8300223dbc7b684a7014a12040288f6b090636ac07a8cf701934c1c02391b5018f1ef43e090430e26233444640519d0612047b680071dde01044d78dab00a233dc22a84510a1202ee2dd941c80a300447b780a500a2057c7b8405181d2002c70b810300223dbc25380071dde025c0528041089a1704a0e8f7303a604e4860404b842e468a003c007039200447b7800b1c2e02940288f6b008e04e402580bb085a11642208cf71eda03bc03d870d159d02ee0058e170192012c09c8051000e07240088f6f0016385c0738f6d018e2b3c076872d01764c1a073c04b027200447b780070952072404b84f502263a0c821806501ce455a076c139000e07240088f6f018e4efc56740bb82f202ea073c0ef1a09012e09c80111ede01447b580070952072404b800b1c2e3dc40738cf703563b3c0768535022a3a3c025411580223dbc04b80511ed6001c25481c90272039c67b83d7014a10b422283df1ed903b67b880111ede001c0288f6b012e12a40e4813901ce33dc1eb832b0fd21eec19a846281d73dd416c82d305d63da2003c0111ede001c2558f748097002c70b81eb032a4cf40644007800e3dd201fc063007d001e003804a807f42c48654007800e26bc7b54007800e3da416c81c7007e3dc40088f6f012e002c70b80e719ee03ac0328e83036236ac08a80ed00223dbc1eb800b1c2e011c1fe87af0f5a118c29a81ab1d1e3b3a075c0111ede025c01f8f71000e3da40e382d901ce33dc0058e1701d6032408ac42d1a5503ae0088f6f012e00fc7b880071ed2071c16c80e719ee04540758184822b00447b78097038e0b640738cf707ae002c70b804721ea1ecc19a83fc81cf018c21a80ef2162039a003c03f1ee23dcc0f580111ede002c70b804103d212dc46f8f5d00a23dac02383d7000e33dc0cd8063086a03bc073870b0e1a1ec41fe84831b5602647ba8587038607147678e83022a413c8e240079eea01447b981e9008212dc46f80111ede3d743168f6b0016385c7af90e91e4649d40d887711b561f3c00380ed890203d2028c00b1c2e26bc064403f807e3dcc02884ed0016385c07693070362)))) (q (q (ReplayFast.packedGroup 6 0x34c424a819882e3057c0b886810d3e208c1bd41718c3251ba06ec1790aea055413680bd07e211b4417815f263a02ac0b88015297603740e5417982aa09b405e83f10b3202ac0aa826d030a15d405e83f108da20bc0af931d02e248e44d681af0d8215ec0bc41cb935a06bc360857b099605e652981970ade16bc3f990891ff634f4509417182aa09b405e83f108da20bc0b88178835f1f54501823914b906160aa826d017a11b41f8882f02e206140bcc5a702f20e9c8564185830a05c42ba815504da02f41f8846d105e057c36a931d07de05e426390ad1a620b841af8d0f0d12066430c85df20da00740978d7483330d547638ede830b125405e417182aa09b405e859b07e102f60aa81790aea02f426680df034a05c43f6855e82f315d456d40bd82aa09b405585750996133485680bd02f20df4106918d06fa45941b1818504d60b820c2c619002a0d54a5d8edf1e7e3cb45ff816282f3055413685750156497c36a8b1f02f20e5c1aa8015030352ec60440bd8aea459405e867b06ce1b5205ec5750156055426390ad1a1e459426684c10302189c345925f06c60b8405e8271003a423c8d984a2817b132c2ba916524be0d8c055815504da1334106818506861af41a790ff0256058400780bd03321fac7bc8970817b244c05e41999dce37c476d8d471dd5061619781850d7d065e52981f51359061627891e0830323fc80241798daa19ec1b94171834a42ec6f2415f8da219ec1bc415582aa11c41f8859b02e20df41b083650da20554238815f07e20fbc055873d08da02740bc8297098e12542488d310286343c34485df0c320614a1e8355030206560268d8c830b343c01991ad03020c1c1814181802a0d54a5d8d0d0ac2276a0bcc09d215905c62ba815508e202ac0af86d507e219ec8038297013a36fc856415f8aae0fc20aac57502aa1b541b4916482ab027405585750cf21a2c33b8de5240e156c0d3836f02aa128c26584c70982133485694eb153a1bdc162862702be3a7401a918482bf15ec33b86750cf61a2c31390151d3a1404276834929be538c0af94f12976294c00a87e7076e0bca0afc68b02bd055633c920706de069c2ba855b1bca19ec368868b013a02ac37f8d710996131c26084cd211e42b454e8035058a05541068209076e0f2c9d58151031a537ca7182f302bf301c6208d1f22f1055636883cf0cee19d433d868b0c4e3a7428084ed0692064c6a694e6815715d41bf815f1d6e496497480ab02e20aea055c15f0aea0dfc36a925925d201f475b815524be08cc0558171851a42b2055c6770cf60dfc974857b057e414405583830996131c26090ad209e23fc4658d5105be05c42fb8e9d06aa14045ee8c3700162fdc6268c2f05ce314a0b8c015001e05c46998ff682e3003c00a8b4b154a2d4c4ba813110ae325454a416b86760e4a0b1cae103ea2dba0afc15506fe15d42ab84690daa0dfc33d8dbf268a0de426688de82ab01f474041419a8a44e209cc37d051a0e5c1bb411f833a0e0c9a3411d83ea4c8c35c83831c4a20f208dc0531d810466129800a822b03c493a803b2289044e2bb925e820b23dc69240e781ce046c59b40e7822a279c11e811301da1a2c0738a3d001e046408e8b3b1276220c33887ff0fbe48dc4bc8e6d033a1534082411d8226039c37e8a3c823303b44f38aef0232186459c80e7147a08f4089800f167e1b047bc87c716762c2c17f837f052a01f49238b1f1f3626946478e8f023a2b749284119822623a4076411393ce039c51e80ed14fa047c1c081191cea046c59b823d02260aec16194850c4a002c5778d2b06a2338c03b8988824f0984551411f81da186408d8b3714fa279c08f85b10f1d047e08d8b37157229f40738a3d13ce2ce417b823d114e047ca028b3b07062cfc6e09224823f2ce473a86368237187c07641198c3203b2089cb3901da044c1e783d107060d441a6898914fa1a6c73a82f7063a39a43c7411381da23a459c89e714fa324434d8e75022626248c8800b05ee045457780770502309c3af90330f1a460c68041158c4a03b2089ca7d1cea32440768351001503b60768115166d03b60738a3d1752044c59e80eb14fa1a5435a883b101e003c59f8e89167603b459c86e113cd044e08a8113166d045659e80eb0159044e0758a7d167a3a940758b3d01ce28f45d48559002903d6a3a879906b2080444f40eb81ea03aa082c543165503d607a82ff01ce28f41bf810516762cf400787951d1220ec68d880f0c2a2ce432782d5107209441c186af04220d741a04105967a039c51e8915001e1bf414a8853167e3a245d4863d166e19248128b0b015611aa07acb3d14b206741ca80e7147a162ca3a898903d603d41d08b3e81eb003c716879481db185468d40e7801e279c0768b370c9608ec07386ab1679039e0738ab901ea23a453e40f581da2cdc4f3823b0c964adc3c388050c32499c59c40ed8c3e03b459f80e71572003c59e80f51d12191c0068b3a81eb18544f38b3d14fa277c59c40ed81ce488c55c40e781ce29f40768b3d0d2a16344f340ed93ce0b940738a7d053e187c30c8b37167239d411d87671c81039e07389e707ee2cfc3608239001e03d42c180ec81eb192c076c61f166d039e59e83f7167e1e54073883f0f5620ec3b28b3d05fe20e41c189e705ca508c44c82512736) (ReplayFast.packedGroup 6 0x44641dc8dc71f923ed401b912306323dda0a0c0ab2531043e265806f016a03ec66c80bda232322c0d881ad194a043c663403f8c2a187c05a8621000e132c07d80ab0bc216940a0929902d601bc2f9911902ca00fc69b8d2f1916120c4c1403f9b2202f478c8fe11fc63f7c7d58fd51b92072425882cd086a00f4048803e817b02f459091f102e2396c21a8e8f21a235f47234171812e36440318fd71b963f9478d8fe7007a120c0e48d4f059a433c38a82e51c3105960b881650a362c546e581ad02b23b5c7478eac82cb059404b8063030a3f5c6e58fe51e363f9c7d6803d07ae120c0e48d4f10e600220c2d3ff15da118457141719a6e34e46978c8b0a36120c571416b932205ac69d91470cfd05ae0b291a100ee43120b2cf1902ca3f7a0a0c621016a132c055868d09a616f445d914706fe31e4095861f16ce144c346814100de08cc0b58d41263a0d7471d41419a8a259457b8141194a01dc4df416b9cc61a4488794fb0c8e2db209fcdc31f7628ac7838fbf1f2a3e747da84a903924a4205ec97f130211844bd40b5a1d2001c5d1867d0c2a18840a190ff0d063a62021cf1f07723f4a008c2ff1bdd001e34680070b6a4c72003c4cb0156010c30a858f16ce187c00385b9016a04fc11985f3017a133c30f815500224c2209fc0070086132c05593c50c2a187c26780b50b7201bc0a1813f00230d740088354827f34947e08fc51e923f1c09f8433112a28da05ac4d3099602d407d90ff0eb246b45d1944702ee013406ece8f1b19010e3468042800f001c00c8029099602ac346861f0b1e18542da80dd246e091c03740dd928e253432789488023185431080fb0bb2051c29490311746064a003c68d0b6a4c742da85b901f64b3430f86150156004400a8b4b06aa16d42dc84d30c42132c3468b010b221aec91b8155000e0b7c7f78271003a00b401881a911f1001e05a80070bfa3e746e180dd137e14fc13b83b482ab050c85491d281bb2c846e182b7137d004630f86210b72131430a84d301ba037c35785d90352004416f82db0b4d004617f801081bb134c26280dc822b2a044f592b7148103ee26585bf191a16ec2e084d3098a045431080fb0be6185430f823301563e2485491d302d6055459083550f7e0d720aac62102a905ae6dd86e9075642ac1d68355002a184c072415580c202f631080bd1e42288208ac61f0229050e8e9901907da17d208ac5bb231602ac265814323ba04520a1d02d267e17442fa41158d1a04540aa901f03fa16ec2e081a91ff23a3c1b3802f028614220aac0ab022a132c037861502aa16fc2dd8d8882ab131426784cb16a62d3c10185bb16962de42e08ac10c9e4fac0f5815516c63f0c53c41558c9e172c34b86451692429c8e8838316d20a142d34115822a1a342df931c827f3e8c7a4827d1a490456265806f21fe16ec26284d30c2a106c103801703b60764374841b06ba0454686833f140e274c4ad91351395045613992bf0b4d04169fa80148157132c05540dd8b22039205ec9db00c21d5457540ab8b9e51e492280ab08ee2ea448840ab8b9e1a3415a923906d218ea02fc39926c5014600d802f24121572025c6af28790046827943c800b15d400280ab049200442f9804a8023132c2ba800501560924346931d24ae17c430a861f062e0054648805f06aa2d2c06e82530021012e3e884a2800b02f492b8575017a1a3498e80ab000a012c0d38d170c2a005430f8b4b06aa1884265805f01ba094c003827100a200748d640dd802a29ac5508a15152a0b940fa80cd252d01461aa827304e235442e9903100a235cc0c88d4480bf00544f7404b8aea02f4346931d000a005431086151b12187c1aa8b4b00960374341867d0ba251bca05800b00be27ba06ec9fb0be9017e13c83b4809702f42ba868d263a362430f8d31000a15d405e868d263a0d5402586210c2a1dec8e98015169627ec81d8271020a06548d6404b8aea12548b24005800a0bfc2ba80bd0d1a4c7426084cd0096513c2fa904f0cfa187ca1e404b85fe15d405e9259267e101420384dd289a481c1b481a7269a00ca002c2ff0aea02f4346931d24b2185405592bf01ba055404d81a5034e0d8c002855b0d0640c42fa90ad22fa4054132805e800b026c30f8615257e09442ba86210d1a14d4240857b0aaa42b43cd8265099634c435793191a3217442f780352816128c6b886ff001e05ac02580050a1a144c0b881990d7220f43fc85ab01cd001619784f1028e2c846e8800480970c4c2f0804b217e526419793cd1e11012e278853302a2012c08a813f19b61f2466c413f830a3c0c09f8efa830b0f5c3e4938501e23c0208accd71dfe3bdc78b8f1104fa18b408a404b997a3384738804b19ae3bfc77b8f1101e209f43b5404b830a336c66a8c97199e025c1eb81d10206012a0c2c4311e323c047868ef91bf612ac078903882d71abc95f825102d60cbc2868513030a3b9c7728ee3199610c43e4418582e206140cccb4b02c64a7442d82d4830b1b0c00792f70c8e05e607381f5143505c65a886c1001e039c0fa90ef1b9a287a0b5d24f1dbe3cb43f541558aea157c2d383ab03d20e9c3b740dda57e1a3448883f1105e0fbc2d383a702d502f62ba815504da02f423683f1105e0fbc0af931d02f203740b882ff0b4e0cec1d3948d02d505c61f883ef02e2)) (q (ReplayFast.packedGroup 6 0x406a0b5c68b0d4242549648351029e13848ba9101079e0e040b5414f943a4ff2067c12b0596033c15b814f09c2045c50e42b7819e0b2c286868709ba3fe419282b7062e25f2192c5f325450c5e07f8c9a81a74b241a8812b01a60c5a190d17522024d8a18bc2cb060f474c30f8640860737b46f488d281a7023404580d329e50bce0f88e8482af055c45042ef85ee1a6c3c687a110260c8430184d702664292168c2d102310bae662911485cf1df467d843508663dda16dc2d91fce3f742188d3e85b30b647ed84331a690b6621784351a750b4641183ca859f1b2c44842b7a1fe03fc0b041578596218c15b81570a9d0b2e3008c9904fa09ec70242b790c64e42157c4152a050ab65199458855309dc675429985ee4f8c1c4936d04ee209214bc78b0b010a3e8f88e48851718346484289865a31f2103cc9d040d0a1e2e3884e84e7171c29c823d25cd011688880cd12be09cc321898b0d1a0a1c3588629008a00541ac931d258e133482a40458c2a1e544198ffb12a60a1c00291112132011411983110816193c9db8d4a808b0dfc35885a50c422a8c29993cd008a071c45040458d6204ac2d29415008a0944246428784e619144c142738d862102008c95f12a625f411e85e1050e10248d5812b0c32004471c8e0d0d7a09843208e4b194610cc8e98e46802318644be823d04e60a1c8d5868b08164024403878b246e0dfc185857305ea14949648c8106a6071c1458010850f1a2c85b42738702044c4be89531306010c4748966836b06d4591425f900208f412f426d8a2e039a132c64b0b05091e65a83be846b18944ea421987361ce210bc3a10159081e0eb91e4807f00fc816404180360102100c34f19f9077e006923c800703e400140bb81fe02ea0eed2130a6506ce01d81b283a302746db41cf8b2a1aea0e5c4df07d5071e1938fa0833310b485c4149801a05220cac56f054e0aa489b4185824a15bc8e741718c3e32c20b5c61f049105960038af082ab00140374145860a40fa0a0ccc5035104fe2a8863c8273500c54a410f8be640bc42a40fba09e214a06fc00f0fb103761bf86e501a2198a062c37f19c902d62958488815708f417285e51599010e1fc8649047a3e1c29c403f800a4a0201bc00d0159001e265868d000e0ad405591dd06fe131423c4007899602ac01f806f0be200dc00380b5002a01bc34680430486091405ec2ff259e32ca05ac4d301f602ac265803f006e001c0219475070224d41b582dd00be23f2021cb1d16a24e747444007815603ec00380b5007d00de265803f00de17c430a80ab006e1b0c05e86c300de08cc34690dd0c8a010c17f939d120e090c1228cb2817b1b2c6104037899600fc0378037000e03ec05584c509a6144c2e186d3082a031405e9363002a0bfc1ba8e8f0a110316014801925c2091a05ec8ff209e005205ace6d26ca0052021cf3b14e100fe055861f0c2a00fc02184cb169e4fac5a58849166501ee32786e110b63a82021c4cb0c3e2c4a01fc61f228e2d4a01bc0370c42185430f80b5000e132c07d80ab0d1a134c262814323a617c4017801f09be02c4021803f239a01ec48181931d1e051432f815502720d5203dc903033500fe2e186d309be0b3c01f93c10d120d646488505258a3754005801512d62d2c129895a807f0b3ca3e803f01b9010e45d837f215100fe1ac8325225100de00384cb015600dc252847b00f500de30f8615006e2d2c01f8151016a188400384cb01f602ac94c80c5017a018c0218fab1f5e3ec404b91a1218a04fc06f92bf1ec61c6c12982d70be63e7487a91f102f61cb40c38e93190e38ba06fcfb11f1e18b45a74043817a018c07d80b5018a02ac94c80370c2a187c00384cb00863c6478e8f1f012e431409f82cd04fa09ec8828ee51de61fbc85592bf1e1a3be436c8ccc808702f40559299006e00fc30a861f000e132c0218fe1218a09f413d8f591f063efc8558c9106963f441dc8ab4808702f403180fb016a031405592990996187c01b8615169600fc0a885a5027e010c7f182cd021e3dfc13d88ab01be2812087c063257e3e5c63b8ef50ea21c340fc813d07723d548558fcc80872d2c2d290c504fa09ec021810f169d010e7ad8f851f8242ac648834b00862ad2087c09700c60b3406fc64f28d902f607d80b501564a6401b86150c3e132c66c8d3b1a6e2d3c6e9862d1a124afc05e8632818b031466c80f31a2500de00380fb021e050403d8037018b03c40778f0080f701ec25484b11fc501ee7f084ab1fd100de265806f028205940878063007e054430a800701f6169401b80df1e3a3e0c7d790ab1fa2071c1dc82cb0e9a07e201bc4cb00de05040b2810f0b4a03ec003803f02a217cc01b803d015601ec062813f1e3a3ebc0e381c505e63efc7e88eaf076e0cb400a41658122025c88c8dc880f7054418c807b05ae3ec209fc0fb0392073c0e98ebd1d1e39ca03dc06302a21fec18c87090e9a3c0403d81f91f3a47c41db818702f600547178e93062653ba06fc5a501f6132c003803f02a201bc2f9810f028200dc2f880b50c2a1a340b292bf257232447cc80df223204fc19383310d1240d47fc8c8482cb00f40318f7f1de63d8c7c2809703920b3490690cf0e9a07e488c82e523ee36ba01bc0631faa3f647d38f0f1fb6025c25480f303920b34906874d03f2) (q (ReplayFast.packedGroup 6 0x24404a92b70f0e1dd416540b9924e0a4c001809301225194472856f017206f409081bb03d6080205cc7470eea0a4c03580031166249c04880950595000e001806b124e02e445f921903ea1d1439b80bf10de04944448e850c4a22da05fc06b000622240358003124e02fc23f88b0817f01ac00180b9117e48643a2906f124e14e430f88c08173000c03589270172030c05f80c1000e2304067886f28ca22c430c8889123e14e411e82530d36171c3c388050eca203c80482810c0610c439040cf800601ac00388c1012602440f78125036e1d148378d030621000e44d8003019e233a001c9270c3e000c11f82391145000e49383170c3201ac1248927012e024404a891f000636646d092bf1b2e36942fe8d9f0c4a498a001c06b049203541498093012e025437f80031d963cc408d8207257e4f7c7948d1510d9000e035800281ab249c035809701220d3c30c86251e8a3674931840d0dfe158447940cf85ee024404a82e504720352035c303124e0bb434e809100d6039c43d8957019e233a035c92708fe0bb4181892700d61a2c149837f0daa15e407388e1119e48643a2906f237208cc6aa4303924e0c0c2b2868b246d0c0e49382ed0126025c18187410fbe0ca4192430380d60c0c487809301220c840dd81ef10f50c8617689270126025c19083298a8a15ec72e4321924e51943f1906f1136233c29c800712310bb617680e7000e0c84192c06b121d0c860358931064224642b5809701221924245432186fe249c0898904860f159491b42ed925601ac0498097060648643a087df1ac6243a035c29311c201ac49382ed060e1a2c1498093012e48640fa87450e9241bc3d491b9077e08cc1c18db306fe48dc161854d0a96359475f406b85da01ac07342ed85da24aa183c2ed1256249c345837f246e233c97d854d1cd90bb61768307124d0c5e30f8926827f0a5409f43078d160a5491b922b0d0a04fe09f924685db0c0c176837f0d82249c183890b0ae2497c2b9893924321d2c36686490c3e24fa183c37f060e249c92f857301cd0c1e4938097012a0c1c90f8635123e185c48c430790361d2c90c430385262382176c37f124e15d492f42cb911e0ade30f88e6816f125405b42938526249c157c52500350686048809503410a4e49382931a5221ea149c0e711d202444ab88ce84df17841244267872e3ef49b142618a664f346274259873a0e7a12bc293049908d670382ba844744b4161402585f600920b5c8ad02322352019c83100ae00ca0abd0c91e0a334c6fb8efd008e25420a7c9d303ea27fa08bcd451bed034e4d18976819f0eac37240af84de4ae481d408b8b8e108a043cbc90da9017e10f8cc080bb1b0403f405784460884565905e8037006c30f92c906a2015c84a812b133e017430c89eb138627a483e87870f02201402f89b30c961e5a02fd2c9212a270c4f489eb0b8e226c44b86a106a2254c1db829f06fe26144f286c510260bbc1ec84d904ae096431289d507f61be4089877f04da0bb4719405da5920d4402b812b12a6267c02e8e4b13d2464c4d9837f022609b411a405da5920d4402b9095133e0fd430c89eb138627a483e85c723261e1c4d988051d9217a4250887880af187c31292c906a24254095899f21e2270c4ee89e908124aec3248bcf1c25006e30c801a805f103c02b82c2803718949648351212a033c069801b04c200bc02a840b1ba2022c129830705cd01562f9805d20f20922017c01b01f201548c780af093e3b2200dc08701a64b241a8802f00be42542058dd10036022e0928966803704cc35092c906a245dc1bf90950d16094c34d801b079e0e0c880831b09c2045c3c787930d1216c440785c5263e180c2f7841505cd006e1bf80f722ea389c00d81130161021e02f837f25920d44017917701a6048484a81570816259c12982f70d36021c40588110b621c1498f831d217e49641c185f5079e12844264087a5920d44090840b212a00bc8bb80d302ae259c34d82f704a6017c1bf8087079e0e0c18e878f0b623a52043d2c906a200bc20580f725920d4430f82b7055e4c7a02fd2c906a200bc8bb80d302424254a7d805f02ae022a02fc08704ce017ca7d4087a65a006c8ba405fa86e08e40d58086805f2154069812125920d4484a802f029e055c9ea805e829f53ec045c14f0f0e4adc4b3405fa5920d4402f80d326c60dbc73081211aed00be9648351212a0c8484a92c906a2034c1be9437024200b400d802f011644ec1e38d7680bf4b241a8909500be50dc1be8379079a0dda02fd2c906a253ec02f82f502d64c9a02fc6a125921a2c1be932f00be0de40e58d570d1213747fc416b8f0e053e402840b19be3a52069d2c9212a034a067d2c9212a033c069cfef194e208c80240cf8d424b241a890950d16034c067816b05964ff42868117029d0b2e02a84e105960e0484742cba12a4b241a8925f059645d488083ce8597273c284416ba5920d440958e610595033e84a92c906a21a840958e610d160b2c06782b706061424283868702d50c0e96486a1212a0d440959155062e17cc192920927fa47142aa8302864b1a842f885f325920d4484a91550d160dfc97089b7048a24da18bd2c906a242541248cc506fe0afca3a91c525520dbc18142b78d424b241a890950d160adc690430382c20c0c4be42b78792) (ReplayFast.packedGroup 6 0x2312135c2ff074e09ac9cd432b864e0c940038795168d0ca635a86930f2a2d32193d147064b0fdc35c86b50d261e543588b6b0c362d32190cb412952290218ecd110cc219ac8724319a446451c0738ac103ea376c1df87a521320fdc54292b713dd000e00191a2862f000c83441b3800606ca181c0030e490bb600183188013000c00442cb8006433a15bc003082d0ab600183c48547000c9af429380064cc2140c0031bd5098e00190c084bb000c393425b8006455a115c0030ff5086600190f4842f000c80542078006435a100c0070c4d03d605c80f4836f4b1c3e984c71361031e0639494813f06dc2e38219013e26d4100864b24ce201c3c5820727ae0bdc1888a63138a2c8c0d88268840f081c2899023069e1b5c069842d0c32027c4da81b70402192c93388070f160c2c17a81bb0bc2092410c9147156e085c1728aaf0155085e4aa851713e5081e04f89b5036e08043259267100e1e2c18885e104920864848820720460d3c55b82e5024a2552103c09f136a06dc100864b24ce201c3c583110d7a4b046a54201813e28ea0ddc69d0d160ab20dbc6190432027c36b80d30bc22b24526823f049227dc05582e500e63cd435e9091018e324a0d2c64b047e3a6a0d0c25b2635027e0d084cb0d3a027c0d286e503d239720d3c1a703e207bc56241a792de07d44ca409f8bc2026404f92d3125a4ba449786d30ade14dc25141a58342068e856868b0e720b741bf8e23057d06868a3837f0af2497a08dc6bd0035045e03b843904be1f0a052c6c70149043e3c086c705dd034e59a80d3022e0c8c08d86250c36488c1fb822b021d046e59a80d3022e0c8c3128b6516be27e42678b591ef9045e3108b0315fd043e5a589f906aa046454840d38d62034c087811711ea185457e86930236275473288330f1a02e453782f704a60c741c180f4823728944ea82391b4e0e84537411781a61884087c2171659041651d94a91659034e069862115d9034e08783230d6204140698014821f043c1918105002a0eac97e8117136a0b3ca548f79149d045e5258ac716b62d749ed89f50d26191c73282b322190416358861b07ee08ac05683550209043e3108007144a2aac57d861515fa1a4c72682e513a904261248166820b2a2c5ad811913e9034e1bf92d505fe0eac354861b257e50f2067c14114b1030e51781188183094c2d8823d0c61008e15182a71e5d00868118021065a008a054c4b708e9028e0038b28812f4d440d1409586ba04ac10580d3022d024e912829507063a1c2a940919f7a22a2035c64709f9000e04880930006025441a86b50d26247c8a3806b0c360c8a049c003012a20d43ca892a8123000c04a8835018101ae001806b012a20d435c8515011f1ac4075406b812a20d4001908300d6025441a80c311ad01ae051806b0006025441a8e65123e1a9435883b706aa1754047809301221b9498d93e91d720bec519916706de0dac46f829b0a5e35ec5f580a910d102563a180a300d6033c04a890500fa025c48c80072432039a04bc095121e1f8484c80030126025c08282330616224433886cb0a8d041615c80a2812b22f43b9806b01220254a12889a819f033c24087730146000c48c806f046604145d488bc820b024404a9488819f000c05680a30006033c49594a90dfa22f2067ce1f0005028e06780031246487c40b88370f2a0414051892a820b025c04a800f1b35033e001806b020a033c4a58795106a1d0c49f8007243224e2082c0cf0006041440b88370f2a1ad44a18693021104160678105123e185448c4105800601ac04b80950d2618d435a8943106a001c3a192191279033e001806b076e0fdc00a40a3800601ac1db810480d7000c051810f0236000c0d080cf01462384056806b0f2a0e844a541a191c2000c01b810f0146000c08dc11b0f2a250a08dd22311c1033e0878003019e046c00180a30f2a043c47083a11285046e119823d047e000c051879511c222bc2ac8888821f028c06080028213185448f40c380061a4406140e3864e4ef2067c0ad0146234434a80c38d6a000a060c6151cca247a051c8e1106a028c40a8919243e000c01b8922814720d405180c101860014001806f22321a3498e8ba901aa033c6c040d58a960fc2067c37d057e0314001800500de1a3498e86b1011e0dbc2a88371034a069c4ec847d04ba0394087842507e5030e41a80c10d1a4c7400390990af2233c869868d263a127c42a40c1a13203042e780c3119e46e411989a90be9030e2e7863b248a0424346931d0c2a2df4061836f0aa2098a061c093012235fc4de8d848183000c346931d000e00fc06080c300de4174910936301c6188487640c38d1a4c7401f80c10e7a025c048849f1b62185448f88cf04a6226a060c097012202546da849f18f100fe488803e81470e5452c926b05fe0384001800701721cf405f806f000a028a05fc39524d60df491083cb0696099a05cc68d14b20e541be94750b16075c7c6406b9106498490f40038526000c05c8875024a000c14980c111ca249c0018293112601ac4598007017e1864473891f03424f7466f40c180060a4c44980b910ea01ac4598927012602442b781bd0e8a1d1c39b8775017e0684473862305e6236a05fc003052601ac45989270c960ada05cc0030526224c00182930172232403588b3124e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb20abc15704c70254511415795ee29b434a858d13a9030e8a3811d168a055c05280c307ee0d4c53f800f13d2246c353852d0c32459c5a0825319ba28fc0d18025161a2d0c32286c30b960bbc42241578186047408d8b44818704745a283f70c3229fc4f4811d168a030c5a0411d82ae04748a392230d4e050c13180e7014a2d040fa8693105648ca131c3f701590916358830b1b4e1e2ca1793d2823b04740a1815787ee055a08ed1470c360c8c19392230d4e039c08e80a4848709ac41a800f103208c6363831c841b0c1485a41cfa3d252a446c4157a44600520a7c67d2455050e04a833a827321dc36382728263040c15640f5a0ce1ae2068ce350b5900be954802e817b003ca7d93a7221d02e60e98262812b02e404a85f10486091434680bc81732ea404a86151922187c02a8355002a2d2c4f78119150902c605c814e814f0dfc6a890a3002e083457483a906e9025604a868d06fe388c7ff409586fe185405890fd0c42001c02a806f0c3e025406885f50d0a4e6c34686d50af2051c85f8909030e3ffc34182c11102275c053904f0b2e050c98840d18162001c1bf868d0bde1b5417f93190af102e65a5813904a607d453540b19ffe26bc30a861f00de188402a8007053e26dc2fa82710ba20d547ff8d2b001643648e982f11a1a053c0ab4097803a02c411140558172187c003805507021a3436a80d10f3251d423e835903f615e4260809681ab32b465086d91955034606882dd00aa1a341c086d5000e4b8c1cc90ad0af10346003805507021a3467f8381057e1a3471140558c421a341c086d520f6073c34683810daa08c40688383000e003c07a92e30c2a187c13292c717520dac05c80d506de0a4407383591d2e15ec9ca89cf10aa015411982450be21394347941109fe048413f82b702622be215bcb6b285e42148408ea884ff09fc28a867f05b109fe098939f16a509961c0868d20f6001c11886d501fe02ec125cf7b06de3a5a118c62107021a3483d94750f32001c103d3cb01fe02ec8cf9441041103d6971861f073603d20e7d21722dd07367508d3d09620e2417b87ab0f161c141de83bf2372418c07981c9056d0556326807e827f1b148e140df8462173417f92cf0d1a0c9465940c1847e0992052c9cd01822aec30f807580ea29844e680c11576073c55e8ac106aa00547fe811880eb0fdc4e68ac300ea039c0aa8ab701be2b040528343027e173c50d81cf157a399441a8b25213219c4993415581be2b040528a1b15861b0403a80e7000a2ac43a79110827f029450d80df15822b0c3608075001e4a2c55f40a581be2b0403a8ac301ce073c55e813f0afe2adc0aa8233014a2aec7328835000a2ea45588e7d157d055603a80e7158604fc2bf8ab701be2b040e6820702aa2aea103c1cf15862afc06f8ac10d8201d40078abd1cca3ea441a41cd80fa059a09fc0df15822b0c0e78e1b1ca61adc56c40df939a187c55d80c1847a02960e78abd0b8e01d400780a514c202b456080c1157e037c56186c11e96192c50d91b90f021e344e6869b0d6e41da06fc1cf157a045c4e640c19106200c32186c300ea037a052c1cf157a171c0608abf0c8602947f98ac0814b030455f864300ea003c0e78abd139a41ac40280a508262b0a052c1cf157a189405240c180ea003c0e78abd139a030450d864b19be201420983f7158503060e78abd039a2b0434585c700ea039c0608ab10c92179c3ff8ffb05fe0fdc429923715860e0c76c813f156d03060e68ac1039e1a8c345837f05fe0a54923800501823e6c7478ff910ae1bbc718834f1a9107360e78abd0b8e1784349834304d6092c4198ab11ff6030603a80e7039e2af41fb8853000a2b0c1c18ed9156d01d64e68007157608f403a8ac10182298413588351002001c55d81cf157a171c2f3864909962ac2060c0751582001c55d81cf074a2af203ac34d000e2aec4e681cf06be0734a328abd14c2094c11e869b053e171c46e8117018216c456180750ec21e3c405827f20ee3a9c166838d0caa081a0e6c62521fe14944b689cd155201dc0038abb039e2af42e3823d06c20d44175842f1a920732175c00719da0bac6a48ca486a3001c8e9864107c20d421b0c00719e20bac6a48ca886a3132c1a8435f800e2aec50d823f06862b040e78abd139a337c403878b256e0c4453094651a910d4636f8cea86872aec50d864b039e2af46de89cc839f18645608351000e2aec47189cd047a0d0c50d81cf15861e5441a88711002220c55f41cfa5fa4c6c0e783b101590d0e30c834315810d461a892fd0756185455d80ad0c322b021a8c351157e1864560887114360d0ea54834286a32b0c360800f0c322b046fe86430687185455d40a5a28e029208bc69b0b621e3c9e49076814b11fc47189cd0c3e2aec11e81171562003c2e383b30346286c3258cdf100a029441441179552039c48b896d139a0d0c6838116869b189455443438c3e2aea1a0c5a10d92529219fc2f724d90cee9228911172623b48f1916729020b748564335800a0422118c24304610cc603086f4865709ac41a88191d122b9a193c51501cd0c961228e2100dd09ae135861b064e0ca2135c2ff064e0c9435c85130f2a0cac19484cb1a4652a413584d3098a0cc4072904f273616440fe8147239a1efc270816712060e3c0c94331a59e) (ReplayFast.packedGroup 6 0x17c5d884a304f604ec5d7405f80ca03bc03c81390d1a1a2c24a805f187e189c254860d0172533c60c405f80f2072403280ef0272018c346868b04f6017c214806c80bf1a34893805f182e308c2548ef482270a6434686750d1619e461d8bf90226132c0ee853309ea05440c38bdf179a2294821870f036204f487b8bb5181a017c60f411385322fe433a868b0cf2044c0ee8533233e061c07c8ba51799044e08984b118c1044e14c8bf90b4a044c63084f517be05642d281c9187603c4031868b059a05be115874d03f20edca1a411385322fe40e48c3b01e2018c62c84ad18c20024166872d04ba1fc40898bdf052205640c3888d1799044e5fc81c90d1a1a2c0bd85850db23154895832d1a9a2f3203cc13900ae01a4032868d0cea1a2c33c807917ca044c63884f503ba09e46334113988604e402b80650d1a10d42198c5f18ce102424e84b5045251ac24084cb177a305403681cc80f319d433c81330a1604cc621868d0d1601e413d8627185218344334079853230040ac81c5188631d416680f100ae1a2c0898c5f007a10c4165807918ce12ac1db8c6d24c604ec2fb8c2923323fb2089cc43059a1a342048491093a31b40898bbc82d305b4095406980d204e622b94d080d301a45fb813900ca1a3402b816902de132c2048c49086213d4625416f80ae1b3c34686d10d1609840b784f5010e312c2188c49081206c4120416980ae01a403286cf0d1a1a2c62785c3086a10cc1308c491896016c0cd406980ca04e40348c370d1a2d5c627816900ae10d42198c491896102425a82290902132c120946b181234340e6c26d068d05a65ab81d901fe133c107816929c901a68458069039a133c84580ff0da20f2c0f2820880d3422c346868b00ae099413084cb0b8210240348c4e84cb422c0e6c6cf0da209940ba94f5010d01e60788078827319d433c850b10ce11040328c510d162f7461b81d318a60b3425881cd02a2536c09c41cd80c630dc078822b0e12096c82186cf0da204f444682a31812021c0e6800a84fb0a9c6e742798862132c2048c5e80d310d462440658cea19e4034850b0a2601a45ce868d0d16219c20a844100ae0194265852708122e545c891f306b209ac3e2843680cb11045c1868b0a662e440a8844103a601945c78299030e2e1c5c0888d0e5a2e7c0ccc4b1001101a65ce868b04f204345cd84f500d2115c2994069972e12b40348b8f0d1a1a2c26784cb0b8210245c38b9503920f545cf800921e60c24210410d971e1b4434581f3170204349e7911516fe0b0c5c482a72a020664267805684f32e440bd816d29bd09960b68169211507e60e481f880db09940368b8904f63012036c27d00d909965c78c0704f2306210fc68d0da2087c13242998d160ce2148c68b0a6616e4433427f971e10d461d4001978a1d5c000427180ae0c9ca5e426983e62f1a11bc237188903665ca8b97171203645c54237987630f460380d9183103a607880e91761012611b8b9500922e22132d03f0491098e3469184848f32e44e54241989212745d94237807a00ec60641cd80b21c8a09cc13917b90606346868b049206020dac52b293105c636794b32981055e3468de7295251ea09ccb9102b22fda042c08509ea5392089c4ab0eb9016e02d917a81c32e2c5cb85fd173d015e070861900ad041e40c86cd10ae0732049c64b1b25015e579805702ae03844ea861f15e23df457a40618bee0b4202bc057036a2be202bc0e104c605c4070861f15e2024c030826306fe0a540838649154e00146628057207d041e070868b04c648dc30f8af1012608cc93388030661024e15c826280c32754070861f15e208cc0498061076e0c4c2fb8c9104a6002c1a9815104a6207c9f08139053241cc27482e305d2195408380b881270dfc131406194da038430f8af10b8e1a5c131815701c2187c578823300c23d2c3248ae301c21a2c089907b01262bb20a9c7a5048d024e073857f05fe024a001c23d0d2e04e412982f70712000c839881f09d2099432e400387120bdc34b85c7254e4f8442b885910be090411b90990eb61e4440687ab0bfe41f4083924d077e0f740a981c500050956366878b1032215c3c786970b8e0954750907d071249348b0880904cb041c32b865502a60ab2131c0e10c3e055c0308af1050e288a0dacb0301c1055e0ab856501c21a2c91b8eb1000a3d920b2c1b504d1055e4ea80e10c3e2bc466f88070eee1eac2b280e11e2a15c41ad856b154e001455540e195ee03840ab826502ca0184056826b106a098c40c426595ee09fc0038157801e2bdc070815700c20994135883510322bd43238a2284cb2bdc53686950d6a20d484c8a23256e27520abc157012a2bc20abc0e115ee0184056826b106e055c3ec82638c862bd20abc27115ed03860708af115ee02b457b80e102ae098c132826b106e018414887d9056e288c4388200856f2bc43248af704d620f43fc82b7144e286444281f5000a358451242b781ce2bdc13588331ff620fc17f8871052a214c743838326d22a9c5568ed9070e2aaa148caf704ff2bc4138cc3913a9099607091d484c72bdc070803715e1055ea548af081c32bdc030815704d620fc41b87ab04c6001c4ea8265271635e457280e122822a9a132c143000e001457b826b106a42644ea93270ce2173c0738af9164a)) (q (ReplayFast.packedGroup 6 0x1b44893824916fe117414f91f90906016438c8b810f6624a422b8b9a80bf09a4620403d805e078c04d800100a6016c30d842d0d16113c26880a905c2017c08e879b07462dd4a6e8355007a060461b800b053e254202fc001099e00bc25b845700b6014c21686750cf2168c286853500be01940318c2d186a305c2578b6080c7000422b844f00b6018c62d8c3f18de31ac611827b291501960298c6529c244ac62540638002113c02d842d07b6409c3dc87c10f761c4c4258c4518c230ac01e88c680bf016c0298b9717322e345cf80e10c5a119a02dc05f00b6000402986750cf20d0430d8275005245ac83a405f8002133c268802f096e014c36786750cf61b4433c805f0a1a079c54e80d705be0dca02fc4570001016e36880010c364afc10f82bb08ae133c02986750cf214340da832f189e055c0c040538886000601780010a02014a000c00100be015c02d843509960192029c05f00ae016c21a868d0002132c2048bdf005e16ec5fc81c504fe3184166815d01e212f428986750b12354c62d84ab05460a040d98c1f06260a2c60640018cea017c289868b0cf200bc02b805b086601e428681f30d1a45e421a800108120cdc5e680f923263b8402980628003017c02b805b0cea144c33c802f086601e428684b703e610d40348bcd178e12748ca822928d617dc00094f080d3017c02b805b005e10cc03c84350cea144c34586790a1a07cc346917900ae09b49e691931dc2014c337826317be318462482cd02fe018c5fc849500d2316a03cc1f30d164f342808bd102da312a02dc05f00b62e0c08681f3170205b45c8405b971e017c2898133173e0b3401784b70cea016c2dd81710b12132c5c38d5301e6056c5cc84ab055a4e8408081a91709016e02f81f317022e3c02b813300b62e545cf82cd17222dec346868b001e4f341369179064e05fc5698b8701823b840298063092a2e64034c12f0956040415640638d1a1b443eb40538da2014c71b405b80be144c34686750cf207cc286805b1701017e02f8b9100be2e6c017868b00d22e5c2dc84f117062e7c2578b8f059a14cc0a88299030e2e1c0988b8080bf00bc346805f097a018c0348c4118ba1024a5a83e1232a14042408bbb0e3a4aa45f18bd3017209f4609406989da00ba031c05f005e018c2768c4080c7017c01786cf0d1a1b4403184810ce6132c276850100d2498c24a85f70c1a2eec612827b0eae304c124845d053e01641dd816102a20242034c02f00be018c276850117c631cc16684cd090203c4346868b18d60f5c31384ab005e12f42fb860d0f9a309431688611866347462b406380ae03c4017805f097a15ec33a80bb09da2ff42808c7317c60b340ac806302e216246a98c6b09564e841568bef020206a2031c68d0d1601a4569405f80ae00bc2bd868d0d16017c204806300ca2b4c2dc8069801e03d40e0406580ae1a342048063005e1a2c61d8c59017616e45fc853318c213c40a882cd095e2f7c1568c490206061c5e6405f89961334017868b0d1a1b3c33986770cea017c8f1859f05be53da02fc02f096e19ec36880051b7e168a017c6750cf2017c017850680c7194c21a843318b100be077805f00f204e402b806900ca1b3c346802f0b4a132c26985c30812018c21a86750cf2142c0f981691799018e07880630cea19e463982cd0962142c0b9828918ae075436c916304b500be07780650272017c017806900f212d4089868d0d16109a089c0570cea1a2c33c842b0a1617dc3068113086a4f340f9816d1799044e07880630d1631746128c73007a0c0c62b832d06b20d540a883b71f0100be077805f02721b3c34686d10812127480c83e1090219cc38e92a9005e02e4a78827117762f4c72b81b1058a3e2c5fe40ef80be04e402b80650d1a1b44620843304fe30f420483e10452301c265802f04e1017e09c868d00be01a433c86750d16102426581dd07c2124480c91fd22f60074368802f19761b3c2ad867b14ed02e6306806c80bf01a409c829900f20194089805f099602e402b8bf508622fec346868b0c4e4aec3068b708173015c218868d0d16132c569813d01de2fc43468057086202e45f0817b123a262a077c05708621a3434584cb15a604f40e480ef09a604cc0ac80b918d20a4416684b1030e06cc5e88c0f0362463c5db40b98d1a00f405c84b1095231bc09d8d6f185502e60e482ed02de0b341638c2b017230d20b7c1c901de1694031868b02dd04f60e480ef0b4a144c031868b187a13d46228bdb0962056409e825b0ea207e4100887f0bee0c0a09ecc45299e0b4c60c8c2d0173183495f405f8272015c032806900f2044c14c868d0cea1a2c33c81dd0a6613d40a88187027a03bc02f8ad3237e467c07c8167267606646228c1917b62f1c25894cf020602e20ccc68d26764aec13d8bc503622eba09ec06317ea2f5c5e080f103a62234601872d059a12c410c405f80d204e43458533030e054433c867503ba13d4032807901de072402f8bbf178e2f5416684b103660a041518bc306260a2c5e2405f80f2072409c868b0a66054403486790cea077427a806500c6017c78587090e1a1ca44468bdb03322f9a02fc069027219e433a868b03ba13d4032868d00be2f6c13d86270c1a2f6202fc1390d1614cc0a880690cf219d40ee80650d9e040c452872d0362) (q (ReplayFast.packedGroup 6 0x488c0568b47070229fc031907b0021018e849883d0ff220cc7fd8e7880bf00041c086d5016608cc0568da714fd01365a3925b0356358a024c6c100c900ee17b83890f0900be32486c10bd60a5c8ed4011805e001c596802f00c60214008803b009227e4a32809f138a186459a838513ee47d412a4049809200ec599404980c60214008802f28ca027c30c8b350d820124546810709962c6a024c09f166a1b04017801128ca021413991a50c21004601d805f1322013402f803b005e26444a9804912de027c59a86c10c4a186400889990182171c0b2405b8c4a004201dc11d166a016c03c808700d223645ae832b0c8e01b401d4069810e047459a86c11662454c2b28068810f01e404388d9059e52e40e7408780b60474195808580da01e45968649161101b6265802e80d3000408e8b35248601b202dc02f000e016a019c37f0065017e034808500be034c0928e8d13c9021602f80570c4a2cca03cc007005d017e02f8b33000205446a5802f0b4a084c28d811d166a424c76a8835046602cc03485e500db48dc51d4069805e001c596405f805e012430f89e500ee18640528b2d165e027c8b880ab1ece28ec0358b08805f01b459a804900be01a401780630c3e069c03c8995132e254c2b7823d1a961b048ce83110c86192c84c899b02a6258203cc02f0092069c02f806900c6187c092807916aa27cc17f823d06221e2484c87490f4a0efc88d838314924d1402c819d037101e602f8069005e01240d3806300da2cd403c808500ae2794092823d27b20bca042c62500bd01e609286c10c3e27d417f80791d0a189402b40798ade049439a87030e861e0c3d481851cee08bc1df819d1cce292a036c05f00d200bc031861f0dae027c0698b55132e27d428b812505e61cec3fe8df51cd901a6017806300be187c03486d7013e1a740698b55146a265c54585171bc24b7a034ca7b005e01240d38b3500c6352c745402f80be187c596805f08fe017c04f8b350d8201a43c5802f001e1b32017c06921321e943c0878d1ff6017c04f8b350d82018c321864b0c9201b417b83890d3234f4750924d20c60efc1de94830962074c16b80f3005e085c001865a80db018c5448a8f141a29cc0fa83bf07060dfc14a922508de0812034ca7b0a722792032c255020d018e02480a480bf012405280e71666017c031805b04d620fc3d59087196a0412031c05f001e050c59a862100ae145415e84ea80bf017c04a8b31009200541358835019a28ea02fc11d0ade2d9c024801504d620d440c8b2d0c862cc202cc001060d012603180e70002361c034862900ca012402f805904d620d484c816704660c2c17a837d24d608849048a7680d3019402f80590092488c59a8007001a293c9218b5c80cb0194034806b800242da034c04900ca296402f805902ce24340eb8007019d0196031804900be03aa031c049001a169402f805924460124031800f0655018e36580490d5e017c02c9223166a1b0417f839514b20df47488e8f0692071c9de80df1662454c596405f91d2012202cc0590092000452c819d072a01542c5931d28ea2d7c4c8856513f207ac11e812506ae0c4202cc04914a201645a5800d24d60e845b28285166a27e4127806b04720d2c40b899120de4a2202cc14900930124599805900b702b4596405980b20124599405980aa29ec6d38a3b04722792029c62100ad012600d85251a52039c4c3862500ae01244f2404d8c3e265a024cd4b05e61cd484c907d14f500f611d943a80773a243228a31012a2c6201ac3a90281004e2ee802d05360c1410680131f250026052811d062602b45a3800907120c4c00a86950d6a20e47298833107e1e343d583bd059a12c41c48629261a0724079865b005f20843f7825d0526019c18d400986261ac42fb9215015a1a5435a883f0f56121c34a86b5107e1eac419878d071220e432a8e5312664c341de81ef03da002439689fd04a6501418d82fd17d90006000845b0076000424b8035005e144ca7886d1000234ac01a82c3005e1a3434594bb022209c201dc057005e000401d8c4b085e4054624403b800203f401d84b521d230dc6048001005e0e3c0058277042a054428986770cea19ec368868b0cf2428404294e517ba142c0be81352116311c0f488df0c760aec61780150542291201dc02f0a26000498b94e4805f000407e845b000202346958089009a00ec0c78189005e53645dd403b8da200043678c4f010e2ecc0c581b117ed00be000818f005d00d6a6b8000805f060c5e94001805e00ec0f48035000212dc26888df02bd00ee33d80350da20dd201ac03b005e00d42ab8001099e131c19e81370e0e007c01280b6807700bc01a85570976000434686d100760b0c32084c708ed00ee017803500a619d433c87f7005e00d4000868b0a461c1c08e8a450002148c01a802f0e0e1a2c08e8318806b000403480350092016c0368063005e026c029842d09a2131c05482c5007631e414f938f046d00ee02d806d00a6000421680e900761c7c61e8c0f00ca2eda01ac001007a018c02d842d0d1a1b44893824908ba0a7c01a805908ae017c4a894e280d3113c000403b80b601b4000842d187e308c6088bb9059200ec032c2a7271d018e01e8001089e0004029805b173210b45ca806300da03645cf40638002014c5cb8b8f0d1a) (ReplayFast.packedGroup 6 0x87458880310bc20dfc17f8853248e034c01a402d8d6200b41358835100200dc1198883043600c402c80a501d6221c1358835213220fc588830b05ea0d1201bc05902cd00b602c81ff00620e041358835100201642f08233110600dc324805f01a600b202fc26b106a08cc4008883006e086c358888701d500de02c80371621016601886b1015a09ac41a883d0e061fe4263805700be0dfc02c811d019a0014193801101d6018c2c5839528ea159c0f589f11a823a144c94063814a018c321866516a1018e9f9881880b30164018405f80620dfc2f084c70d62189c00091fc808f0dfc17f8005052a3e4c9234031a952011c52180370061011e01880ad04d620d440092230bc2220c0d794a9008e00c4056826b106a2004441864310663fec40a837d05fe49c40a48f26808f00c4056826b106a20044418233000a07fa018c26f02ce132c08e826f02ce02b413588350fc2426440085e12952023c0bc8005002203f40188063008d00ce3738166805b0474008826b106e23ec19591691872277200ec01d0b76017c00e89e103fa1abc293920f028e51f4101826b107e1eac0f5802d04920442016d34507060efc052401d80be1abc00e861d044e425a00ec05f003a04740f5802d00630bfc358800f04d620d43f086af066a004419591510c36175402b805100c6135c07e8b47025203aa016c05f05fe0d2c08e80ff014d0076007811d00be09ac41f87ab10663fec0a386af03d61ac4068837f020a428c00e82ff00d2084407b8383204a0efc927818d01b2177c054801106562b4472794130db90076068805f003a00b40188301020e08940548032820f017c0828d51214603441bf821103b622d2082c61d00bd040e1bf92e081a3047402f86b1021203442bd860f002203f45a3857f01d503f6a54808f0afe291a068c11d00be09ac41a87e1213220040f586b100c603440758047a95212041908a47117237144d9841d2012048c188867105f2011c18b83d7000a4c3c00840d184d620fc3d588331ff628fc5a08b4713d21b6c88d8b43001a0292031c00f064e0344073405f80be451c0f5805f040602b40048a9b14ca005403189c701fa186c54b40fd9cca20fc6ae87ab0706446c7c88a0e80bf02b401eca7f015a00f402f80fd0203186c03140fd93d204745a38b411cca20ec6d3880f16ee1b846588b4280bf02b402f403d815a164a010c021228e039a010c5130036029430f80c30c32451c07e826d001e0924010847f007a290408b8a0a807b192c17292c30ec2031c01e40218036187c06186190d3a4a544af898d0042337c3258011100604fa07ec23d018503ee07d927f226d021e043824c81f71b2c1178e770e8a1d2483787a9062206541e140f58aee0242078c6070c160142074c0e919d503be5f4801081d33d342198f50813b33b42178cf080470a3c014809d013243340e880e91116320c21984350046371a074c2e7114218cc51c8eed085e0aa2000c00119910386000823481bf000472840d98002072a06bc0010c11034e00082b4819f00047c640cd8002400205cc0011c4502de00083328153000498c409f80024c7204dc001246d0246000904c811b00041164087800240da042c001203d01e600086d480a3000434440418d620d74040817700a2112c0208cf480db4b3c14a895d01f50106000857b05fe144c13588350fc2133c00781b50082251498c863f235e135c008829b08921502028c44b00a101a61bf92cf209e0842028c1b51d46137425b84cf0d5e047470085a2803f007400f85de809f018c02b8007009e025402885cd023a0c9c35c800f01ce01a49f989ed274e26ca032c57500210146031861500c6013c04a8057000e01442fa8233064e047454f86b3106a426403680e7237201944e4406d864e047454f86b300d2039a028c05700c6001c193804f023a2a7c35980950be601bc002805080d320d484c811500d22a0c0668a0a80d320ec4078835213204741298969256e0b545214051906a426441b83270022039c09f805100d2191c99382f71505013e031809500ae018c00383270c2a04749bb86b3106a4264027801101ce0144034823900da46e4543406d80c6015c00383270b9e18549bb86b3009e0044073805100d208e45928671048901a608e8567148d0146008811d0ace27c2027c06324ae018c0378c8900c601bc04a90a900d20004031861500de173c04a8df90d62484402886fb000e015c26e804f264250ac344806d0a22141c0ee8175142e28b40d890c880db00047fa924506ca152c36a404f8d62018c003806f012a01b403c84f70a66449402786fb248a11cc04290ed032102160319245000e1ac4037809500da01e429984ef0c2a37e41aa94410002018c0378095224a013c02b92110df64c742a88c9a80f30004892804f0c2a37e490886fb000e015c590820706aa491498e8551138101b6476806280d30cf49224065819a26aa031c0ad0099017e0048a64809b01340048a7e809b01340028062809b02b453f8057244602b40328b470d220c9c07388d900221ac44ce805f02164a7c3599151106a20f43f087f9009a117c3fa40658996018e2ed805f815a015c02f806302ce08cc03285151b4e2a4a032c1670466488c05680651e762a6a032c167046602b48498835213246e453f406380be015c0738001064e)))) (q (q (ReplayFast.packedGroup 6 0x26c06e802480a31a9c08180510dca0ebc0d1803680a3026c8a385791ab2026c8a385790b3a040c1d793e901ca026c1bf8095005a03e43719265058615241b5864101bd00f60538017001200f402885cb034901161248c6321fe4324686856103ee254a010c021114100c604a802d014e0d5400f8239023200c2016d2fd0736185497e802d0c3200da016d147005a003c969861900be00247bc8016805b186c048808325fa4c6c8a3802d237e4e52016c619011e020c034824925fa4c6c8a380bb19d2015c60586a5005a343403b86070c1a02cc05b856107ca1c74273402d805a01142b683ab0169024630c92fd07560d52041c08325fa06848a384c1099a186430a88df00123ae400b86c30c86172404882bf001e023c7a540918c2a068430d86d3231a19cc85640838d4a068404c93e9215901ae124808f06aa431a01bc37f01460aec04b806b070600dc0128017012a020c3618055012100de04b80a300d60e0c05c809500aa08cc01b800901a2192402740378d8219ac01b80a90f09034602a80a5001e1b34076922b0d0a3a1a05cc06b00aa025c1c1809500b2020c0484097812e02540044097800a0044051806b0706015404b80171d72029c05c805501ce02940fa83bf0f4a097c00f40b9870602e42f180e7014a07d41df87850f460bdc7fd804d1db20eac01940b98d8a024204bc06b070618a404b40a380d60a541c1809780aa005c36180950012190c048c0e71d6a0292040c3af20e901ae1bf800700d6034c00480810022025c14a8090812f025c1bf809b000e0aec0518cc510d5028e1bf8144812f0dfc0698007001201ac3ed8295099e01f400b8081186102463628091047a007a048c0a30b0502161bf808480ab015404b94750b7e024204bc05525c6365202ac09701720154a3a82070f31015604b80b9070201e42bc8055222e5074125405580aa025c05c807d08120e0407c80ff057e2154111836f240637b205cc0970702015403c84930fea0e0402a80b910aa01e42ba80110d8a08cc00780091ec2005a05cc3810171025e04b801700aa32c204bc4c7012e13442618381036e1e6204bc4cf0986134404b92e306b223fc58384d109864b8c47f828d0b6d025e314838125c60964a3a87990696445c1048fbd03ae025c9a440c5823e3ad205fc1f501f502f6003800980122d1205ac009048d02c600480b08147002405140b380122642056c00902d502a60048162814f00245a5408f801252ea043c0091c29020e0048b28810300249f5407d801247ca037c00921f101b6004918080d3002452d40638012351202fc009128101660048b7880a7002452f405180122352027c009162501360048a84808b00244ff40418012291201ec009118500de0048ae0806700245a9403180122852016c00913c5007e00489ee803b002402a8b28802f00245a7401585fe0142004c01f005a005c00a8a7f0012007407a82b0803b00b401e8015802e0054016826b106a4264018803702ce00cc1198311263e00740408256806f005400b803704d620f43fc811d06fe00b403e80cd00222d1c6f380e70cd2262a01bc03104d620d484c8015002e00dc00e8083089601b47514037802e0054090807d061a0bd40f0401d828e007488e40358afe013a00fc0171752005200bc035003e092401b8239002e00b4358812b263e0c44704878b06b220fc1354017803e005c3588627006a00dc11c811d003e09240b3802d002e007429584cb008a0ca46d38835107642643b28311024229fc05a81470696064c03986ff00820aac1414037803e00b451f40318d62005c313401f800e007c0188037006a08e4135883521320c2c33380e701b6029200fc01f006f00540068030803f001c00a86210286005c194883d0ff21ac40078ee101ce05e42d94017802e1854080401785fe005400b85d501521ab402884d7003e132c047401f802a1754008811d04d618540168b25168d005e00a85d501521ab402880150baa47f4a3c9430802b00540188016802b005400b826b106a426400f800f006a013411c82310622015401b862100ae0c9c05e926b14b20e54002834b0629013600b8015003e00dc00b801500aa09ac41a8743003e2964002819d049e0d2c073818512bd00de02a80bf00dd005600b8095002a09ac41f87ab107a1fe408e801f006a00dc310800500ae004419380a501ce07d488d925b148d00de00b8095273a005400f8017006e01bc1198242806f047400a8037000a0caa01bc00f003f001c00bc11d006e00d400b802d168e1e5400f8e88808b003c016862e806f005c016914e803f00b42b28a3f0566027c0524017823a005c0168b46802f00b45a18017013601ac2b280b3046615f418e401781ce1e544198ffb106e1a4408e802d16e60dfc00b82ff003e00449db84990c56359a00fc017006e007c1c182ff06fe08449cd84dd01e1007e00b8037000a059c17f879510663fec84e857b0d5e1374054808724a6035c00f40378f2a20f43fc80450a3218e200bc02d009a131c00a92e3005a013435881670986134488c88ff018a51d43cc9075002e07eca1c403580b200d404a805f09c600d402980370a2a00142b3801080bf350c01b4059823a27c2027c5f9002100de01a800701cd00d601689e880631884027402d815a00b41358835100200dc119888300b2) (ReplayFast.packedGroup 6 0x82c09583531bee002c6a0400d800214b4350800b0c322a1c4f88b4d007214e42e3810f04e5001e00486c1014a07d42d28007001a08f4009803b0022282a009d28d278d004600480010bc2092423f820b025637c430c94fb0116102a006c0090002001c36080a5001a26cc05f847f133d00360038009014a07d400980090bc2029432591511452282c0128d8e800f001c0068011002e190c4f64017801202940fa8013934e270a008c0090002003400386c1014a27b423f8643133e0082006c009000e02940fa85a50026003400886c10c861842008c001001218941bf847f041604ac093898f221e0042009d30d0b621e92006cf7d1505001e00085e1001a18941bf8017000e29c414a8013207d005e00085e106fe497c35085a5002e00f4016829501c1005e0238cc50571004601f8c96800f1b0402f8649091e001c0508d2c801b002405281f5261a363c4d387a50c92426429c802513b90026000811b00020034004812b0016006c292862501ce476464f8011007e22744f881f11bee3ef41be8009025607c46fb80cf115204b2008c001001200444a9898d06fa23a40308966801b000430f8001001204944cf86250022102c0058d410d2e010c073800f004e006c289800d050e1844002895f15be260c9638799004a217200ac61f0001004630c8000801b0004694931e801334a400040058c920012003c05f0ada00ba002c05f29850006005800100aa00340168095000e016400680150066039c00480170c8600146c180a4800b029428980170c860014366874b009200742bd83f1002206740c2804d239a02ca00ec1f5000a422200ac03101350036019800d000a02540048007002e190c1bf80cd00b2211c3fc80a501ce07d46b0400d806e005417f9051050a00340ce80950012001c00b804f0c86008a00ac0950012001c00b86430039003604a8009000e005c3218037268e0072003c0371f21000600084cb0002001c004800b001a01a400a801d809a0014052804900650056000800d06fa014402780070016010400a82f700990056004823f00860edc2d28005061e00cc02680870f0e1e043c486990eea1e343a48da921aa06fc0de81eb038603cc6ff819f07a20c7c1ac815125e500060008035003e0074034809f007a185400a401f800a002c006804d008200cc02e801e8003003401a804d00020df403c80650d8a0014020807f003d000601a837d0082192c3238009002e00049224035801a013400582f7008201d4019838924da007a006c6af05fe00d41be800d14b249ac0ef839501c60d240a5814d292200b4028808d00a500d60028041001600cc36080350182002201ac00701da0bfc0208075003e002c01980350706012c12882e522821e9c3b19422806b1b04002926d1b264dbc04986670c8e193402287a30012005c02780ed1ff63aec01a924480a71874935800d04ce0a72028c031013d011632580bc8087133c0218045000e0154004808f0082092432584cb081201f42f68f41100e0d2c3c591b900990116298801a80870abc0314015805a187c2e7800b002a0254021809f00ca007c002804f0066013402086c102a9010e7fe861f014e010c1aa81190099010e30f801e802b1abc00a403f80ee015a01ec5350af100462b18010806b11c400840318ae60042016c4dd002100ae34d90768053030c5a3402782562f2a012c57b0069008e2b4866c804303146dc401d803a014a002c06d000a01ba00ccb43168e01ec53f400b85f6009401691470016187c00c8023228e00b401283f72446478c1c1800b0c3e0064013823d157a00a48a3802d004a0fdc91191e30706002c30f8019004e17943d2802105ca0f04296897280430064005861f23c60e0c91183f7004a00b48a380230042009e54b8a57067e2b5a010d147005a0094005861f0032008c010807323c60e0c1fb823d004e02ac014ca55142207d497f4027804a488c005869d07ee451c016861f0032008c8f183ad0c4a015c53388eb0086198c559402380221b1439f89bb01822802010c00b07ee00643128057004a187c124802d145e00844f540198016189402b80250c3e092401683f7145e1a748f19223228e1b8c01880290032009c01580cb207a022401e86bf081e008a01ec0190056015c35e852d081e0112018c00b0d3a1b8c2bd861f23c60e0c0129223228e00c452989ad032e15bc1df87a90ff216ba018c00b0d3a1b8c3128057004a187c124802d07ee28bc8f183ad075e488c0188e6b24c612f432f84ed0a0206ec94a836d06d60544016939501fe03e401e8051007e3b3477481ad1b45014603382a5195e33bc6758c7f1bb233cc67384ab23ed00fe21a80c71ea63b8c7a78e7b09560714151403d9e4a338c21a8f2a80630fdc8f183af0016187c0168a2f004a092431283ad00ae1a743718031215a1022018d3950ac21af416d80e9013a0b9c2fe84351ead002e1fb91e3075a488c012802d228e029c8c5806b007a050c01f862100a238a40578017015a015c005803101623cb485490e9281622a4864403d805a189c01e91e3075a0202035d1e3005a029c91183f7004a020c048843d104601aa048d1e3005a020c313403d87ee009401692d30079020e01680a724460fdc31080510be6208c7358031218d017e1fc805680a3488c1fb861f06a90096028814f25a6)) (q (ReplayFast.packedGroup 3 0x16ec82780d4800f000400480a5131607bc98f862500521b04073820b017e325c51f837f024d001600180010c3e27a2001c00701ce000c00094650012000400686c5014a030409585e10016132c00286110c9228a44c1862506fe07bc01f8127010a325a002c00113ba189430c800513d5002e000812500b5000e00380e70006002a006c001001203ba005c00100124be400683528007001c073800900020294360800b0c92132c538890113ba18640018b0e8017002405286c1009201c2003c0010012001c05281f50b4a0044005862513e211fc11e820b025635044c98df1007e0322008c009014a07d42d28009001a) (q (ReplayFast.packedGroup 1 0x29fc1c480c30c322d0400c8253005632fc3c78a3f213252e48dc40078002002431280291236029423f898b02564c7c0f7803f000e398464b8c9d09a6) (ReplayFast.packedGroup 0 0x2003c2b5800c8003000c0028015000e00240008029014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35002 : (runProg 6 (evenMask 217) (s35002,get4 s35002 0) p35002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h42 h64 h78 h84 h90 h93 h104 h106 h107 h116 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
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
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35002 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z801,(R Z5178 u84 84),Z801,Z801⟩,⟨(R Z1736 u42 42),Z6338,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2635 u52 52),Z7079,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z182,Z4026,Z182,Z182⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5468 u42 42) u106 106),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1924,Z6718,Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R Z7216 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R (R Z4513 u42 42) u106 106),Z387,Z387⟩,⟨(R u121 Z1276 121),Z5700,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2233 107),Z6814,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3333,(R Z7437 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z585,Z4845,Z585,Z585⟩,⟨(R u126 Z1541 126),Z5958,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2411,Z6926,Z2411,Z2411⟩,⟨Z3563,Z7614,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z5247,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),Z6422,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7104,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z247,(R Z4166 u84 84),Z247,Z247⟩,⟨Z1077,Z5504,Z1077,Z1077⟩,⟨Z1968,Z6739,Z1968,Z1968⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7257,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z440,(R (R Z4574 u42 42) u106 106),Z440,Z440⟩,⟨(R Z1365 u28 28),Z5739,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2267 u43 43),(R Z6842 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3385,(R Z7490 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z625 u29 29),Z4885,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1586,Z6030,Z1586,Z1586⟩,⟨(R u107 Z2446 107),Z6953,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3613,(R (R Z7693 u28 28) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z884 26),(R (R Z5272 u42 42) u106 106),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u104 Z1849 104),(R Z6518 u88 88),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7134 u28 28),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4231,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u118 118),(R (R Z5615 u42 42) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6764,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7303,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u107 Z523 107),Z4688,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1389,(R (R Z5774 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2316,Z6884,Z2316,Z2316⟩,⟨Z3451,(R Z7523 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z705,(R Z5072 u84 84),Z705,Z705⟩,⟨(R (R Z1631 u28 28) u64 64),Z6110,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u104 Z2498 104),(R Z6993 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3651,(R (R Z7753 u28 28) u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3895,Z88,Z88⟩,⟨Z942,(R (R Z5433 u42 42) u106 106),Z942,Z942⟩,⟨Z1879,(R Z6626 u119 119),Z1879,Z1879⟩,⟨(R u57 Z2938 57),Z7180,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4431 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1177 u88 88) u119 119),Z5652,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6792 u119 119),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3235 u64 64),Z7402,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z559,Z4776,Z559,Z559⟩,⟨(R u93 Z1475 93),Z5827,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2346 u125 125),Z6903,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3509,(R Z7580 u88 88),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z745 71),(R Z5144 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),Z6206,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z7052 u119 119),Z2560,Z2560⟩,⟨Z3735,Z7820,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u78 78),Z5211,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1759 u106 106),(R Z6362 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2647 116),(R Z7085 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4123 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1046,Z5481,Z1046,Z1046⟩,⟨(R Z1946 u40 40),Z6723,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7223,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4526,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u26 Z1296 26),(R (R Z5709 u42 42) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u107 Z2237 107),Z6822,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3351,(R Z7449 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z589,(R (R Z4861 u42 42) u106 106),Z589,Z589⟩,⟨Z1560,Z5974,Z1560,Z1560⟩,⟨(R u107 Z2428 107),Z6933,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3569,(R Z7622 u119 119),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z5252,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1808 107),Z6438,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2719,Z7110,Z2719,Z2719⟩⟩,⟨⟨Z286,(R Z4182 u84 84),Z286,Z286⟩,⟨Z1089,(R (R Z5588 u42 42) u106 106),Z1089,Z1089⟩,⟨(R u7 Z1992 7),Z6744,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3057 121),Z7268,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4586 u42 42) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1370,Z5748,Z1370,Z1370⟩,⟨(R u107 Z2276 107),Z6850,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3422,Z7495,Z3422,Z3422⟩⟩,⟨⟨(R Z647 u78 78),Z4897,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u93 Z1591 93),Z6042,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2461,(R Z6960 u88 88),Z2461,Z2461⟩,⟨Z3618,(R Z7708 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5285,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1853,(R Z6538 u28 28),Z1853,Z1853⟩,⟨(R u62 Z2789 62),Z7146,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4319,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5627,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2069 104),Z6773,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u62 Z3182 62),Z7313,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z531,Z4716,Z531,Z531⟩,⟨Z1393,(R (R Z5779 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2322,Z6888,Z2322,Z2322⟩,⟨Z3456,(R (R Z7530 u28 28) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z714 7),(R Z5098 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1644,(R Z6130 u28 28),Z1644,Z1644⟩,⟨(R u57 Z2512 57),Z7016,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,Z7769,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z5439,Z958,Z958⟩,⟨Z1899,(R Z6650 u119 119),Z1899,Z1899⟩,⟨(R u57 Z2942 57),Z7189,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4450,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1199,Z5659,Z1199,Z1199⟩,⟨(R u107 Z2217 107),(R Z6796 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7407,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z573,Z4809,Z573,Z573⟩,⟨(R u93 Z1481 93),Z5837,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u62 Z2356 62),Z6909,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3517,(R Z7588 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5151 u42 42) u84 84) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z6234,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7060,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3752,(R Z7831 u119 119),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3792,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z810 u78 78),Z5217,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1763 u106 106),Z6378,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2659,(R Z7094 u119 119),Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4138 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1054 93),Z5486,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u104 Z1951 104),(R Z6730 u119 119),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3019 57),(R Z7240 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4562 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5713 u42 42) u106 106),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2241 107),(R Z6831 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3357,Z7462,Z3357,Z3357⟩⟩,⟨⟨Z593,(R (R Z4866 u42 42) u106 106),Z593,Z593⟩,⟨(R Z1577 u29 29),(R Z5990 u28 28),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u107 Z2434 107),Z6939,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3575,(R Z7639 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,Z5260,Z859,Z859⟩,⟨Z1822,Z6462,Z1822,Z1822⟩,⟨Z2741,(R Z7122 u88 88),Z2741,Z2741⟩⟩,⟨⟨(R Z295 u78 78),Z4195,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1101 u30 30),(R (R Z5598 u42 42) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1997 7),Z6749,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7287,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4647,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1376,(R (R Z5764 u42 42) u106 106),Z1376,Z1376⟩,⟨Z2287,Z6857,Z2287,Z2287⟩,⟨Z3428,Z7506,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z663 14),(R Z5062 u84 84),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1597,(R Z6058 u88 88),Z1597,Z1597⟩,⟨(R (R Z2479 u40 40) u64 64),Z6965,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3633,(R (R Z7717 u88 88) u119 119),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,Z5290,Z917,Z917⟩,⟨(R u104 Z1857 104),(R Z6558 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2838,Z7152,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z321 71),Z4347,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z5634,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6782 u88 88),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 Z3206 126),(R Z7346 u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z546,(R Z4755 u84 84),Z546,Z546⟩,⟨Z1439,(R (R Z5785 u42 42) u106 106),Z1439,Z1439⟩,⟨Z2330,Z6892,Z2330,Z2330⟩,⟨Z3472,Z7542,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),(R Z5121 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1658 u88 88) u128 128),Z6142,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u121 Z2541 121),Z7040,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,Z7779,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3990,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5454 u42 42) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1905,Z6690,Z1905,Z1905⟩,⟨(R u57 Z2947 57),Z7194,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4474 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1206 u56 56),(R (R Z5666 u42 42) u106 106),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2222 107),Z6802,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3319,Z7415,Z3319,Z3319⟩⟩,⟨⟨Z577,Z4832,Z577,Z577⟩,⟨(R u93 Z1490 93),Z5858,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6914,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3525,(R Z7593 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u14 Z771 14),(R (R (R Z5156 u42 42) u84 84) u106 106),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1704 65),Z6294,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2590 116),Z7068,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z819 1),Z5235,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1787 u43 43),(R Z6406 u88 88),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7099,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4150 u42 42) u84 84) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1064 93),Z5495,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1959,Z6734,Z1959,Z1959⟩,⟨(R u57 Z3031 57),(R Z7250 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4567 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1359,Z5726,Z1359,Z1359⟩,⟨Z2261,(R (R Z6838 u88 88) u119 119),Z2261,Z2261⟩,⟨Z3375,Z7468,Z3375,Z3375⟩⟩,⟨⟨Z597,Z4878,Z597,Z597⟩,⟨(R u93 Z1582 93),Z6006,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2439 107),Z6947,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3609,(R Z7672 u119 119),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z875 26),Z5267,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6498 u88 88),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7129 u28 28),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4213 u42 42) u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1119,(R (R Z5610 u42 42) u106 106),Z1119,Z1119⟩,⟨(R u71 Z2016 71),(R Z6754 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7297 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4659,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1384,(R (R Z5769 u42 42) u106 106),Z1384,Z1384⟩,⟨Z2300,Z6865,Z2300,Z2300⟩,⟨Z3437,(R Z7515 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z5067 u84 84),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1614,Z6078,Z1614,Z1614⟩,⟨(R u104 Z2485 104),(R (R Z6982 u28 28) u88 88),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3644,(R (R Z7747 u28 28) u119 119),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,Z5299,Z935,Z935⟩,⟨(R u104 Z1862 104),Z6602,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2847 u56 56),Z7160,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4422,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),Z5642,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2102 57),Z6786,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3231,Z7398,Z3231,Z3231⟩⟩,⟨⟨Z551,(R Z4762 u84 84),Z551,Z551⟩,⟨(R (R Z1444 u84 84) u90 90),Z5821,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2339,Z6897,Z2339,Z2339⟩,⟨Z3503,Z7549,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z736 71),(R Z5134 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1668 1),Z6182,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2548 121),Z7046,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3706,Z7800,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4010 u42 42) u106 106),Z162,Z162⟩,⟨Z973,Z5462,Z973,Z973⟩,⟨Z1920,Z6714,Z1920,Z1920⟩,⟨(R u121 Z2952 121),(R Z7204 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4490,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5671 u42 42) u106 106),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u107 Z2226 107),Z6809,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3325,Z7427,Z3325,Z3325⟩⟩,⟨⟨Z581,Z4837,Z581,Z581⟩,⟨(R (R u93 Z1498 93) u125 125),Z5871,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6920,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3545,Z7606,Z3545,Z3545⟩⟩,⟨⟨Z783,(R Z5170 u84 84),Z783,Z783⟩,⟨Z1724,Z6318,Z1724,Z1724⟩,⟨Z2625,Z7074,Z2625,Z2625⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z803,(R Z5182 u84 84),Z803,Z803⟩,⟨(R Z1737 u42 42),(R Z6346 u119 119),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2637 u52 52),(R Z7081 u119 119),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z185,Z4030,Z185,Z185⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5469 u42 42) u106 106),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1931,Z6719,Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R Z7217 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4514 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5701,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2234 107),(R Z6817 u119 119),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3337,(R Z7438 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z586,(R (R Z4849 u42 42) u106 106),Z586,Z586⟩,⟨Z1553,Z5962,Z1553,Z1553⟩,⟨(R Z2423 u43 43),Z6928,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3564,Z7615,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R (R Z5248 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1799 107),Z6426,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2706 116),(R Z7106 u119 119),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4167 u84 84),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1079,Z5505,Z1079,Z1079⟩,⟨(R Z1975 u118 118),Z6740,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3048 121),Z7258,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z4575 u42 42) u106 106),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R Z1366 u28 28),Z5741,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2273 107),(R Z6844 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3386,(R Z7491 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u93 Z637 93),Z4887,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1588,Z6031,Z1588,Z1588⟩,⟨Z2451,Z6955,Z2451,Z2451⟩,⟨Z3614,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,(R (R Z5273 u42 42) u106 106),Z897,Z897⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z6522 u88 88),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u62 Z2777 62),(R (R Z7136 u28 28) u119 119),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4248,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5616 u42 42) u106 106),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6765,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7307,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z525,Z4691,Z525,Z525⟩,⟨Z1390,(R (R Z5775 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2318,Z6885,Z2318,Z2318⟩,⟨Z3452,(R Z7524 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5092 u42 42) u84 84) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6114,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u128 128),(R Z6994 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3653,(R Z7755 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z5435,Z943,Z943⟩,⟨Z1893,Z6630,Z1893,Z1893⟩,⟨(R u57 Z2939 57),Z7181,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4432 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1187,(R (R Z5653 u42 42) u106 106),Z1187,Z1187⟩,⟨(R u121 Z2126 121),Z6793,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7403,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z561,Z4778,Z561,Z561⟩,⟨(R u93 Z1476 93),Z5830,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2347 u125 125),Z6904,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3510,(R Z7581 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z746 71),(R Z5146 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z6218,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2579,Z7054,Z2579,Z2579⟩,⟨Z3737,(R Z7822 u119 119),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z807 u78 78),(R (R Z5212 u42 42) u106 106),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1760 u106 106),(R Z6363 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2648 116),Z7086,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4124 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1049 u29 29),Z5482,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1948 u40 40),Z6724,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7228 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4539,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5710 u42 42) u106 106),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2238 107),Z6823,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3352,(R Z7450 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z590,(R (R Z4862 u42 42) u106 106),Z590,Z590⟩,⟨Z1563,Z5978,Z1563,Z1563⟩,⟨Z2429,(R Z6935 u88 88),Z2429,Z2429⟩,⟨Z3570,(R Z7629 u119 119),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z5254,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R Z6446 u119 119),Z1814,Z1814⟩,⟨Z2722,(R (R Z7118 u28 28) u88 88),Z2722,Z2722⟩⟩,⟨⟨Z289,(R Z4183 u84 84),Z289,Z289⟩,⟨Z1092,Z5590,Z1092,Z1092⟩,⟨(R u7 Z1993 7),Z6745,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7271 u119 119),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R (R Z4587 u42 42) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1372,(R (R Z5761 u42 42) u106 106),Z1372,Z1372⟩,⟨(R u107 Z2277 107),Z6852,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3424,Z7497,Z3424,Z3424⟩⟩,⟨⟨(R u14 Z653 14),(R Z5058 u84 84),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u93 Z1592 93),Z6046,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6961 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3619,(R Z7712 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z913 u84 84),Z5286,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1854 116),(R Z6542 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2790 62),Z7148,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4322,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5630,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6779,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u62 Z3191 62),Z7314,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4719,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1426,(R (R Z5781 u42 42) u106 106),Z1426,Z1426⟩,⟨Z2323,Z6889,Z2323,Z2323⟩,⟨Z3458,Z7532,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z716 7),(R Z5100 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6131 u28 28),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u57 Z2518 57),Z7018,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,Z7772,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3978 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,Z5441,Z961,Z961⟩,⟨Z1900,Z6658,Z1900,Z1900⟩,⟨(R u57 Z2944 57),(R Z7191 u88 88),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4452,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,Z5661,Z1203,Z1203⟩,⟨(R u107 Z2219 107),Z6798,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z7410 u119 119),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z574,Z4811,Z574,Z574⟩,⟨(R u93 Z1484 93),Z5845,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6910,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3519,(R Z7589 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z758,(R (R (R Z5152 u42 42) u84 84) u106 106),Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z6254 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u58 58),Z7061,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3754,Z7837,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z5218,Z811,Z811⟩,⟨(R Z1764 u106 106),Z6386,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2665 u119 119),Z7095,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4139 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,Z5488,Z1056,Z1056⟩,⟨(R u104 Z1952 104),Z6731,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z3020 57),(R Z7241 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4563 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R (R Z5715 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2242,(R Z6832 u88 88),Z2242,Z2242⟩,⟨Z3359,Z7464,Z3359,Z3359⟩⟩,⟨⟨Z594,(R (R Z4867 u42 42) u106 106),Z594,Z594⟩,⟨(R Z1579 u29 29),Z5994,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2435,Z6940,Z2435,Z2435⟩,⟨Z3577,(R Z7644 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,Z5262,Z864,Z864⟩,⟨Z1827,Z6478,Z1827,Z1827⟩,⟨Z2744,(R Z7124 u88 88),Z2744,Z2744⟩⟩,⟨⟨Z296,Z4203,Z296,Z296⟩,⟨(R Z1102 u30 30),Z5603,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6750,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7289 u119 119),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4649,Z493,Z493⟩,⟨Z1378,(R (R Z5766 u42 42) u106 106),Z1378,Z1378⟩,⟨(R Z2294 u106 106),Z6860,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3430,Z7508,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z665 14),(R (R (R Z5063 u42 42) u84 84) u106 106),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1598,(R Z6062 u28 28),Z1598,Z1598⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6970 u119 119),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3635,(R Z7735 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z5292,Z926,Z926⟩,⟨(R u116 Z1858 116),(R (R Z6566 u28 28) u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2839,Z7154,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z322 71),Z4362,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5636,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6783 u28 28),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 Z3209 126),(R Z7356 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z547,(R (R (R Z4758 u42 42) u84 84) u106 106),Z547,Z547⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5788 u42 42) u106 106),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2332,Z6893,Z2332,Z2332⟩,⟨Z3498,(R Z7545 u119 119),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),(R Z5125 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z6154,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z7041,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,(R Z7781 u119 119),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,⟨(R Z968 u84 84),Z5456,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1911,(R Z6698 u119 119),Z1911,Z1911⟩,⟨(R (R u57 Z2948 57) u58 58),Z7195,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4475 u42 42) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u56 56),(R (R Z5667 u42 42) u106 106),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2223 107),(R Z6805 u119 119),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3321,Z7416,Z3321,Z3321⟩⟩,⟨⟨Z578,Z4833,Z578,Z578⟩,⟨(R (R u93 Z1495 93) u125 125),Z5859,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u126 Z2377 126),(R Z6916 u119 119),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3528,(R Z7594 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u14 Z773 14),(R Z5165 u84 84),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1706,Z6298,Z1706,Z1706⟩,⟨(R u116 Z2602 116),Z7069,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R Z5237 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z6410 u28 28),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7100,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4151 u42 42) u84 84) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1067 93),Z5498,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u104 Z1961 104),Z6735,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3033 57),(R Z7251 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4568 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),Z5727,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2262,(R Z6839 u28 28),Z2262,Z2262⟩,⟨Z3378,Z7470,Z3378,Z3378⟩⟩,⟨⟨Z598,Z4879,Z598,Z598⟩,⟨(R u93 Z1583 93),Z6014,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u107 Z2440 107),(R Z6948 u88 88),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3610,(R (R Z7689 u28 28) u88 88),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z877,(R (R Z5269 u42 42) u106 106),Z877,Z877⟩,⟨(R u104 Z1845 104),(R Z6502 u88 88),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z7130 u28 28),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4214 u42 42) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5611 u42 42) u106 106),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u71 Z2018 71),Z6756,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3106 116),Z7299,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z517 u43 43),Z4666,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1385,(R (R Z5770 u42 42) u106 106),Z1385,Z1385⟩,⟨Z2304,(R Z6868 u119 119),Z2304,Z2304⟩,⟨Z3439,(R Z7516 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z5068 u84 84),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R (R Z1627 u28 28) u30 30),Z6086,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u104 Z2489 104),(R Z6984 u88 88),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3645,(R Z7748 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z938,Z5301,Z938,Z938⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6606,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R Z2848 u56 56),(R Z7162 u119 119),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),Z4423,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z5646,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2105 u42 42) u43 43),Z6787,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨(R Z3232 u64 64),Z7399,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z553,(R Z4766 u84 84),Z553,Z553⟩,⟨(R Z1445 u84 84),Z5823,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2342 u125 125),Z6898,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3505,(R Z7551 u119 119),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z739 71),(R Z5136 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z6190 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z7047,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3725,(R Z7802 u119 119),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4011 u42 42) u106 106),Z163,Z163⟩,⟨Z976,(R (R Z5465 u42 42) u106 106),Z976,Z976⟩,⟨Z1921,Z6715,Z1921,Z1921⟩,⟨(R u121 Z2953 121),Z7207,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4494,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5680,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u107 Z2228 107),Z6810,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3326,Z7428,Z3326,Z3326⟩⟩,⟨⟨Z582,Z4838,Z582,Z582⟩,⟨(R (R u93 Z1499 93) u125 125),Z5875,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2401,(R Z6922 u28 28),Z2401,Z2401⟩,⟨Z3546,Z7608,Z3546,Z3546⟩⟩,⟨⟨Z790,(R Z5171 u84 84),Z790,Z790⟩,⟨Z1728,Z6322,Z1728,Z1728⟩,⟨Z2630,Z7075,Z2630,Z2630⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,(R Z5188 u84 84),Z804,Z804⟩,⟨Z1744,Z6350,Z1744,Z1744⟩,⟨(R u116 Z2642 116),Z7082,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R Z188 u84 84),Z4042,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1023,(R (R Z5471 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1943,(R Z6720 u88 88),Z1943,Z1943⟩,⟨(R u121 Z2962 121),Z7219,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4515 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5703,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2235 107),(R Z6818 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3339,(R Z7445 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z587,Z4857,Z587,Z587⟩,⟨Z1558,Z5966,Z1558,Z1558⟩,⟨(R Z2426 u43 43),(R Z6931 u119 119),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3566,(R Z7617 u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z5250,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1802 107),Z6434,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7107 u88 88),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z270,(R Z4170 u84 84),Z270,Z270⟩,⟨Z1082,Z5508,Z1082,Z1082⟩,⟨Z1977,Z6741,Z1977,Z1977⟩,⟨(R u121 Z3055 121),Z7262,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z4582 u42 42) u106 106),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1368,Z5742,Z1368,Z1368⟩,⟨(R u107 Z2274 107),(R (R Z6847 u28 28) u119 119),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3388,Z7493,Z3388,Z3388⟩⟩,⟨⟨(R u93 Z641 93),Z4888,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1589,Z6034,Z1589,Z1589⟩,⟨Z2454,(R Z6958 u119 119),Z2454,Z2454⟩,⟨Z3615,(R Z7698 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,(R (R Z5275 u42 42) u106 106),Z909,Z909⟩,⟨(R u104 Z1851 104),(R (R Z6530 u88 88) u119 119),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u62 Z2780 62),Z7138,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4252,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,Z5625,Z1129,Z1129⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6769 u28 28),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7309 u88 88),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u107 Z526 107),Z4702,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1391,(R (R Z5777 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2319,Z6886,Z2319,Z2319⟩,⟨Z3454,(R Z7525 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z710 7),(R Z5094 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1635,Z6118,Z1635,Z1635⟩,⟨Z2507,Z7002,Z2507,Z2507⟩,⟨Z3658,(R (R Z7758 u28 28) u119 119),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3935 u42 42) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,Z5437,Z954,Z954⟩,⟨Z1894,Z6638,Z1894,Z1894⟩,⟨(R u57 Z2940 57),Z7185,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4443,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,Z5656,Z1193,Z1193⟩,⟨(R u121 Z2128 121),Z6794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7404,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z564,Z4782,Z564,Z564⟩,⟨(R u93 Z1478 93),Z5833,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2348,(R Z6906 u88 88),Z2348,Z2348⟩,⟨Z3512,(R Z7582 u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5149 u42 42) u84 84) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z6222,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7055,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3739,Z7827,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z808 u78 78),Z5214,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1761,Z6370,Z1761,Z1761⟩,⟨(R u116 Z2649 116),Z7087,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4130 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1051 93),Z5483,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1949,Z6725,Z1949,Z1949⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7230,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4558 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5711 u42 42) u106 106),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2239 107),(R (R Z6829 u28 28) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3353,Z7454,Z3353,Z3353⟩⟩,⟨⟨Z591,(R (R Z4863 u42 42) u106 106),Z591,Z591⟩,⟨Z1572,Z5982,Z1572,Z1572⟩,⟨Z2430,(R Z6936 u28 28),Z2430,Z2430⟩,⟨Z3572,(R (R Z7633 u28 28) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z5256,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z6450 u88 88),Z1818,Z1818⟩,⟨Z2735,(R Z7120 u88 88),Z2735,Z2735⟩⟩,⟨⟨Z292,(R Z4184 u84 84),Z292,Z292⟩,⟨Z1095,Z5593,Z1095,Z1095⟩,⟨(R u7 Z1995 7),(R Z6747 u119 119),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z7274,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4624,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1373,(R (R Z5762 u42 42) u106 106),Z1373,Z1373⟩,⟨(R u107 Z2278 107),(R Z6855 u119 119),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3425,(R Z7502 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z654 14),(R Z5060 u84 84),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u93 Z1594 93),Z6047,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2477 u64 64),Z6963,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3620,(R Z7714 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5287,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1855 104),(R Z6546 u28 28),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u62 Z2792 62),Z7149,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4330 u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5632,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6780,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7316,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4732,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1427,(R (R Z5782 u42 42) u106 106),Z1427,Z1427⟩,⟨Z2325,(R Z6890 u88 88),Z2325,Z2325⟩,⟨Z3469,Z7539,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5117 u42 42) u84 84) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1655 u128 128),Z6138,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2535 121),Z7019,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,Z7776,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3979 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5444 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,Z6662,Z1902,Z1902⟩,⟨(R u57 Z2945 57),(R Z7192 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4454,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1204 u56 56),(R (R Z5664 u42 42) u106 106),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u107 Z2220 107),Z6799,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3317,(R Z7412 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z575,(R (R Z4828 u42 42) u106 106),Z575,Z575⟩,⟨(R u93 Z1485 93),Z5846,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 Z2362 62),Z6911,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3521,(R Z7590 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u14 Z761 14),(R (R (R Z5153 u42 42) u84 84) u106 106),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u65 Z1701 65),Z6266,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7064,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3755,(R Z7839 u119 119),Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z5220,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6390,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7096 u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1058 93),Z5492,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u104 Z1954 104),Z6732,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3022 57),(R Z7244 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4564 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,(R (R Z5716 u42 42) u106 106),Z1352,Z1352⟩,⟨Z2259,(R Z6833 u88 88),Z2259,Z2259⟩,⟨Z3372,Z7465,Z3372,Z3372⟩⟩,⟨⟨Z595,Z4876,Z595,Z595⟩,⟨(R u93 Z1580 93),Z5998,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2437,Z6942,Z2437,Z2437⟩,⟨Z3579,(R Z7645 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨(R u26 Z866 26),Z5264,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1833,(R Z6490 u119 119),Z1833,Z1833⟩,⟨Z2745,(R (R Z7127 u88 88) u119 119),Z2745,Z2745⟩⟩,⟨⟨(R Z297 u78 78),Z4206,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1108,Z5606,Z1108,Z1108⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6751,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7293,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z499,Z4650,Z499,Z499⟩,⟨Z1379,(R (R Z5767 u42 42) u106 106),Z1379,Z1379⟩,⟨Z2295,(R Z6862 u119 119),Z2295,Z2295⟩,⟨Z3433,(R (R Z7512 u28 28) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u14 Z667 14),(R Z5065 u84 84),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1604,Z6070,Z1604,Z1604⟩,⟨(R u104 Z2482 104),Z6976,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3639,(R Z7741 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z928,Z5293,Z928,Z928⟩,⟨Z1859,Z6570,Z1859,Z1859⟩,⟨Z2842,Z7155,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z324 71),Z4364,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z5637,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2078 104),Z6784,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7370,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z548,(R Z4760 u84 84),Z548,Z548⟩,⟨(R (R Z1442 u84 84) u90 90),Z5817,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2334,Z6894,Z2334,Z2334⟩,⟨Z3500,Z7546,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5128 u42 42) u84 84) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z6166 u119 119),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),(R Z7043 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3677,Z7797,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z160,Z3999,Z160,Z160⟩,⟨Z969,Z5457,Z969,Z969⟩,⟨Z1914,(R Z6706 u119 119),Z1914,Z1914⟩,⟨(R u121 Z2949 121),Z7198,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4484,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R (R Z5668 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u107 Z2224 107),(R Z6807 u88 88),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3322,Z7419,Z3322,Z3322⟩⟩,⟨⟨Z579,Z4834,Z579,Z579⟩,⟨(R (R u93 Z1496 93) u125 125),Z5864,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u126 Z2382 126),Z6918,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3531,(R (R Z7596 u28 28) u119 119),Z3531,Z3531⟩⟩,⟨⟨(R u14 Z774 14),(R Z5166 u84 84),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1712,(R Z6306 u88 88),Z1712,Z1712⟩,⟨(R Z2611 u118 118),Z7070,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),Z5241,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1789 u43 43),(R Z6411 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2700 116),Z7101,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4152 u42 42) u84 84) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,Z5501,Z1072,Z1072⟩,⟨(R u104 Z1963 104),(R Z6737 u88 88),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3045 121),(R Z7253 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4570 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),Z5728,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z6840 u28 28),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨Z3382,Z7471,Z3382,Z3382⟩⟩,⟨⟨Z599,Z4883,Z599,Z599⟩,⟨Z1584,Z6018,Z1584,Z1584⟩,⟨Z2441,(R Z6949 u28 28),Z2441,Z2441⟩,⟨Z3611,(R (R Z7690 u28 28) u88 88),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z879 26),(R (R Z5270 u42 42) u106 106),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u116 Z1847 116),(R Z6506 u88 88),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z7131 u28 28),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4215 u42 42) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5612 u42 42) u106 106),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u71 Z2021 71),Z6757,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z3117 116),Z7300,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z518 u43 43),Z4671,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1387,(R (R Z5772 u42 42) u106 106),Z1387,Z1387⟩,⟨Z2310,(R Z6873 u119 119),Z2310,Z2310⟩,⟨Z3445,(R Z7518 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5069 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6090,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2491 104),(R Z6985 u88 88),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3647,(R Z7750 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z940,Z5302,Z940,Z940⟩,⟨(R u116 Z1864 116),Z6614,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2849 u56 56),Z7167,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4429 u42 42) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z5648,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6789,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3233 u64 64),(R Z7400 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z555,Z4771,Z555,Z555⟩,⟨(R (R Z1446 u84 84) u90 90),Z5824,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2344 u125 125),(R Z6900 u119 119),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3506,(R Z7568 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5138 u42 42) u84 84) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1674 1),(R Z6194 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2551 121),Z7049,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3729,(R Z7814 u119 119),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4012 u42 42) u106 106),Z164,Z164⟩,⟨Z982,(R (R Z5466 u42 42) u106 106),Z982,Z982⟩,⟨Z1922,Z6716,Z1922,Z1922⟩,⟨(R u121 Z2955 121),Z7208,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4506,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1251 57),Z5682,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2230 107),Z6811,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3327,(R (R Z7434 u28 28) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z583,(R (R Z4839 u42 42) u106 106),Z583,Z583⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5915 u28 28),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2403,Z6924,Z2403,Z2403⟩,⟨Z3547,(R Z7611 u119 119),Z3547,Z3547⟩⟩,⟨⟨Z791,(R Z5172 u84 84),Z791,Z791⟩,⟨(R Z1734 u42 42),Z6334,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2632,Z7076,Z2632,Z2632⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z805 u78 78),(R Z5192 u84 84),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1757,(R Z6358 u88 88),Z1757,Z1757⟩,⟨(R u116 Z2643 116),(R Z7084 u88 88),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z189,Z4046,Z189,Z189⟩,⟨(R Z1044 u29 29),(R (R Z5472 u42 42) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1945 u40 40),(R Z6721 u28 28),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2963 121),Z7220,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4516 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5707,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2236 107),(R Z6819 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3341,(R Z7446 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z588,(R (R Z4860 u42 42) u106 106),Z588,Z588⟩,⟨Z1559,Z5970,Z1559,Z1559⟩,⟨(R Z2427 u43 43),Z6932,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3568,Z7619,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z5251,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1805 107),Z6435,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7108 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z285,(R Z4176 u84 84),Z285,Z285⟩,⟨Z1088,Z5587,Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z6742,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7265,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4583 u42 42) u106 106),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1369,Z5746,Z1369,Z1369⟩,⟨(R u107 Z2275 107),Z6848,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3390,Z7494,Z3390,Z3390⟩⟩,⟨⟨(R u93 Z644 93),Z4896,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1590 93),Z6038,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2455,Z6959,Z2455,Z2455⟩,⟨Z3616,(R Z7705 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5276 u42 42) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1852 116),(R Z6534 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u62 Z2781 62),Z7145,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4318,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),Z5626,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6772,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u62 Z3181 62),(R Z7310 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u107 Z529 107),Z4704,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1392,(R (R Z5778 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2320,Z6887,Z2320,Z2320⟩,⟨Z3455,(R Z7527 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z713 7),(R Z5096 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R Z6126 u88 88),Z1638,Z1638⟩,⟨(R u57 Z2509 57),Z7009,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R (R Z7765 u28 28) u119 119),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z956,Z5438,Z956,Z956⟩,⟨Z1897,Z6642,Z1897,Z1897⟩,⟨(R u57 Z2941 57),Z7188,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4447,Z334,Z334⟩,⟨Z1194,Z5657,Z1194,Z1194⟩,⟨(R u107 Z2216 107),(R Z6795 u88 88),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7405,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4803 u42 42) u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u93 Z1479 93),Z5834,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u62 Z2351 62),(R Z6907 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3515,(R Z7584 u88 88),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5150 u42 42) u84 84) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z6230 u119 119),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7058 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3750,(R Z7829 u119 119),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z809,Z5216,Z809,Z809⟩,⟨(R Z1762 u106 106),Z6374,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2655,Z7092,Z2655,Z2655⟩⟩,⟨⟨Z194,(R Z4131 u84 84),Z194,Z194⟩,⟨Z1053,Z5484,Z1053,Z1053⟩,⟨(R Z1950 u40 40),Z6728,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3018,(R (R Z7238 u28 28) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4559 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5712 u42 42) u106 106),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 Z2240 107),(R Z6830 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3355,Z7461,Z3355,Z3355⟩⟩,⟨⟨Z592,(R (R Z4864 u42 42) u106 106),Z592,Z592⟩,⟨(R Z1574 u29 29),(R Z5986 u88 88),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2433 107),Z6938,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3574,(R Z7636 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R Z5258 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R Z6454 u28 28),Z1820,Z1820⟩,⟨Z2740,(R Z7121 u88 88),Z2740,Z2740⟩⟩,⟨⟨(R Z294 u78 78),(R Z4187 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1097 u30 30),Z5596,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1996 7),Z6748,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7275,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4636,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1375,(R (R Z5763 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2286,Z6856,Z2286,Z2286⟩,⟨Z3427,Z7505,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z657 14),(R Z5061 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u93 Z1595 93),Z6050,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6964,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3632,(R Z7715 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5288,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z6554 u28 28),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z2836,(R Z7151 u119 119),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4331 u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5633,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6781,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u126 Z3205 126),(R Z7322 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z540,(R Z4751 u84 84),Z540,Z540⟩,⟨Z1430,(R (R Z5784 u42 42) u106 106),Z1430,Z1430⟩,⟨Z2326,(R Z6891 u28 28),Z2326,Z2326⟩,⟨Z3471,Z7540,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),(R Z5120 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u88 88) u128 128),Z6139,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u121 Z2538 121),Z7038,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3670,Z7778,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3983,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),Z5446,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1903,(R Z6670 u119 119),Z1903,Z1903⟩,⟨(R u57 Z2946 57),Z7193,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4466,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u56 56),(R (R Z5665 u42 42) u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2221 107),Z6800,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3318,(R Z7413 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z576,Z4830,Z576,Z576⟩,⟨(R u93 Z1487 93),Z5852,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6913,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3524,(R Z7591 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u14 Z770 14),(R (R (R Z5155 u42 42) u84 84) u106 106),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1703 65),Z6278,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2589 116),Z7065,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z5221,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,Z6402,Z1768,Z1768⟩,⟨(R u116 Z2694 116),(R Z7097 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4149 u42 42) u84 84) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1060 93),Z5494,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1957,Z6733,Z1957,Z1957⟩,⟨(R u57 Z3029 57),(R Z7249 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4566 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z5725,Z1358,Z1358⟩,⟨Z2260,(R Z6835 u88 88),Z2260,Z2260⟩,⟨Z3373,(R Z7467 u119 119),Z3373,Z3373⟩⟩,⟨⟨Z596,Z4877,Z596,Z596⟩,⟨(R u93 Z1581 93),Z6002,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u107 Z2438 107),Z6946,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3606,Z7667,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z873 26),Z5266,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z6494 u28 28) u88 88),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2764,(R Z7128 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R Z298 u78 78),Z4207,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1110,(R (R Z5609 u42 42) u106 106),Z1110,Z1110⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6753 u88 88),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7294,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z514,Z4654,Z514,Z514⟩,⟨Z1381,(R (R Z5768 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2297,Z6863,Z2297,Z2297⟩,⟨Z3434,(R Z7514 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z5066 u84 84),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1606,Z6074,Z1606,Z1606⟩,⟨Z2484,Z6978,Z2484,Z2484⟩,⟨Z3642,(R Z7744 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,Z5298,Z932,Z932⟩,⟨(R u116 (R u104 Z1861 104) 116),Z6586,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨Z2843,(R Z7157 u119 119),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z326 71),Z4367,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z5638,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6785,Z2083,Z2083⟩,⟨Z3211,Z7379,Z3211,Z3211⟩⟩,⟨⟨Z550,(R Z4761 u84 84),Z550,Z550⟩,⟨(R Z1443 u90 90),Z5818,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,⟨Z3501,Z7548,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z733 71),(R Z5130 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z6174,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z7045,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3703,Z7799,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z161,Z4002,Z161,Z161⟩,⟨Z971,Z5460,Z971,Z971⟩,⟨Z1919,Z6713,Z1919,Z1919⟩,⟨(R u121 Z2951 121),Z7199,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4486,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5670 u42 42) u106 106),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2225 107),(R Z6808 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3323,Z7426,Z3323,Z3323⟩⟩,⟨⟨Z580,Z4836,Z580,Z580⟩,⟨(R (R u93 Z1497 93) u125 125),Z5865,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u126 Z2388 126),Z6919,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3534,Z7605,Z3534,Z3534⟩⟩,⟨⟨Z777,(R Z5167 u84 84),Z777,Z777⟩,⟨Z1718,(R Z6310 u28 28),Z1718,Z1718⟩,⟨Z2613,(R Z7072 u28 28),Z2613,Z2613⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z5245,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u43 43),Z6418,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7103,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z5502,Z1076,Z1076⟩,⟨(R u104 Z1965 104),(R Z6738 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z3046 121),(R (R Z7256 u28 28) u119 119),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R (R Z4571 u42 42) u106 106),Z436,Z436⟩,⟨(R Z1364 u28 28),Z5737,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2266 u42 42) u43 43),(R Z6841 u28 28),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨Z3384,(R Z7473 u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z606 14),Z4884,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1585,(R Z6026 u119 119),Z1585,Z1585⟩,⟨(R u107 Z2444 107),Z6952,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3612,(R (R Z7691 u28 28) u88 88),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z882 26),(R (R Z5271 u42 42) u106 106),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1848,(R Z6510 u88 88),Z1848,Z1848⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7133 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4227,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5613 u42 42) u106 106),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u104 Z2057 104),Z6760,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z3120 u128 128),Z7301,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z519 u43 43),Z4679,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1388,(R (R Z5773 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2313,(R Z6880 u119 119),Z2313,Z2313⟩,⟨Z3446,(R Z7522 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z5071 u84 84),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6102,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2495 104),(R Z6988 u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3649,(R Z7751 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z87,Z3886,Z87,Z87⟩,⟨Z941,Z5308,Z941,Z941⟩,⟨Z1871,Z6618,Z1871,Z1871⟩,⟨(R Z2850 u56 56),Z7173,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4430 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5649,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6790,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3234 u64 64),(R Z7401 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z557,(R (R Z4774 u42 42) u106 106),Z557,Z557⟩,⟨(R u93 Z1474 93),Z5826,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R Z2345 u125 125),Z6902,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3508,(R (R Z7578 u28 28) u88 88),Z3508,Z3508⟩⟩,⟨⟨(R u71 Z742 71),(R Z5142 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),Z6202,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2556,Z7050,Z2556,Z2556⟩,⟨Z3733,Z7819,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z166,Z4022,Z166,Z166⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5467 u42 42) u106 106),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1923,Z6717,Z1923,Z1923⟩,⟨(R u121 Z2956 121),Z7211,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4510,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5685,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2232 107),Z6812,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3328,(R Z7436 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z584,Z4841,Z584,Z584⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5954,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2404,Z6925,Z2404,Z2404⟩,⟨Z3550,Z7612,Z3550,Z3550⟩⟩,⟨⟨Z794,(R Z5176 u84 84),Z794,Z794⟩,⟨Z1735,Z6335,Z1735,Z1735⟩,⟨(R Z2634 u52 52),Z7078,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35002 ok35002)
