import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s40667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227993) (lf 7969714100451206758426) (lf 57349)) (node (lf 53330676293661) (lf 1117018061242564708) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144030826654) (lf 918836585679126586) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400238713586335782) (lf 6051162634893771505672) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 106507) (lf 9060401163) (lf 7010555471708161441828) (lf 106507)) (node (lf 1035923583015338118) (lf 85769021210652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 1035937872572366920) (lf 1630279) (lf 1630279)) (node (lf 131407076245678) (lf 7305676339897124077576) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456909) (lf 125353654517812) (lf 1044942878038360132) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 8412724198492798189612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6241755205) (lf 1130500272620437512) (lf 6241755205) (lf 6241755205)) (node (lf 140754267504828) (lf 828750301761896460) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 972865490509791368) (lf 109956934729735) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015642841255) (lf 837769592020877366) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869899) (lf 1130496975696117792) (lf 6241869899) (lf 6241869899)) (node (lf 3260711) (lf 1071950179734994964) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335429) (lf 3391845) (lf 7010555466210603302938) (lf 1335429)) (node (lf 15100813457) (lf 900805692213329948) (lf 15100813457) (lf 15100813457)) (node (lf 106115288670369) (lf 900825484362317888) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805189808295) (lf 7969660047360073564168) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293082253) (lf 1008892087498440732) (lf 7453250308979743342630) (lf 95118293082253)) (node (lf 1333122667527831560) (lf 918828887084269612) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 48933166964805) (lf 8486529206778466173004) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056419) (lf 7305766411889671651336) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 100064886964278) (lf 1071984267414536254) (lf 12013723795)) (node (lf 16040452263) (lf 1026920777309929524) (lf 16040452263) (lf 16040452263)) (node (lf 6510190665) (lf 1130494775330652172) (lf 6510190665) (lf 6510190665)) (node (lf 3416479) (lf 7453250294686092181516) (lf 3416479) (lf 3416479))) (node (node (lf 6862900449933387776138) (lf 112159514902604) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576115755) (lf 7527172402059630149686) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510272543) (lf 138004682539044) (lf 6510272543) (lf 6510272543)) (node (lf 3375413) (lf 828747003898052630) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 1071950180540301344) (lf 4630585349)) (node (lf 15235113123) (lf 7084387479601361141788) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 105560230510656) (lf 13624713411) (lf 13624713411)) (node (lf 7047274569) (lf 6051225685288554807304) (lf 7047274569) (lf 7047274569))) (node (node (lf 385035) (lf 900814492534374444) (lf 7969849215037097885734) (lf 385035)) (node (lf 837765199746654346) (lf 8412553061706957799468) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595147973) (lf 1026943867054456922) (lf 128106595147973) (lf 128106595147973)) (node (lf 974935) (lf 5534689831825006821388) (lf 974935) (lf 974935))) (node (node (lf 10537312389) (lf 900822189384204346) (lf 10537312389) (lf 10537312389)) (node (lf 105564995961004) (lf 109956934729780) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564237461) (lf 1130507970007253012) (lf 14564237461) (lf 14564237461)) (node (lf 3162383) (lf 7453376395475658784780) (lf 3162383) (lf 3162383))) (node (node (lf 10478164982626875817996) (lf 9329000534) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9224227823600260169882) (lf 1026920777310191670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752589619360) (lf 1130522265135022122) (lf 140752589619360) (lf 140752589619360)) (node (lf 3309887) (lf 6494019608349008805910) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 7969903254934091546656) (lf 13221798021)) (node (lf 94569074278532) (lf 900805693421453340) (lf 94569074278532) (lf 94569074278532)) (node (lf 11953940561512800755716) (lf 918844282260521032) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108541542600) (lf 6493992579054663139336) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695903) (lf 102263909990452) (lf 1044936280431722544) (lf 1695903)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979623499) (lf 137999045009434) (lf 58829979623499) (lf 58829979623499)) (node (lf 141303956185273) (lf 6272568601973985820684) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416458903) (lf 105558888153099) (lf 12416458903) (lf 12416458903)) (node (lf 1387172460461703204) (lf 136347495612468) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426882121) (lf 138004682424342) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162395) (lf 6051252713483388846100) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 136348770959450) (lf 4228128799) (lf 4228128799)) (node (lf 4228341815) (lf 864793389076840506) (lf 4228341815) (lf 4228341815)) (node (lf 13134604253569890156580) (lf 1130514569895690302) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227975) (lf 7969849206241004863510) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548869) (lf 3359067) (lf 6493992588950267789338) (lf 548869)) (node (lf 10625756967207516225552) (lf 136347495776267) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 175926223028272) (lf 1035930175722405946) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726957799) (lf 7010393326728413020168) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1155211) (lf 85771235524636) (lf 7969786163542802956324) (lf 1155211)) (node (lf 3288653861) (lf 85769021243420) (lf 3288653861) (lf 3288653861)) (node (lf 12027736550504451858438) (lf 1035940071327055948) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 958563) (lf 7231916385199915925512) (lf 958563) (lf 958563))) (node (node (lf 792721505079361672) (lf 136348502523956) (lf 1044943977549987910) (lf 792721505079361672)) (node (lf 4228259887) (lf 1026915280154820652) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 891787500862357512) (lf 130305886871749) (lf 130305886871749)) (node (lf 17249018049) (lf 1071944681639903244) (lf 17249018049) (lf 17249018049))) (node (node (lf 972878685320413320) (lf 109960491647048) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 7010591510958326464662) (lf 8486340043499488362550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107521051) (lf 1130512368859136032) (lf 6107521051) (lf 6107521051)) (node (lf 3457321) (lf 891813891221798932) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335431) (lf 3359079) (lf 1044936278955327514) (lf 1335431)) (node (lf 2617548835) (lf 1008892084880834588) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545776) (lf 9150485886046581620800) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076843046387410583718) (lf 6051207670890045292552) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112710479093893) (lf 1035913685262712860) (lf 7969786164642314584102) (lf 112710479093893)) (node (lf 58827831894059) (lf 1026915279751774252) (lf 58827831894059) (lf 58827831894059)) (node (lf 7047028807) (lf 7114276950) (lf 7047028807) (lf 7047028807)) (node (lf 1859763) (lf 7305793433487435923464) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 1008906381418037302) (lf 8560262136579375169606) (lf 7748434236364146507923)) (node (lf 4362477615) (lf 102260621656116) (lf 4362477615) (lf 4362477615)) (node (lf 794697) (lf 1130507969470382092) (lf 794697) (lf 794697)) (node (lf 3383707) (lf 7969786150348663422988) (lf 3383707) (lf 3383707))) (node (node (lf 837756402512576650) (lf 112159515033676) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1414164371814629402) (lf 8412616117599299239990) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 1130507971215212582) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 7305631311597431685142) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3359091) (lf 882806692772347936) (lf 2483200005)) (node (lf 6778298403) (lf 8264979100320919928860) (lf 6778298403) (lf 6778298403)) (node (lf 14161600707) (lf 1035933474257322048) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 828747002958528520) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187979) (lf 94567328858156) (lf 7010555475006696325162) (lf 1187979)) (node (lf 26941055131685) (lf 864785692495446060) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 125351439925338) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712130791) (lf 6124985642184786214924) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856606773254) (lf 102260621656075) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105564995944592) (lf 1035937872303685684) (lf 105564995944592) (lf 105564995944592)) (node (lf 14094467220) (lf 138004682407956) (lf 14094467220) (lf 14094467220)) (node (lf 3293455) (lf 8560262104693537964044) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 123151745499143) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559213) (lf 1008906378532306998) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 1130507971886301232) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 7010555464011580047382) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3416479) (lf 6272640672762163413028) (lf 319495)) (node (lf 1026915284114751620) (lf 900805694495195164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758931139) (lf 1026930672914841672) (lf 13758931139) (lf 13758931139)) (node (lf 199018786078794) (lf 7969732104954111623176) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1140957193) (lf 109960223064116) (lf 7305793455477668479024) (lf 1140957193)) (node (lf 103915728511141) (lf 9150503889449974857772) (lf 103915728511141) (lf 103915728511141)) (node (lf 927853687049044106) (lf 138001997799494) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1153058410315186360) (lf 6051225687487578062860) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14564139159) (lf 105562445135936) (lf 14564139159) (lf 14564139159)) (node (lf 1499191) (lf 7114276916) (lf 1499191) (lf 1499191)) (node (lf 1549304248956297288) (lf 765696606900404250) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3326235) (lf 7231844334202947633172) (lf 3326235) (lf 3326235))) (node (node (lf 253979) (lf 1035951068658057312) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 864793390150582330) (lf 4228309023) (lf 4228309023)) (node (lf 130307766132933) (lf 1130512371275055172) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162443) (lf 7969885235038023893014) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3178845) (lf 6272640667264605274138) (lf 548875)) (node (lf 12953329823) (lf 7379472334386467536924) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421873) (lf 1026922976333479994) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805324288167) (lf 5534689829625983565832) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155085) (lf 900805696441352220) (lf 972878685588357156) (lf 1155085)) (node (lf 7046832167) (lf 1008892085552283676) (lf 7046832167) (lf 7046832167)) (node (lf 127007486189767) (lf 1026932871938129996) (lf 127007486189767) (lf 127007486189767)) (node (lf 811091) (lf 1071953477464621064) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 864791188308672523) (lf 130856380727384) (lf 1812127763)) (node (lf 11879702699) (lf 1116987273641803820) (lf 11879702699) (lf 11879702699)) (node (lf 112713499443340) (lf 1130531058946473992) (lf 112713499443340) (lf 112713499443340)) (node (lf 3187075) (lf 6272640659568023879692) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 1035937874518523976) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 7527136373262611120182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 138004682506272) (lf 6241869853) (lf 6241869853)) (node (lf 3260715) (lf 1071964473386369044) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3391851) (lf 6493992592248802672672) (lf 1597579)) (node (lf 11208532131) (lf 6863008536317934354460) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 8412634137495366893632) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047274597) (lf 828744803935240200) (lf 7047274597) (lf 7047274597))) (node (node (lf 7526974222789667537028) (lf 1116978477548142603) (lf 882806693175001126) (lf 7526974222789667537028)) (node (lf 90068884532267570048622602) (lf 7379517379178834346028) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5973286981) (lf 123152416637014) (lf 5973286981) (lf 5973286981)) (node (lf 958565) (lf 7969885227341442498568) (lf 958565) (lf 958565))) (node (node (lf 1243022085866012676) (lf 100062672109575) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 401453) (lf 105558888153140) (lf 401453) (lf 401453)) (node (lf 1728595) (lf 138004682342412) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 891813890684928012) (lf 3260681) (lf 3260681))) (node (node (lf 51129505521691) (lf 123154362794070) (lf 51129505521691) (lf 51129505521691)) (node (lf 103916399583387) (lf 918834385313693750) (lf 103916399583387) (lf 103916399583387)) (node (lf 794713) (lf 1130522264866586662) (lf 794713) (lf 794713)) (node (lf 3522871) (lf 6125057705276382412822) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3539315) (lf 7305766425083811184672) (lf 10000343173)) (node (lf 3557072901) (lf 7527136358968959959068) (lf 3557072901) (lf 3557072901)) (node (lf 8338874188302428700867) (lf 1008911876761583680) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 991337) (lf 1071941382836535304) (lf 991337) (lf 991337))) (node (node (lf 1695889) (lf 1026915279751708683) (lf 909828291207708714) (lf 1695889)) (node (lf 11068262641749675245580) (lf 864785693569187884) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128107668906121) (lf 136347495776346) (lf 128107668906121) (lf 128107668906121)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 1026922978682372154) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187603) (lf 1026932871938015284) (lf 3557187603) (lf 3557187603)) (node (lf 5973401623) (lf 1130494776001740822) (lf 5973401623) (lf 5973401623)) (node (lf 3227925) (lf 7010438369321756573716) (lf 3227925) (lf 3227925))) (node (node (lf 720662262378037388) (lf 125351037190151) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244535) (lf 8412724203990356328502) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 1130531061630828592) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 1071953478404145174) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3539325) (lf 7305658340891777351716) (lf 1368199)) (node (lf 6912598055) (lf 8412634117704157593628) (lf 6912598055) (lf 6912598055)) (node (lf 125907840344261) (lf 1008916274136957000) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676941) (lf 828753600028393480) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 9060401204) (lf 1071984266475012144) (lf 2214731785)) (node (lf 130304007577741) (lf 1035922479141011500) (lf 130304007577741) (lf 130304007577741)) (node (lf 113263322349706) (lf 675614718748180488) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056379) (lf 828747003226963980) (lf 2056379) (lf 2056379))) (node (node (lf 12416360585) (lf 1026926277485690944) (lf 12416360585) (lf 12416360585)) (node (lf 11437512784544503578662) (lf 123152416636980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 1130507970409906202) (lf 16711885001) (lf 16711885001)) (node (lf 3522845) (lf 6125057704176870785044) (lf 3522845) (lf 3522845))) (node (node (lf 10805829787) (lf 123154631311456) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405471) (lf 900822186095870010) (lf 106115691405471) (lf 106115691405471)) (node (lf 1044961022799544484) (lf 1130531063107223622) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3342667) (lf 1071975468637028374) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7453232287984164061210) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 8412490002516081475612) (lf 12953329821) (lf 12953329821)) (node (lf 106115691323553) (lf 1008908578226700346) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 6493920521460625080328) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 80999653353768227677749252) (lf 85767678558219) (lf 1071984265669705764) (lf 80999653353768227677749252)) (node (lf 7046733833) (lf 819749693805723692) (lf 7046733833) (lf 7046733833)) (node (lf 1035941177416278150) (lf 8412724216084984234060) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056439) (lf 909828288926007304) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 900819985864507403) (lf 7969885257028256448574) (lf 10403094675)) (node (lf 11745452199) (lf 918834384642424884) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1130485979237498892) (lf 13893198023) (lf 13893198023)) (node (lf 3252619) (lf 6494019602851450667020) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897477251082) (lf 1117002667811340360) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622839) (lf 8412580088802280210486) (lf 16711622839) (lf 16711622839)) (node (lf 12839366271999406604316) (lf 138001058660388) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3440941) (lf 8560262109091584475156) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 7305658338692754096160) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 819740900128636956) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 105559156768832) (lf 5033746499) (lf 5033746499)) (node (lf 7047274569) (lf 7453160220494521352200) (lf 7047274569) (lf 7047274569))) (node (node (lf 139275) (lf 819749693805658123) (lf 1044936279760633894) (lf 139275)) (node (lf 102815948431523) (lf 8412535047308448284716) (lf 102815948431523) (lf 102815948431523)) (node (lf 7047159881) (lf 1117018059967332438) (lf 7047159881) (lf 7047159881)) (node (lf 8121147495) (lf 8560199052099731406856) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 1116992772206690358) (lf 10537312403) (lf 10537312403)) (node (lf 401425) (lf 1035933474257109044) (lf 401425) (lf 401425)) (node (lf 1728707) (lf 1130493676355878932) (lf 1728707) (lf 1728707)) (node (lf 3244301) (lf 7453340366678639755276) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521685) (lf 125353654517846) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224227824150620029098) (lf 918834386655871030) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321697) (lf 138001058709546) (lf 6510321697) (lf 6510321697)) (node (lf 3473723) (lf 6494001593950499291158) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 1071964474191675424) (lf 11074117765)) (node (lf 55528894341157) (lf 8412580074508629049372) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 1116998268758081600) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608659657) (lf 7969714090555602108424) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302663) (lf 1116987274916986924) (lf 1071975469979205674) (lf 1302663)) (node (lf 97318390292645) (lf 900814489514475564) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 9150621011627589025888) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1693419988130267224) (lf 7969660049559096819724) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10805764245) (lf 102263910383674) (lf 10805764245) (lf 10805764245)) (node (lf 12282388627) (lf 123151745466420) (lf 12282388627) (lf 12282388627)) (node (lf 5839052823) (lf 1130507970141470742) (lf 5839052823) (lf 5839052823)) (node (lf 3227927) (lf 828747003763834900) (lf 3227927) (lf 3227927))) (node (node (lf 846764701413179532) (lf 126453166162010) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362592311) (lf 1116992771199942710) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 138002266783818) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 1044936278686892054) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9731907717) (lf 3441023) (lf 6494019616045590200356) (lf 9731907717)) (node (lf 127005338427555) (lf 85767947468828) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758931077) (lf 8412724213885960978504) (lf 13758931077) (lf 13758931077)) (node (lf 16040902830) (lf 8560036922513145774088) (lf 16040902830) (lf 16040902830))) (node (node (lf 270353) (lf 123154362794036) (lf 130854635896894) (lf 270353)) (node (lf 8707709976289488486564) (lf 1026915279752085548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996941) (lf 1130493675550572552) (lf 5167996941) (lf 5167996941)) (node (lf 2056381) (lf 7969687071156861091852) (lf 2056381) (lf 2056381))) (node (node (lf 14563942537) (lf 1116998270033264704) (lf 14563942537) (lf 14563942537)) (node (lf 105015777091751) (lf 1117018059967332404) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 1130531060154433562) (lf 15101272265) (lf 15101272265)) (node (lf 3277089) (lf 6494001592850987663380) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 1035953267681312868) (lf 12819095707) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 918836584605384762) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731273252903) (lf 138004682965080) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 6272613645666841002010) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90117) (lf 3277145) (lf 1071944682579427354) (lf 90117)) (node (lf 10625612834976808796176) (lf 126453166194790) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 860289795624386718) (lf 9150503897146556252218) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407277777123) (lf 6272523563778688778248) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 221195) (lf 123154362793995) (lf 7231916400593078714404) (lf 221195)) (node (lf 1035927981061849222) (lf 1116978477548617756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630687899719) (lf 112156226535500) (lf 56630687899719) (lf 56630687899719)) (node (lf 860209) (lf 1071950178929688584) (lf 860209) (lf 860209))) (node (node (lf 10805715081) (lf 126452897726516) (lf 130855038550084) (lf 10805715081)) (node (lf 1433647) (lf 1008900881645305900) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 138001058430984) (lf 5167947789) (lf 5167947789)) (node (lf 974911) (lf 7010483400919983849484) (lf 974911) (lf 974911))) (node (node (lf 972878685320429716) (lf 109960223178824) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 100617327796375) (lf 837769592289312822) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869851) (lf 1130500274231050272) (lf 6241869851) (lf 6241869851)) (node (lf 3309863) (lf 8560081965106489327636) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597573) (lf 3424613) (lf 7305703371390492999706) (lf 1597573)) (node (lf 15101075617) (lf 918820090991247388) (lf 15101075617) (lf 15101075617)) (node (lf 141300197695665) (lf 8265042170506912530496) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394310) (lf 1071938084301602824) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112710479126669) (lf 1008892087766876188) (lf 828759099599880230) (lf 112710479126669)) (node (lf 1400875) (lf 94563771777068) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 123151745499222) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056403) (lf 7453340364479616499720) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 100064886997046) (lf 7969885260326791331908) (lf 14161207443)) (node (lf 16040583343) (lf 100062672109620) (lf 16040583343) (lf 16040583343)) (node (lf 630857) (lf 1130496974353940492) (lf 630857) (lf 630857)) (node (lf 3449251) (lf 7969759128750899150860) (lf 3449251) (lf 3449251))) (node (node (lf 711654513434574986) (lf 1008918476045942860) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638576050203) (lf 900819986804178998) (lf 34638576050203) (lf 34638576050203)) (node (lf 745559) (lf 1130496976098770982) (lf 745559) (lf 745559)) (node (lf 3391797) (lf 7010456384819777716246) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 828759099197227040) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 7379535384781250838556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1116998268757917760) (lf 14161584323) (lf 14161584323)) (node (lf 8121032805) (lf 6125012661583527231496) (lf 8121032805) (lf 8121032805))) (node (node (lf 385031) (lf 900814492802809900) (lf 1071961176059396134) (lf 385031)) (node (lf 837764100167843978) (lf 837764095804915756) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 110514274869385) (lf 1035951066443415642) (lf 110514274869385) (lf 110514274869385)) (node (lf 974903) (lf 5682263784414951669772) (lf 974903) (lf 974903))) (node (node (lf 1237015) (lf 918836587893719098) (lf 1237015) (lf 1237015)) (node (lf 97318457409680) (lf 109957203165236) (lf 97318457409680) (lf 97318457409680)) (node (lf 14497235140) (lf 1130512368053829652) (lf 14497235140) (lf 14497235140)) (node (lf 3211535) (lf 7969885229540465754124) (lf 3211535) (lf 3211535))) (node (node (lf 10478164980977407000588) (lf 136348502523990) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559227) (lf 1035927976699150390) (lf 12953559227) (lf 12953559227)) (node (lf 17181712544) (lf 1130531061228175402) (lf 17181712544) (lf 17181712544)) (node (lf 3350935) (lf 828755799991205910) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3219847) (lf 8560262115688654241824) (lf 1105927)) (node (lf 125355869642914) (lf 8265042150715703230492) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713432342723) (lf 9150503904843137646664) (lf 112713432342723) (lf 112713432342723)) (node (lf 136355080093896) (lf 828752500516749320) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695919) (lf 105557411659787) (lf 130854233178160) (lf 1695919)) (node (lf 130303739125925) (lf 918828888023990316) (lf 130303739125925) (lf 130303739125925)) (node (lf 58829979607107) (lf 137999447662624) (lf 58829979607107) (lf 58829979607107)) (node (lf 141303956054201) (lf 7231799293808627335180) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563942551) (lf 105559156588551) (lf 14563942551) (lf 14563942551)) (node (lf 1387172460461703188) (lf 123151745499188) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769417) (lf 1130491477735243802) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195163) (lf 6272613642368306118676) (lf 3195163) (lf 3195163))) (node (node (lf 270367) (lf 1026943867054456839) (lf 270367) (lf 270367)) (node (lf 4228341807) (lf 8265006138411358617658) (lf 4228341807) (lf 4228341807)) (node (lf 13134604255219358924836) (lf 1130522266477199422) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3260743) (lf 1071961174985654294) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3440987) (lf 828752501724708890) (lf 155655)) (node (lf 10625756967207516209168) (lf 136348770959466) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 175926223028256) (lf 102261695627322) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777095) (lf 7305541231908302716936) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1269899) (lf 819740903416971292) (lf 8560081973902582349860) (lf 1269899)) (node (lf 2617548809) (lf 1116978477548650524) (lf 2617548809) (lf 2617548809)) (node (lf 12027736550504384708614) (lf 112157300277324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 958547) (lf 7305703361494888349704) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 136348770959412) (lf 130855172767814) (lf 1204243)) (node (lf 3154468903) (lf 9150611975841031946284) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 1130512367248523272) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248821441) (lf 6493992581253686394892) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 837769593363054646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 1130514567882424352) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3522857) (lf 1044936278552674324) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597575) (lf 3424615) (lf 8560145018799807512602) (lf 1597575)) (node (lf 2885984291) (lf 1026906483658752028) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545760) (lf 918839882871832640) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266164902) (lf 6124994647185017716744) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 1035913685531148316) (lf 8560081975002093977638) (lf 112711552835717)) (node (lf 58827831861283) (lf 94565113954348) (lf 58827831861283) (lf 58827831861283)) (node (lf 4899528713) (lf 136347495645270) (lf 4899528713) (lf 4899528713)) (node (lf 1728691) (lf 7969876220142187741192) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 1026920779659116598) (lf 1071975471858253894) (lf 1220629)) (node (lf 401455) (lf 102261695397940) (lf 401455) (lf 401455)) (node (lf 6510157841) (lf 1130511268005314572) (lf 6510157841) (lf 6510157841)) (node (lf 3178761) (lf 8560081960708442816524) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 1117004867103031372) (lf 1286173) (lf 1286173)) (node (lf 1414164371814563866) (lf 8486403093894271664182) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510321753) (lf 1130511269750145062) (lf 6510321753) (lf 6510321753)) (node (lf 3359031) (lf 7969714098252183502870) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 891813892027105312) (lf 4630683653)) (node (lf 3557138469) (lf 8412553052910864777244) (lf 3557138469) (lf 3557138469)) (node (lf 15235342531) (lf 105560230543424) (lf 15235342531) (lf 15235342531)) (node (lf 8121032805) (lf 7010456377123196321800) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187975) (lf 1008900883591462956) (lf 7305703380186586021930) (lf 1187975)) (node (lf 26941055131661) (lf 8265006130714777223212) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 1117018059967332442) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712130743) (lf 6272559594774731063308) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777031044682629126) (lf 102263910252602) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466419) (lf 109958276907060) (lf 1466419) (lf 1466419)) (node (lf 14497120404) (lf 1130488178931875862) (lf 14497120404) (lf 14497120404)) (node (lf 3326223) (lf 1071975467965939724) (lf 3326223) (lf 3326223))) (node (node (lf 103914386186381) (lf 123154362794074) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559197) (lf 1026920777310224438) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 1130512369932877872) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 7231916392896497319958) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 3441021) (lf 6494001601647080685604) (lf 581639)) (node (lf 125355869642884) (lf 918820091662532636) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907840311491) (lf 1035937872303800392) (lf 125907840311491) (lf 125907840311491)) (node (lf 199018786078762) (lf 8560027915313891016712) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 2214731789) (lf 109955995041803) (lf 7969885249331675054128) (lf 2214731789)) (node (lf 97318390243469) (lf 94564040491052) (lf 97318390243469) (lf 97318390243469)) (node (lf 927853687049044106) (lf 16846274677) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1153058410315055288) (lf 6125012663782550487052) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10805747849) (lf 1008911878707740736) (lf 10805747849) (lf 10805747849)) (node (lf 30239992635415) (lf 136347495645236) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 1130496975293464602) (lf 15101272265) (lf 15101272265)) (node (lf 3375389) (lf 7305631310497920057364) (lf 3375389) (lf 3375389))) (node (node (lf 4228112407) (lf 1035951068926492768) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 9150449853951027707962) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108474179749) (lf 138004682801220) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195211) (lf 8560181045397803286550) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3277149) (lf 828753601236353050) (lf 286739)) (node (lf 15100813471) (lf 7527046286976412385308) (lf 15100813471) (lf 15100813471)) (node (lf 106115691389105) (lf 102261695660090) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608413863) (lf 5903624711100845686792) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 24740957921293) (lf 900805696709787676) (lf 1044936279626416164) (lf 24740957921293)) (node (lf 7046750217) (lf 9150593952646429409308) (lf 7046750217) (lf 7046750217)) (node (lf 927851487757353094) (lf 1035940071327088716) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 811059) (lf 855785093397463048) (lf 811059) (lf 811059))) (node (node (lf 3422773267) (lf 864791193341919286) (lf 130857454469224) (lf 3422773267)) (node (lf 11879702695) (lf 837769590141796404) (lf 11879702695) (lf 11879702695)) (node (lf 129756131049612) (lf 138004682309640) (lf 129756131049612) (lf 129756131049612)) (node (lf 3195139) (lf 828753600296828940) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707987) (lf 1035937874786959432) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 864791189785149494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 1130494776941264932) (lf 6510321741) (lf 6510321741)) (node (lf 3309867) (lf 7969885233938512265236) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3441003) (lf 7305649331493499338784) (lf 1335443)) (node (lf 11476967587) (lf 7084369465202851627036) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 8486421113790339317824) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 7010438362724686807048) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 1116978478823964700) (lf 891813892429758502) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 7527091331768779194412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047028805) (lf 1117015860944044118) (lf 7047028805) (lf 7047028805)) (node (lf 958517) (lf 8560181037701221892104) (lf 958517) (lf 958517))) (node (node (lf 10182836931262867980292) (lf 100064618692662) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362477613) (lf 105559156588596) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 1130485979774369812) (lf 6107619411) (lf 6107619411)) (node (lf 3326217) (lf 909828289194442764) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 123151745466379) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 918834385582129206) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288929) (lf 1130531060959739942) (lf 6510288929) (lf 6510288929)) (node (lf 3359035) (lf 6272631657866327261206) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 7969849211738563002400) (lf 11074084997)) (node (lf 6778429477) (lf 864776896133988380) (lf 6778429477) (lf 6778429477)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 860233) (lf 6493974564656153624584) (lf 860233) (lf 860233))) (node (node (lf 1302667) (lf 1026915282369413164) (lf 1044936280029069354) (lf 1302667)) (node (lf 1351106279510458404) (lf 9150449846254446313516) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1044953874296258756) (lf 8486529217773582450784) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13872496543863466164312) (lf 7231790286609372577804) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282159251) (lf 1026922978950807610) (lf 12282159251) (lf 12282159251)) (node (lf 3959873587) (lf 1035940071326974004) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1130496975025029142) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326229) (lf 6051225691885624573972) (lf 3326229) (lf 3326229))) (node (node (lf 846764701413228692) (lf 125351037190155) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356244527) (lf 1008906379203444790) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789603) (lf 138004682637360) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 855785094336987158) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3359103) (lf 7969741127546529169444) (lf 1630343)) (node (lf 6912663591) (lf 8486421093999130017820) (lf 6912663591) (lf 6912663591)) (node (lf 15369576645) (lf 1026930672914874440) (lf 15369576645) (lf 15369576645)) (node (lf 15906676909) (lf 7010510420318724866056) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 5771788299) (lf 891817192172601406) (lf 3288473609)) (node (lf 103915460010125) (lf 94565114232876) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1130485978969063432) (lf 1679437) (lf 1679437)) (node (lf 25502318684) (lf 7010456379322219577356) (lf 25502318684) (lf 25502318684))) (node (node (lf 14563844233) (lf 1035933476740448320) (lf 14563844233) (lf 14563844233)) (node (lf 11437512784544503578646) (lf 1117015860944044084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777865) (lf 1130512368456482842) (lf 1777865) (lf 1777865)) (node (lf 3178785) (lf 6493992585651732906004) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 1117015861950873696) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 8265042167208377647162) (lf 106115691372703) (lf 106115691372703)) (node (lf 1062975421309026468) (lf 138004682817606) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490125) (lf 1071984264730181654) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 6494019610548032061466) (lf 1106053)) (node (lf 15100813469) (lf 774704904928591900) (lf 15100813469) (lf 15100813469)) (node (lf 141300197744817) (lf 9150611983537613340730) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726941383) (lf 828743704423596040) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000833945388945089052676) (lf 85771235803164) (lf 6494019617145101828134) (lf 81000833945388945089052676)) (node (lf 7046832137) (lf 837764092583641132) (lf 7046832137) (lf 7046832137)) (node (lf 1035941177349128326) (lf 8486511192379956658252) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023651) (lf 972878683709308936) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 900819990360948790) (lf 1071965575716585534) (lf 12013707411)) (node (lf 12819226795) (lf 100061329932340) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 1130488178260787212) (lf 16040714443) (lf 16040714443)) (node (lf 3285391) (lf 828755799320117260) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897410068490) (lf 1117002668079775816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 8486367065097252634678) (lf 16711688377) (lf 16711688377)) (node (lf 6510305367) (lf 1130507971080994852) (lf 6510305367) (lf 6510305367)) (node (lf 3457325) (lf 5903651740395191353366) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3285391) (lf 7453232291282698944544) (lf 872488965)) (node (lf 12013854883) (lf 8264961085922410414108) (lf 12013854883) (lf 12013854883)) (node (lf 6644359235) (lf 1008911876090413120) (lf 6644359235) (lf 6644359235)) (node (lf 860263) (lf 7969669054559328321544) (lf 860263) (lf 860263))) (node (node (lf 139271) (lf 819749699509993516) (lf 130854233096230) (lf 139271)) (node (lf 102816082649251) (lf 819749697295401004) (lf 102816082649251) (lf 102816082649251)) (node (lf 5973286921) (lf 126450951569494) (lf 5973286921) (lf 5973286921)) (node (lf 8121147479) (lf 8560262102494514708488) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 1116992772475125814) (lf 10537312389) (lf 10537312389)) (node (lf 106114751783085) (lf 105560230330420) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 1130494775867523092) (lf 1728659) (lf 1728659)) (node (lf 3260685) (lf 1071961174314565644) (lf 3260685) (lf 3260685))) (node (node (lf 51129505521677) (lf 126450683002891) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227824150620029082) (lf 9150503894947532996662) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288929) (lf 1130507971483648042) (lf 6510288929) (lf 6510288929)) (node (lf 3522875) (lf 828753600967917590) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 7969885240535582031904) (lf 13221601413)) (node (lf 55528894275589) (lf 864776897476165660) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953832472922519257092) (lf 918844280918343752) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835915977) (lf 8560009900915381501960) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433735) (lf 100064618266676) (lf 882806693846089776) (lf 1433735)) (node (lf 97318390292621) (lf 8265042159511796252716) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044953874296258696) (lf 1117015860944126048) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 141303956299961) (lf 8559955859918876213260) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10134659209) (lf 1116994971229945914) (lf 10134659209) (lf 10134659209)) (node (lf 12550824099) (lf 125351037157428) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1130512368188047382) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 7010456383720266088468) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 7114276875) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 7379562422871689527354) (lf 4362592303) (lf 4362592303)) (node (lf 13134604255219359170628) (lf 138003206307928) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3342661) (lf 130854232965142) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13490069641) (lf 3473791) (lf 7010528450110397169700) (lf 13490069641)) (node (lf 127005875298467) (lf 1008892084881113116) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311429) (lf 1008916274808094792) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407076245678) (lf 1071947979906400264) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 401425) (lf 123151745187851) (lf 891820490707484740) (lf 401425)) (node (lf 8707655931444491223180) (lf 1035922479141044268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458688581) (lf 747672312786239496) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105581) (lf 1071941383104970764) (lf 2105581) (lf 2105581))) (node (node (lf 14564139169) (lf 918844280247222279) (lf 14564139169) (lf 14564139169)) (node (lf 105015777091735) (lf 136347495776308) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 138004682457114) (lf 16711950553) (lf 16711950553)) (node (lf 3293473) (lf 828753600833699860) (lf 3293473) (lf 3293473))) (node (node (lf 12819095703) (lf 1035953267949748324) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299327662) (lf 8265060181606887161914) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 56631493189671) (lf 138004683096168) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260753) (lf 828750302701420570) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155653) (lf 3293529) (lf 6125057707475405668378) (lf 155653)) (node (lf 10625756950164884652048) (lf 1117019160485757030) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1581121) (lf 102260621885498) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 6493884492663606050824) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 352267) (lf 136348770959367) (lf 7305703376888051138596) (lf 352267)) (node (lf 1035927981531652230) (lf 1008892084881145884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12027664485213765386246) (lf 1008918473160179788) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 24696913968) (lf 828759097586614280) (lf 24696913968) (lf 24696913968))) (node (node (lf 11879456905) (lf 126453166161972) (lf 909835988728627270) (lf 11879456905)) (node (lf 3288719403) (lf 9150593961442522431532) (lf 3288719403) (lf 3288719403)) (node (lf 6241755149) (lf 1130507969201946632) (lf 6241755149) (lf 6241755149)) (node (lf 25636552766) (lf 7305631306099873546252) (lf 25636552766) (lf 25636552766))) (node (node (lf 972878684649324680) (lf 109956934729739) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015642742935) (lf 8264979114614571089974) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398212635) (lf 138001058627616) (lf 51133398212635) (lf 51133398212635)) (node (lf 3408169) (lf 1071953478269927444) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1138823) (lf 3457381) (lf 855785094605422618) (lf 1138823)) (node (lf 8265006124671624773776) (lf 85767678754844) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197695649) (lf 8412616123096857378880) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394278) (lf 5682272789415183171592) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552868493) (lf 1026906486007955484) (lf 7010555472807673069606) (lf 112711552868493)) (node (lf 58827026571307) (lf 94564040212524) (lf 58827026571307) (lf 58827026571307)) (node (lf 40136939708425) (lf 125351037190230) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056371) (lf 7969849198544423469064) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 1008906381149601846) (lf 1071965576119238724) (lf 12013756563)) (node (lf 1450033) (lf 864793387331960884) (lf 1450033) (lf 1450033)) (node (lf 794701) (lf 1130500272888872972) (lf 794701) (lf 794701)) (node (lf 3482023) (lf 1071950179198124044) (lf 3482023) (lf 3482023))) (node (node (lf 837756402579759242) (lf 1026932874287022156) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 32439015923739) (lf 900819987072614454) (lf 32439015923739) (lf 32439015923739)) (node (lf 745503) (lf 1130500274633703462) (lf 745503) (lf 745503)) (node (lf 3424565) (lf 828750302432985110) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 7305703374689027883040) (lf 2483134469)) (node (lf 1351717) (lf 7527109337371195686940) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 1008911876090445888) (lf 15235326147) (lf 15235326147)) (node (lf 7047258185) (lf 6272586614173472079880) (lf 7047258185) (lf 7047258185))) (node (node (lf 385055) (lf 94563771711499) (lf 7969885243834116915238) (lf 385055)) (node (lf 837765199679471754) (lf 7527136367765052981292) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 128107668906183) (lf 123152416637018) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798647) (lf 5903624713299868942348) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832446984211) (lf 102260353220619) (lf 47832446984211) (lf 47832446984211)) (node (lf 864788446912544912) (lf 1008916274136809524) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14497235092) (lf 1130514567077117972) (lf 14497235092) (lf 14497235092)) (node (lf 3244303) (lf 1071965572361142284) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397525) (lf 136347495612427) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107373) (lf 100062672371766) (lf 12685107373) (lf 12685107373)) (node (lf 140752589619360) (lf 138004682588202) (lf 140752589619360) (lf 140752589619360)) (node (lf 3375425) (lf 1071950179869212694) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3375485) (lf 1071975469308117024) (lf 73735)) (node (lf 1026915284114751620) (lf 8412616103305648078876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495683) (lf 109957203279944) (lf 13490495683) (lf 13490495683)) (node (lf 136355080077512) (lf 7010501413119470108680) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 7600842271574581133446) (lf 105562444922932) (lf 7453340386469849055280) (lf 7600842271574581133446)) (node (lf 103915460059277) (lf 8265060173910305767468) (lf 103915460059277) (lf 103915460059277)) (node (lf 12175256454401242972170) (lf 137999716098084) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 136904835801273) (lf 7453160222693544607756) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416376969) (lf 105562176700480) (lf 12416376969) (lf 12416376969)) (node (lf 11363716796102272647188) (lf 125351037190196) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1549291054346977352) (lf 1130493676758532122) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3244315) (lf 828750302298767380) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 1026943869403299936) (lf 2080595991) (lf 2080595991)) (node (lf 4228341791) (lf 8412580091001303466042) (lf 4228341791) (lf 4228341791)) (node (lf 128108474425541) (lf 1130531062570352702) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293511) (lf 7453367393773962166294) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 7010501423015074758682) (lf 155659)) (node (lf 10805829789) (lf 774704901304713244) (lf 10805829789) (lf 10805829789)) (node (lf 175926222913568) (lf 1116994970223034426) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777063) (lf 7969624018563054534664) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1400971) (lf 837755301926486044) (lf 1071953479343669284) (lf 1400971)) (node (lf 7046750245) (lf 8412724189696705167388) (lf 7046750245) (lf 7046750245)) (node (lf 113812943986883) (lf 1117004865827684428) (lf 113812943986883) (lf 113812943986883)) (node (lf 974947) (lf 7969786148149640167432) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 837769595577647158) (lf 1044946176573243466) (lf 1543675923)) (node (lf 4228243499) (lf 1035922479409578028) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 1130514566271811592) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303889002688) (lf 7010501415318493364236) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 32437673631771) (lf 1026930675263766600) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925142) (lf 9150422830154240180278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 1130522264463933472) (lf 6510321755) (lf 6510321755)) (node (lf 3195179) (lf 7305793440084505690132) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3457383) (lf 7305793443383040573466) (lf 1204363)) (node (lf 2886000675) (lf 85769020932124) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595480224) (lf 918839883140268096) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870067985174806694) (lf 6272568599774962565128) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552966797) (lf 85771235967004) (lf 1071953479477887014) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 1116987273641361452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964745) (lf 1026943867054456918) (lf 48933166964745) (lf 48933166964745)) (node (lf 1126035161941164210) (lf 8560172030501967134728) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10182836931262867980292) (lf 1026920779927552054) (lf 1071984267951407174) (lf 10182836931262867980292)) (node (lf 4362477615) (lf 900825483422728244) (lf 4362477615) (lf 4362477615)) (node (lf 598033) (lf 1130512367516958732) (lf 598033) (lf 598033)) (node (lf 3211529) (lf 1071953477733056524) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 9060434006) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 900819988146356278) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794717) (lf 1130512369261789222) (lf 794717) (lf 794717)) (node (lf 3408183) (lf 8560009908611962896406) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3424627) (lf 972878685319921696) (lf 4630814725)) (node (lf 3020201989) (lf 837755299711893532) (lf 3020201989) (lf 3020201989)) (node (lf 14161633475) (lf 1116998268757950528) (lf 14161633475) (lf 14161633475)) (node (lf 7047258185) (lf 7305604282303086018568) (lf 7047258185) (lf 7047258185))) (node (node (lf 1302673) (lf 1008900880973791243) (lf 7453277332776530870314) (lf 1302673)) (node (lf 24741897609229) (lf 8412580083304722071596) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 126450951569498) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781943) (lf 6493920523659648335884) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238822162438) (lf 1008908577555300359) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3691421747) (lf 112156226453556) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 1130491477466808342) (lf 48934106587159) (lf 48934106587159)) (node (lf 3178773) (lf 5682272796012252938260) (lf 3178773) (lf 3178773))) (node (node (lf 88521223348365) (lf 123151745499147) (lf 88521223348365) (lf 88521223348365)) (node (lf 12684992669) (lf 100062672404534) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 1130514568956166192) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 7305703369191469744150) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 3473789) (lf 828753601907441700) (lf 1122439)) (node (lf 1368103) (lf 918820091930968092) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 109958277021768) (lf 15369543875) (lf 15369543875)) (node (lf 199018785882154) (lf 1071946880394756104) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 3288473613) (lf 112155286732811) (lf 1071965574777061424) (lf 3288473613)) (node (lf 130304007577765) (lf 1008900880974135340) (lf 130304007577765) (lf 130304007577765)) (node (lf 113263389532298) (lf 1130480481410842632) (lf 113263389532298) (lf 113263389532298)) (node (lf 1121531562716496056) (lf 6272586616372495335436) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416458901) (lf 1008911876090232843) (lf 12416458901) (lf 12416458901)) (node (lf 34638307581975) (lf 1026943867054456884) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 1130500273828397082) (lf 16711950553) (lf 16711950553)) (node (lf 3440925) (lf 7969714097152671875092) (lf 3440925) (lf 3440925))) (node (node (lf 253975) (lf 123154362876000) (lf 253975) (lf 253975)) (node (lf 106115691405495) (lf 7527172404258653405242) (lf 106115691405495) (lf 106115691405495)) (node (lf 1062977070778040516) (lf 1130514570432561222) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244363) (lf 1071965573032230934) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548883) (lf 3162463) (lf 7010510430214329516058) (lf 548883)) (node (lf 123708011454623) (lf 774704903854850076) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 1116994970223067194) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 6051198663690790535176) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42333143932933) (lf 918820095219302428) (lf 130854233079844) (lf 42333143932933)) (node (lf 3288637449) (lf 1026906484061798428) (lf 3288637449) (lf 3288637449)) (node (lf 8486430125394151096454) (lf 112157300310092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 882806691161735176) (lf 679987) (lf 679987))) (node (node (lf 5570256915) (lf 900819985864507399) (lf 7305793463174249873470) (lf 5570256915)) (node (lf 12819243183) (lf 864791188308672564) (lf 12819243183) (lf 12819243183)) (node (lf 1062962225558880396) (lf 666609718516678668) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3219847) (lf 7305658327697637818380) (lf 3219847) (lf 3219847))) (node (node (lf 85231410240267290920763402) (lf 109958276907015) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 864791190053584950) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 1130496975964553252) (lf 6510321693) (lf 6510321693)) (node (lf 3375405) (lf 8560181044298291658772) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3457387) (lf 6272640670563140157472) (lf 1597587)) (node (lf 12013838499) (lf 7379517370382741323804) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 918839884214009920) (lf 4765294659) (lf 4765294659)) (node (lf 7047274597) (lf 7231799291609604079624) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046286980976582794) (lf 94561490010119) (lf 909828290939273254) (lf 7527046286980976582794)) (node (lf 96218878664867) (lf 819749695953223724) (lf 96218878664867) (lf 96218878664867)) (node (lf 4899512329) (lf 1035953265466703958) (lf 4899512329) (lf 4899512329)) (node (lf 2023543) (lf 1071965572092706824) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 100062672109579) (lf 10537312403) (lf 10537312403)) (node (lf 4362477585) (lf 1008911876090232884) (lf 4362477585) (lf 4362477585)) (node (lf 6107586627) (lf 1130488178797658132) (lf 6107586627) (lf 6107586627)) (node (lf 3178765) (lf 972878683977744396) (lf 3178765) (lf 3178765))) (node (node (lf 51129237069845) (lf 123154631229526) (lf 51129237069845) (lf 51129237069845)) (node (lf 105015911211163) (lf 8265060179407863906358) (lf 105015911211163) (lf 105015911211163)) (node (lf 794657) (lf 138004682555430) (lf 794657) (lf 794657)) (node (lf 3391803) (lf 6493992586751244533782) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 7305793446681575456800) (lf 13221568645)) (node (lf 6778298373) (lf 864776896402423836) (lf 6778298373) (lf 6778298373)) (node (lf 42336097181763) (lf 1026926275271098432) (lf 42336097181763) (lf 42336097181763)) (node (lf 8121032777) (lf 828750301493461000) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433739) (lf 1035922481624170540) (lf 1071961176327831594) (lf 1433739)) (node (lf 1351106279510458380) (lf 7527172396562072010796) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 972888033719779464) (lf 1026943867457142880) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1693419988264583272) (lf 7305577262904345001996) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12282224791) (lf 1035930178205564986) (lf 12282224791) (lf 12282224791)) (node (lf 12550856883) (lf 1117004865827602484) (lf 12550856883) (lf 12550856883)) (node (lf 5839151175) (lf 1130500273559961622) (lf 5839151175) (lf 5839151175)) (node (lf 3162391) (lf 6125012668180596998164) (lf 3162391) (lf 3162391))) (node (node (lf 846764701413228684) (lf 125353654517850) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356244511) (lf 9150593966940080570422) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007363) (lf 138001461477438) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 891813891356016662) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3383707) (lf 8560036937906308562980) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 918820093004709916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495621) (lf 109958277054536) (lf 13490495621) (lf 13490495621)) (node (lf 15906480301) (lf 7305658325498614562824) (lf 15906480301) (lf 15906480301))) (node (node (lf 139273) (lf 6040223755) (lf 972881985465417790) (lf 139273)) (node (lf 130303739076749) (lf 1116987273641639980) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996997) (lf 1130488177992351752) (lf 5167996997) (lf 5167996997)) (node (lf 2105595) (lf 7305604284502109274124) (lf 2105595) (lf 2105595))) (node (node (lf 14564139157) (lf 105560230330379) (lf 14564139157) (lf 14564139157)) (node (lf 105015777091763) (lf 1035953265466703924) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040025) (lf 1130514567479771162) (lf 2040025) (lf 2040025)) (node (lf 3211553) (lf 7305649324896429572116) (lf 3211553) (lf 3211553))) (node (node (lf 12819112095) (lf 1117015860944044043) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 8412616119798322495546) (lf 105015911309487) (lf 105015911309487)) (node (lf 1062977070777794724) (lf 1130522267282505802) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3178833) (lf 6051252716781923729434) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 828755800259641370) (lf 1138821)) (node (lf 123708011454621) (lf 819740897712701468) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171377) (lf 1116994970223198266) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941351) (lf 7231790284410349322248) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017446539126980612) (lf 85767946993675) (lf 828755801064947750) (lf 81000834017446539126980612)) (node (lf 1333122667527847972) (lf 864785690750517292) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1646665) (lf 1008918473831350348) (lf 1646665) (lf 1646665)) (node (lf 2023635) (lf 1044936277747367944) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 918834388870463542) (lf 8560199081786545356862) (lf 14161191059)) (node (lf 16040452267) (lf 100061598367796) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1130491476795719692) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 7010528436916257636364) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 112159246434380) (lf 102814874558611) (lf 102814874558611)) (node (lf 136352328261814) (lf 864791191127326774) (lf 136352328261814) (lf 136352328261814)) (node (lf 794715) (lf 1130512369127571492) (lf 794715) (lf 794715)) (node (lf 3506477) (lf 6051225692985136201750) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 6494019613846566944800) (lf 1409359877)) (node (lf 15235080355) (lf 8412535038512355262492) (lf 15235080355) (lf 15235080355)) (node (lf 5570650179) (lf 1026926274868330560) (lf 5570650179) (lf 5570650179)) (node (lf 66527500755017) (lf 8559964864919107715080) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253969) (lf 864785690750451723) (lf 7305766428382346068006) (lf 253969)) (node (lf 6862972516324592599178) (lf 7084387488397454164012) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028745) (lf 1117019159478976598) (lf 7047028745) (lf 7047028745)) (node (lf 8121147447) (lf 1071975467697504264) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286293) (lf 864793392365174842) (lf 1286293) (lf 1286293)) (node (lf 106114751766673) (lf 1116998268757737524) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564352197) (lf 1130496974890811412) (lf 14564352197) (lf 14564352197)) (node (lf 3293453) (lf 7969876222341210996748) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 126453166162006) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 100061598629942) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17181712600) (lf 1130512369530224682) (lf 17181712600) (lf 17181712600)) (node (lf 3244351) (lf 7010510428015306260502) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 8560181050895361425440) (lf 11074183301)) (node (lf 125905692565667) (lf 7527172387765978988572) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 918844281186779208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899593) (lf 6125057697579801018376) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695879) (lf 100059182432267) (lf 891813893100847152) (lf 1695879)) (node (lf 130304007577771) (lf 8412616112101741101100) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044953874296242312) (lf 9150621013826612281444) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136905775456473) (lf 1071938084570038284) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416376981) (lf 1116994971498381370) (lf 12416376981) (lf 12416376981)) (node (lf 12550824083) (lf 126450683002932) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 1130514567211335702) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293463) (lf 7305604288900155785236) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 9329000538) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148527) (lf 7527136375461634375738) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134604255219359170596) (lf 16846274744) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3162439) (lf 7231979443291280621590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 900799099506311300) (lf 3539327) (lf 7969759141945038684196) (lf 900799099506311300)) (node (lf 127005875364007) (lf 1026906483659030556) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369543813) (lf 9150593976835685220424) (lf 15369543813) (lf 15369543813)) (node (lf 16040706222) (lf 6494019600652427411464) (lf 16040706222) (lf 16040706222))) (node (node (lf 9731940489) (lf 125353386082356) (lf 909834889216999492) (lf 9731940489)) (node (lf 8707709976289488486540) (lf 94565114265644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 1130494775062216712) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105533) (lf 6051252709085342334988) (lf 2105533) (lf 2105533))) (node (node (lf 14564139145) (lf 918844284206678088) (lf 14564139145) (lf 14564139145)) (node (lf 101717107859607) (lf 7379535399074901999670) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 1130493677161185312) (lf 16711885001) (lf 16711885001)) (node (lf 3162407) (lf 7305658332095684329492) (lf 3162407) (lf 3162407))) (node (node (lf 855771900802187414) (lf 125353654567012) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 864796144299327646) (lf 8412634134196832010298) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 65427854647335) (lf 5460866824533992112136) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342673) (lf 7010483408616565243930) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 6272631660065350516762) (lf 286725)) (node (lf 10625756967207516225564) (lf 1117019160754192486) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356162593) (lf 1008908577555529786) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643239) (lf 828739306377019400) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 614411) (lf 774704907143184412) (lf 7453277329477995986980) (lf 614411)) (node (lf 8486322024707295297670) (lf 1026906483659063324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 1026932871938097228) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 974965) (lf 7010555456314998652936) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 7113965579) (lf 972886383511928902) (lf 11879587985)) (node (lf 3288719399) (lf 8486529189186280128556) (lf 3288719399) (lf 3288719399)) (node (lf 12249052438445024641036) (lf 1130511267736879112) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17249018081) (lf 7969714092754625363980) (lf 17249018081) (lf 17249018081))) (node (node (lf 972878685320429704) (lf 109960491614280) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 135801968320663) (lf 8412553067204515938358) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107586635) (lf 1130507970812559392) (lf 6107586635) (lf 6107586635)) (node (lf 3424553) (lf 882806691967041556) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1204359) (lf 3539301) (lf 891813891624452122) (lf 1204359)) (node (lf 1335331) (lf 85767947190300) (lf 1335331) (lf 1335331)) (node (lf 7121298999747529801888) (lf 900825485704495168) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8781695141208057757862) (lf 5903633718300100444168) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 95118293049477) (lf 1026906486276390940) (lf 7305703377987562766374) (lf 95118293049477)) (node (lf 58827831877675) (lf 1008900880973856812) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973286983) (lf 126450683035734) (lf 5973286983) (lf 5973286983)) (node (lf 1859795) (lf 1071961174046130184) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 1008906378532012043) (lf 8560262135479863541828) (lf 14161240211)) (node (lf 3288719405) (lf 900822184887795764) (lf 3288719405) (lf 3288719405)) (node (lf 630801) (lf 138001058463756) (lf 630801) (lf 630801)) (node (lf 3547567) (lf 828759097855049740) (lf 3547567) (lf 3547567))) (node (node (lf 837755303000948874) (lf 1035940073541779532) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1414164371814629418) (lf 8265042165009354391606) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1576312652178309150) (lf 138001058676774) (lf 1576312652178309150) (lf 1576312652178309150)) (node (lf 3473717) (lf 7010483406417541988374) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3539313) (lf 1071953479075233824) (lf 4630618117)) (node (lf 3557072931) (lf 837755298638151708) (lf 3557072931) (lf 3557072931)) (node (lf 13624729795) (lf 1026926274868363328) (lf 13624729795) (lf 13624729795)) (node (lf 860261) (lf 6493947543058389352456) (lf 860261) (lf 860261))) (node (node (lf 9961448981879765155846) (lf 94564040146951) (lf 1071984265803923494) (lf 9961448981879765155846)) (node (lf 1417261) (lf 864785692227010604) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 1117015860944044122) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986667575) (lf 6051198665889813790732) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447049751) (lf 102263910219834) (lf 47832447049751) (lf 47832447049751)) (node (lf 105564995960976) (lf 1026930672914726964) (lf 105564995960976) (lf 105564995960976)) (node (lf 118761350267028) (lf 1130522263658627092) (lf 118761350267028) (lf 118761350267028)) (node (lf 3260687) (lf 1071967771384430604) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 136348770959446) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107357) (lf 1116992771199778870) (lf 12685107357) (lf 12685107357)) (node (lf 1859683) (lf 138001058758704) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 828759098526138390) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3391869) (lf 1071984265401270304) (lf 188423)) (node (lf 125355399856260) (lf 8486403079600620503068) (lf 125355399856260) (lf 125355399856260)) (node (lf 125907571876035) (lf 1008916274136924232) (lf 125907571876035) (lf 125907571876035)) (node (lf 58830516477995) (lf 7305649318299359805448) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187857) (lf 109955995041799) (lf 7969849220534656024624) (lf 1187857)) (node (lf 130303739125901) (lf 8412634126500250615852) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175328511995280900106) (lf 138001460928574) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1153058410315186392) (lf 1071939184081682444) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14563860617) (lf 105559156588555) (lf 14563860617) (lf 14563860617)) (node (lf 1387172460461588500) (lf 126450683035700) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12691900407449987498056) (lf 1130494776270176282) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3277083) (lf 7010483405318030360596) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 1026943869671735392) (lf 4228112411) (lf 4228112411)) (node (lf 4228309039) (lf 8486367067296275890234) (lf 4228309039) (lf 4228309039)) (node (lf 125909316706469) (lf 138004682752062) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342663) (lf 1071964473520586774) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3490139) (lf 7969732114849716273178) (lf 286731)) (node (lf 123705863954589) (lf 6715389547731715719196) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421881) (lf 1008908577555562554) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805324288199) (lf 1071933686255026184) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1663115) (lf 900805692213133319) (lf 891813892295540772) (lf 1663115)) (node (lf 3288653833) (lf 8486511165991677591580) (lf 3288653833) (lf 3288653833)) (node (lf 127007083520195) (lf 1008918473160212556) (lf 127007083520195) (lf 127007083520195)) (node (lf 974899) (lf 8560081958509419560968) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 864791193073483830) (lf 1044953873154637912) (lf 1812111379)) (node (lf 4228243495) (lf 9150620983040286703660) (lf 4228243495) (lf 4228243495)) (node (lf 129756131049668) (lf 1130522262853320712) (lf 129756131049668) (lf 129756131049668)) (node (lf 3162371) (lf 7969732107153134878732) (lf 3162371) (lf 3162371))) (node (node (lf 32437539397651) (lf 1035937872303685639) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076626847213796245654) (lf 7379562420672666271798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869901) (lf 1130531060557086752) (lf 6241869901) (lf 6241869901)) (node (lf 3244331) (lf 7969876226739257507860) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3359083) (lf 1071965573300666394) (lf 1335435)) (node (lf 3422904355) (lf 1116978477548339228) (lf 3422904355) (lf 3422904355)) (node (lf 9445602264933327044768) (lf 8265060184905422045248) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1908841) (lf 6493929528659879837704) (lf 1908841) (lf 1908841))) (node (node (lf 6346382602072256233604) (lf 1116978477548142599) (lf 855785095410728998) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 6863008545114027376684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 1035951066443415638) (lf 57729259986953) (lf 57729259986953)) (node (lf 991349) (lf 7453376393276635529224) (lf 991349) (lf 991349))) (node (node (lf 1243008891726479364) (lf 1035927979182309430) (lf 8560262138778398425162) (lf 1243008891726479364)) (node (lf 4362477613) (lf 918839882200645684) (lf 4362477613) (lf 4362477613)) (node (lf 1513262256455483408) (lf 1130514566540247052) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 3227913) (lf 882806691430170636) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 9328869462) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559979) (lf 9150485880549023481910) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321697) (lf 1130514568285077542) (lf 6510321697) (lf 6510321697)) (node (lf 3424567) (lf 1071944682310991894) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3473779) (lf 1044936279357980704) (lf 9463472261)) (node (lf 6778363941) (lf 7379562406379015110684) (lf 6778363941) (lf 6778363941)) (node (lf 15235375299) (lf 8412724209487914467392) (lf 15235375299) (lf 15235375299)) (node (lf 8121032777) (lf 8559982879317617229832) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433745) (lf 1008900883859898412) (lf 7969786166841337839658) (lf 1433745)) (node (lf 26941055082509) (lf 8486367059599694495788) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 1117019159478976602) (lf 128106595131529) (lf 128106595131529)) (node (lf 136356019617974) (lf 828743704692031500) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10256777044239291965446) (lf 1008908580441292858) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3959857203) (lf 1008918473160097844) (lf 3959857203) (lf 3959857203)) (node (lf 5973401671) (lf 1130493676490096662) (lf 5973401671) (lf 5973401671)) (node (lf 3195157) (lf 6493929535256949604372) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638221) (lf 123154631229530) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 1116992771199811638) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1130522265537675312) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 8560081966206000955414) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3506557) (lf 7010510435711887654948) (lf 1237127)) (node (lf 6912532515) (lf 8265060165114212745244) (lf 6912532515) (lf 6912532515)) (node (lf 13758963909) (lf 1117002666804428872) (lf 13758963909) (lf 13758963909)) (node (lf 1630361895557480490) (lf 6494001586253917896712) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 139277) (lf 112159514787892) (lf 1071975470381858864) (lf 139277)) (node (lf 103915728511117) (lf 1026915279752052780) (lf 103915728511117) (lf 103915728511117)) (node (lf 112163810721930) (lf 1130484879457419272) (lf 112163810721930) (lf 112163810721930)) (node (lf 1153058409375531192) (lf 6493947545257412608012) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14563942549) (lf 1026926274868150279) (lf 14563942549) (lf 14563942549)) (node (lf 65424633159703) (lf 1035951066443415604) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843417) (lf 138001058578458) (lf 1843417) (lf 1843417)) (node (lf 3490077) (lf 1071944682176774164) (lf 3490077) (lf 3490077))) (node (node (lf 516127) (lf 123152416636939) (lf 516127) (lf 516127)) (node (lf 106115691405487) (lf 900822185827434554) (lf 106115691405487) (lf 106115691405487)) (node (lf 1062977070778040484) (lf 1130522267014070342) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260747) (lf 1071967772055519254) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 7305658335394219212826) (lf 548899)) (node (lf 10805813393) (lf 8264916049926136627228) (lf 10805813393) (lf 10805813393)) (node (lf 141300197744825) (lf 8412724206189379584058) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407143526567) (lf 6124985639985762959368) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42334217805837) (lf 85770967367708) (lf 7969885242734605287460) (lf 42334217805837)) (node (lf 7046832165) (lf 9150611967044938924060) (lf 7046832165) (lf 7046832165)) (node (lf 1035937878814244998) (lf 1117004865827717196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13651122103079349665842) (lf 891813890416492552) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10134659219) (lf 900819990092513334) (lf 7969876249829001691198) (lf 10134659219)) (node (lf 16040468655) (lf 900819985864507444) (lf 16040468655) (lf 16040468655)) (node (lf 129756131000460) (lf 1130484879725854732) (lf 129756131000460) (lf 129756131000460)) (node (lf 3227907) (lf 7453232280287582666764) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 109960491778120) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 8265006136212335362102) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241755165) (lf 1130500274499485732) (lf 6241755165) (lf 6241755165)) (node (lf 3391789) (lf 1071965572898013204) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3506539) (lf 828753601639006240) (lf 1597603)) (node (lf 15235063971) (lf 7527091322972686172188) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 9150503900445091135552) (lf 5033730115) (lf 5033730115)) (node (lf 8121032807) (lf 7305586267904576503816) (lf 8121032807) (lf 8121032807))) (node (node (lf 7527046286980775231620) (lf 94561490010123) (lf 972878685722574886) (lf 7527046286980775231620)) (node (lf 102816082665643) (lf 8264961094718503436332) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166948361) (lf 125351439925334) (lf 48933166948361) (lf 48933166948361)) (node (lf 991351) (lf 7969903241739952013320) (lf 991351) (lf 991351))) (node (node (lf 1220755) (lf 100064887128118) (lf 1220755) (lf 1220755)) (node (lf 532529) (lf 1026926274868150324) (lf 532529) (lf 532529)) (node (lf 6107586579) (lf 1130491477332590612) (lf 6107586579) (lf 6107586579)) (node (lf 3195149) (lf 1044936278015803404) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 125353386082390) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 8412634131997808754742) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321753) (lf 1130500274902138922) (lf 6510321753) (lf 6510321753)) (node (lf 3440955) (lf 7010501420816051503126) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 7969876233336327274528) (lf 10000375941)) (node (lf 29140078338053) (lf 8265006121918684200988) (lf 29140078338053) (lf 29140078338053)) (node (lf 55530236715075) (lf 9150611986836148224064) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835916005) (lf 7305631303900850290696) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695883) (lf 1116987274648551468) (lf 1071965574374408234) (lf 1695883)) (node (lf 1351106279510409228) (lf 900814489246040108) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1044945627757707400) (lf 9150612004428334268512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1693419988264583256) (lf 7453151215494289850380) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 819742003734659206) (lf 102261695397899) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388643) (lf 6040502324) (lf 12282388643) (lf 12282388643)) (node (lf 7986667591) (lf 138001058545686) (lf 7986667591) (lf 7986667591)) (node (lf 3211543) (lf 6272586620770541846548) (lf 3211543) (lf 3211543))) (node (node (lf 846763051944411276) (lf 126450683035659) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592315) (lf 1026920777712959542) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 138001998348358) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 972878684648833046) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205138888510980100) (lf 3408255) (lf 1071947981785448484) (lf 9740205138888510980100)) (node (lf 100617059360931) (lf 9150503880653881835548) (lf 100617059360931) (lf 100617059360931)) (node (lf 15369609413) (lf 1117002666804461640) (lf 15369609413) (lf 15369609413)) (node (lf 16040902862) (lf 7969741112153366380552) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288604689) (lf 9328869428) (lf 1044939579503476798) (lf 3288604689)) (node (lf 6936768500368374268044) (lf 1008900880974168108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6241755211) (lf 1130491476527284232) (lf 6241755211) (lf 6241755211)) (node (lf 2056429) (lf 7453178237092054122508) (lf 2056429) (lf 2056429))) (node (node (lf 12416458889) (lf 105562445267008) (lf 12416458889) (lf 12416458889)) (node (lf 101717107957927) (lf 125351439925300) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 1130522264061280282) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244321) (lf 6272640663966070390804) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 1117015862219309152) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309471) (lf 900822187169611834) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 138004682850378) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 6125039693076896153626) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1071950180137648154) (lf 1204357)) (node (lf 12953329809) (lf 864776894657495068) (lf 12953329809) (lf 12953329809)) (node (lf 106115557171361) (lf 7527172407557188288576) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143297191) (lf 7305577260705321746440) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136398098442) (lf 85771235835932) (lf 7010528451209908797478) (lf 81000834017453136398098442)) (node (lf 1333122666856742920) (lf 900814488306352172) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 4899528773) (lf 9150593979034708475980) (lf 4899528773) (lf 4899528773)) (node (lf 2023603) (lf 130854232850440) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 100064618528822) (lf 1071975471321382974) (lf 10403111059)) (node (lf 12819226791) (lf 1008906378532012084) (lf 12819226791) (lf 12819226791)) (node (lf 130855776895174) (lf 1130493675819008012) (lf 130855776895174) (lf 130855776895174)) (node (lf 3350935) (lf 7305676342096147333132) (lf 3350935) (lf 3350935))) (node (node (lf 102815008776339) (lf 112156226453515) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 9150449851752004452406) (lf 1531963) (lf 1531963)) (node (lf 794711) (lf 1130514568150859812) (lf 794711) (lf 794711)) (node (lf 3522861) (lf 6125012669280108625942) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 7305676353091263610912) (lf 2483101701)) (node (lf 12013887651) (lf 819740901202378780) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 1035933474257289280) (lf 13356277955) (lf 13356277955)) (node (lf 8121032807) (lf 1071939183813246984) (lf 8121032807) (lf 8121032807))) (node (node (lf 253963) (lf 864785695783780396) (lf 7453340380972290916390) (lf 253963)) (node (lf 783720904639398026) (lf 837764094731173932) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119310502125765) (lf 136347495776342) (lf 119310502125765) (lf 119310502125765)) (node (lf 974951) (lf 1071984263790657544) (lf 974951) (lf 974951))) (node (node (lf 1220741) (lf 900822189115768890) (lf 1220741) (lf 1220741)) (node (lf 864788446912544912) (lf 918844280247222324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14161584277) (lf 1130500273425743892) (lf 14161584277) (lf 14161584277)) (node (lf 3326221) (lf 1071964472849498124) (lf 3326221) (lf 3326221))) (node (node (lf 10477894764999764770828) (lf 7114244107) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9224218816401005428890) (lf 1008906378532274230) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101264032) (lf 1130514568553513002) (lf 15101264032) (lf 15101264032)) (node (lf 3277119) (lf 7305658333195195957270) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 1071965573703319584) (lf 13221666949)) (node (lf 125905692565637) (lf 900805693153017884) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940559313576148996) (lf 8265060189303468556360) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355080093924) (lf 6272631650169745866760) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433759) (lf 100064886702132) (lf 972878686393663536) (lf 1433759)) (node (lf 103915460059301) (lf 900814490588217388) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 137997837049864) (lf 1663051) (lf 1663051)) (node (lf 141303956185305) (lf 5682272791614206427148) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805764233) (lf 105562176667712) (lf 10805764233) (lf 10805764233)) (node (lf 29140480991253) (lf 7114244148) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769431) (lf 1130522263792844822) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326231) (lf 7969687075554907602964) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 136347495645195) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148511) (lf 864793388808405050) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678058756990325784612) (lf 1130512370872401982) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211591) (lf 7305766419586253045782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 100064618266635) (lf 828759099465662500) (lf 1138699)) (node (lf 819750800901554310) (lf 1035913683047989276) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 9150611991234194735176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407076245678) (lf 7010528434717234380808) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805715085) (lf 125351036878859) (lf 972885284000301124) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 1116987273641672748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458688525) (lf 1130496974085505032) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941693) (lf 6272613637970259607564) (lf 1941693) (lf 1941693))) (node (node (lf 828750302433935496) (lf 918844284475113544) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802102669479) (lf 7527109351664846848054) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869907) (lf 1130494776672829472) (lf 6241869907) (lf 6241869907)) (node (lf 3227943) (lf 7453232284685629177876) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 1117018060974129252) (lf 1318945) (lf 1318945)) (node (lf 864796144299262110) (lf 8486421110491804434490) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13208400238713586335814) (lf 5534653800828964536328) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3178841) (lf 7305631313796454940698) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p40667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffa099cae91b8a04cc1648da1059634c402c808923d636448ff8d13240a06ac057920323c1481603280f723e20c14042920503f607e46b08d7b0222031c903c7410e861d1438887150e321dcc3b18759040a065c2cd814aa40b1bc4201920386f248061478db4a3ff016404486f901fa0984057803302e2074c8fec1f923a547ae06780d515d2371409983151ba60b246d082cb1a620164057831f1b6a037c02c82610066474c8f5828f02e2344a8fac75b10761e028f5c6f903a605dc1478d12918f1dd4320c8630e9d04ce8f58ddd0826374c09986410de2098c6d082891b6a231c1bc8402a3d704cc37888c707fd04ce8fa8132918f190418f83151b6a374c14482631b4104ce46488c702662ba46e280cd03f607e40fa8d611af604448f58df7233637cc2ac8aeaa3f710546ee51f990ea21228fbc4131bb92ba6378826b811a09aa3c1c10b02222ba238ec71d0f0547d637a81f50b4616742e18aeca3e705dc68951ef90ee20c6434883087fb1bc48f7426b86360b02099d1f11b2204cc6bd81e51ac20ff46ee426384c6008413543fd8de20dec20a83fa826747c46c881db017e02f432083fd0de2022c0d281a9038a06ac0e3801f0066042c6a48d310086026439c87190ea209946d08253026547c60ed86f103ba077c6bd8d6122c7022c8f746418c82478c8b151ef823e06a28f6c8610e8147ae6bd8d9123d2020c378858915fa2afc15481970ec61c543a180f9018d47a60d581ad035e352469891e780ae02ba8f2cdf3233637da8f1c6f101b2036c20151638c8247848f1831f062a36d46e9828f1a2637748b1807d02fa475a8f1c6410de20fec20181f903ea478c6898ddd0826374c14782951b6a235c6d051e39bba36446bd86f90dea05f40b88df90b8235240e985b3035a285a8f0c6f1239f03340678402961f01c418f88d7846209fa320c6410dea1a6446b8ae187321ba246bc64111ae1b946ee464191ae0f3c320862f239e2b8426886591a26377458783790d7e36d4382828f10f6210e34287258e4a210a570c641239e2b8437a91e11ba60c541a181070a52170c58251e1866e2b4c1ca8ddca39f18bc46b855b079e450a8b1c6f70d42014c02a85f2a2871adc38291430da5190632086511bf5190635086f70bda37ec34c916315c2190458791d10c49458e46c8aff162211c423391ce91af458c46b51df80e610fc24b4ceb804600dc13048d799d6475c46b51dd8b462bd2574d1d31af5235e46b8ae11bf21bdc25384b10976148c6f98deb1a262ba48cd80550a2603f403e51db8e0a1ca6439872923b3219437951cf95d213bc2708df699d7473c67551d78d4647562398542a3a71bc48e6c08b035133ae8e88df90d421a641e78d6119d637ec31285510c7e2bc2675cceb0c5e2b028a2c1911af52b0635b914487fb0f3c1fe8ac116161adc38288730e5221548e691d186f237728e7c37b1bb9473635b8ceb0d421a6436a862f0c4a18dc5834ac1958215b41fe91638dea1a64390c3990dd50ff639083fd16152b0657c859d16010ff637883fb073637721fdc3fd01be0fea390caf915720f3c361870510e61ca44328ac1063e215467586a10d321c8458386250c5e1b52560c6f1080607e46bd858322c51c861e78ab90d861c1443b872110961bc4560835315f22c2467585cd0d2e14cc57747b181c20ffa393c7270f611eb61d487b30f6a1ca439087a110aa1eb41b086d5051a0dc28d8d1b10f6508f611d823d0d59472e2b891c98cb61b9a8e3c0a30a2d46ae8d587b2a38b215c8e1c8690f45470623785428e47216439187c9081146fe3658709072e1baa8dec237007146ee39487c4a3731ca43e2840aa36f1f143d5c8750f5546d610b813d03a51e963d2840b0e461f228d9c873236321d43d051af86c6461637991850f49213635786d69013213434b476b901221d43b551ad90ea20228d5c87510a946a610e85c48edb1db48d3c85b0f494696120831d057d468e18c82bea34319c423b850e8e1f15b438386e68a6f14dc22d80190fa62184387519f8d860f641b8519d87764654046823306360afa274c44709d1466e0478519088e13c28ccceb309523ac28cbc7070ddd0efe37883c5077d465637883bea3270f243804eb38972129c759519180e6124a8c7c7e3231b20ec3ad460f892a1816302860f0d59462e06b80dd0071462635885e3230f1bcc411918590b621aa11bc235046e1ab28c1c0730a32124a8c0c7090ddd45fe36486ec902b218440a517d8aee1bba8bdc0df044945e633286610d921bac37a86aca2ef01b4082807ca2eb01b4267807ca2e7041c8b8c421068d45be43087f4a2db0c5c33f44e9811e1464274516b8b1234328b4c6f11815459e3858700a2cb1bcc204886710d21f1a8b1c6af0de545861e68700a2bf0f2c380515d8de620248adc87510c9456618e82c0a2af138433651558d5e1b542ee915390ae20864348820a2a30b4c8a7c6f30f362114436514d8d46452e33a8700a293163c270858aa28f1abc35b86290c5e451636a8705228721548a0c87510e544fe38383990af61baa89ec127034544ee35786bd0dad44e629c853b007144de89b855f0ac2308a89bcc210ac630ea629cc531746158c5df4c538abe15845d34c299886314c2ae8c28a26b0ccc169513384e60a72369c6af0da544c62918529193d) (q (ReplayFast.packedGroup 6 0x4b1690b9222a587355c960c3fd1add4ad6359834f06c52e7620286f1173a4ad295ec6f125794afe3788ac307ae2b4295ecb9d17d14aee6b38d710d4a1a643788d4b07260db45ce8b8aa573104c6b74b9d87c20f5c5ce52b7875246ee20491bb0f654ad61ec8b8aa5670d3c1b052af81161bc495752b183f2100a957c2c3058200cc06f91d2a55b04640d452aba4fe352a954c2a3084247ec9338d25059a365a953c63322a90ff60fb83fca52b022c3789294a547022c378803b007a34a46a09295823207240d3524986a60f841d4523381fe48ca8eec6af069e0ea43d9887510aa1b5219ac133252a0c9437c86a50d321bd43788323066a100c1ff843123ba0e3c6d3828f02be340a8b5d16b19e947763788323066a100c94a83cf070a19e430f860d1aae1a6437a86e92492477457f52498ca21bd46f891430ab2156c2d885bd15d90cd6191929515d20c9437c86f50de203840ed81f903f607d434092350862492430f83fb06d24a8c6eb8329066a355c6b792a58ab2044493c52a39592168c563523d860a0c1c6d1523180ce36f491e81ed24614a4e9498402a5431bc40fd837b08054a7e07e9254a53b0c8c33e529b823247f294ad29502654a661188260a3cf033406991e6a52f4a5c94c8d17035a346a94cc1b7035e34d294bcd371ac606cc68e528b82fa4a2a948c6f125214a3e359928ea52b0c8c378929106464a4e070867ca523100c1ca83fea51f0d3c9395269a4d2352c0ee8d4ca51b05f4351928b82e2151293fc1490222043469a5267a4fe499c69152899b7e466c6de528790a61dfa942c1491aa54a0e07980ed19d94a06144828f19f149fe16782cb1b2949f63bb872f90a61cba93dcd0d2336342a93bc0f724ee35fa91fc1ab04051c6638c923ea4f3019c063923702a149de079817719f949d607d80c6a4e70d848d883a8a4e321d43d9526f81c2100a936c0f701e633da935c6b306c2471436a526983be07946b152678592347a932c7a306c1498e37886a50d3207d48ff838f080549864318736a2b71a5c379915b1091497e8a0881ea3f31a5c8fc881ea4bb0164057525b90c61e3292cc21d0861495e3a088610e694956044804f015d494e0ad81d28e3f1f9c063871f0e9549463a280c6a49f031c2438745249b214c3f0524b80d201ac6d652498df21bd437886a50d320e3c21883faa48f10e42ac848aa48b00cc1625243a3f6360a920cdcd2336372a1fec08b07f948fe3ac8148a47b042c08891fd1ad548ee91b80c68e371c6c063523990a61d6291bc75910a61d1238dc71b0e8d48d604180851ad548ce04481cd23cd0956430875484a303e46c1424d849a09541288aa8a3db47b439552318ab205426e3c31f00e20de413f476790761d9a38acdc7052a340a388c6f1246504ce37c86f70de204cc38a80890e22478418f923105f248ce11c82c4a46347849128ddca45f1014101522d84a632b2912c6f10826481e1bc83faa3c31c446d0871523c21a8c6da828b051a344c6fd806d009e01f48fbc4cf09a2150a8e8c0f91b211c6e38d875b02911c4638a813305c20bac6e28dd3010a0c1438881db03f607e40fa8d611af6364403380f7018e47446da80f7051e344c6ee91f7240d1c4638881ab241235ec38a813305d6374c8e88db5051e344c6ee91f782ee05c46c881ad1a914746038831f0462474413f47118e2a04cc1758dd323ee344c388828f23a236d28fdc1c724111c463888d910de247ec1fd520f807a35228fbc7111b2247c60bb8ddc8f07196413347118e2a04cc1758dd323e203dc8fb831f1b6a01a49128d13241e0da46ee837b02fa35846fc878302921d543888773245716cc102520fa3ee0c7c6da80690e2a04cc1758dd301ee47c41708dc5060a0214378920f07f548a63888741018d489638a813323ee0c7c6da82eb24370a3c6e9477d90c21df28fbc1ff0e2a04cc17586f90dea1bc420183ff072a10c238ac71501a647da38acd310266488c90b8d9101d60c5404092251b8a486c8fb80d903f607e46b08d7b035e044403391f1240e031c1858db504fe0da40a487550eae1c4438a87730ec608142ce8196a3ef04cc91183150de247da90dc13324460c54378921b23ef47dc1ff521b9a6204cc91192171b2200cc8fe8d7b035e48946e286f90dee0bfc1188db5061601a401b80eb23e2020407081fb09e235846fb81110b12486a913c8630ec5489669881332446485c6c880eb23e20c5404082c70de20b641628da1006600dc02291fd1af606bc04c87350e221d8491283ff01c207ec2788d611bee04442c48196a44b04cc8fb92238df21bdc37882fd0602023418d9202a3c304cc37c86f70de2032406680cf07fe0cf48f082fd24430c04901c2330589478609986f1019a033c1ff833d1ba6478437c86f501fe03f421892031a25487e279919b0a1637cc6f58435093e48723eec8610fb9487603581e9018e1d043a287110e321fd43f0852f0b36121290dc197018e1d8c90cc8630e85485e0fa86f1062a10641ff41338266377290ac71124271dcc10252078222019c90352118de20ffc907c405241b080c063920ba3da1dca904c6f1240b022c0d251e9a3d206bc0448d30a3d71be437a86f107f6100c18a8430a3c71a9434c806f00e20e3c8f141338de247ac8ff81331ba6104c1ff80cd067d47fe37881f5082a) (ReplayFast.packedGroup 6 0xde46cb828f1b252dee96f82471b321c443da808b0de207c40d283e50732086462c8c1d06be2dea96fc71107ca2cac13092d587fa1a9434c8033046247f41c952a9865e1032595c08b0df21bc400f805d00b2069c0d481f103b12c461c98bc505fa041c21092ea8e2b0c4c19f424796221abc14c82950e220f9403a86f10f66216442d87c90e2a091c94d839516562cec555c3d708111c5614c8b110d5e1ecc42c885b0f920a54122871107fa022c1f2807503fe07c438a91d323f600cc8dd92af1556092c2068b3b255210846db4aab8e22022c12281f123f6474c01991bb0de201d41f283fd0e2a2aac561835f072a2b42588c2450e220ff404583e500ea1bc43da81f123a647ec019871516be092c8dd8ac316220d7c1cb8ad0a3771be437b86f106020bfc4abc31105891c563528699071a485c38a47b58e220f9403a87b525360e645bd47b587ca1c4403a929b07320e543788c59183a0d7e1eb91ba848f092c14c8295048a0f94388807525360e5435983fd01161be435286990dee1bc43d9824710b20d3c1af885b17d22b0c3e48409079e0e4c5e292df05fe4a5469e424785321acc1f2871100ea4a6c3d9885910b61f2442b88690f6a1e8c1258247052a09141ca806507fa022c1b486a50d321bc41b192d501e24be420483cf03c20f6c1eb92bf0726255c96f80c70e8a214c3ac8bc51aa604349424bc58de22f1296fc6f70df24b7a97cc6f112ea2fa41d683a9061a0abc0f0878d10c64bde3a180c6a5ab1c441fe83e506d21bc46a6840d021a25d45f483ad075207b418692d4a5eb11cc2f652df85460be417f810125d546ee1a7928f07520a548dd529b87fa1a9434c817f25360e32965c67d1b214aee43487b49a6b019407881df0406052491c8776945b03341a347118e2234d4516816d1add28b63888d35145a4b2c67a4a2d87ca1c4469a92bb1ac635b41478d6f1ace0e540ba815d06f2352c6b88a2d080e3102965c1711add4aee95d92b925760f94352869925964aec38892df1a694bce08092e4a5e3041c1a352ed8ffa4b8e3e1873ea5774aec3888d3502ea35ba95dd2bb1aee1bd43789217062a358c1ff81fb1a96170497152bb8e2234d41f286a50d3235c497692eb0716057495d52ed9aee1bd437881071ac617142dd8c1907ae314295bc10105d60cfa516c5511aed1c461f28369025635bc1ca871102c205dc0bd8d4b19ea35dc033803d145a35c495d81eb24fe1d54430872b256e35b408392eb86260d1a95bc0f3097601da516c379242e1eb2388cd6f07ca358c38881e124d20dec6b84711a5d635b437c812b03a635bc1f28395145a4a5c92e8d65020202241b492ed1ae24bc41be83131a961c4419f806724fe35ac91a82c70eb60c34115883b256d4bc61f28d6f072a359c95d828b25df059467a52eda5d635b437c812b03a635bc1f28395145a4a5c92e8d6502020da41bc837b062a359c6a5833f00d208a493f82c705b61d6c6b5923510760c2c95bc791055d28b63788a2d14b629341a783d7256d4bae09586a30a8a04ac6b180f707ca35bc1b4816902fa352c9348cf500ce49fc01e828f0eaa359c43083790e561dcc6b88077080e14a4104525d81120404175925ca5d3485c6b652e78446171296cd2c90f912f1611c831905891eb66b3828f1ad90f963d68bc507ca0f845e681ff25b14b3e1fe92cea5cb0bac1a152bd862609fa8f6c6d519c71bcc42b886910cd2f6623b85f2973b1e9c498c8450f110f963d68bc507c21eb45ce92bd179a0f941118930964712ac499c0c723da01da498c59d17a50f9649987ad173a4af41e786f90dea10ac6b18ce31a6e0ff46a683e5126233da49ac01f009e07640d349318d4605f42a243e5821a1be43d68b9d257a1bd41e7842b178a0f941f18935126224cc03a8149073606043ad8b2317b2156c41d834f0d6e1b5c3c8885710d21e8c3da8361075a091c12582ae92671bc4499808b023204f40d352d98b3a4b645e952e38aa216cc65849338f5a2e7495e83cf0df21bd4499842902da10b2499c7ad079e2e7495e92e119ea04ac5e289331ade0e6c971493387c224ca971cce1178a4b8c5918bd9069e0d8c3d487d110be1ecc14c82931aca49cc6b352e3978a0f843d652e18df21bd40b5817108554b7e37c86f502ba4b760ac842aa5b715bc2a252d98dea170a96bc0df259f038433e8d60a4e70c4c46b47ad8f5a2f163788bc51825302e378841307f52f162d18c0a8f5b1eb45e251eb8d660d3c1259272978b2f145e647b38d6e1b523d6d2cf0de20d4c3d982450f5a0fec673927316751eb63d987ad1baa47ac6b792d183ea485c8fe91fb0066007c9118260a3d747ac0fc8d6ea4930c8c0994ccd8cae18923d6c6c3073632fc3d68b5e96ef022c37881a9034a1be4019801f0232098417581d88f671b0c1a98b7716be1acc1d487b30f6e21d442d87a10f5e0d841b8825304e632fc35086f724922da466685a31975492666485a3196d2da632b85ee96bf2da42d18b5e96ef1b0c35787ad16ee1b5442b88690f6a49225bbc6a10dee18bc32585ef16ed1eb635783530f594b3e9688353259d32fe66885a3197d2f162d18bc4a5ab0abc0a492d3a4721e3a968cb23069e4b3e1d487b310ea1f14966c337081146e68dc87b2a5970e541c652c990b621623a4c749018d4b1e6b883fd1ab1))) (q (ReplayFast.packedGroup 6 0x4c4e1ec930aa6231bc45ca83e117c14c3e2d18bde9bcb379407080df261319f409952f9858e479a96fc5b504114b3e33e8d7aa45f038406f867c9b270a546c94de5854a07fc0a181fc9b3b17dc34048d79b8a2d2c6d042a59b3a4b3c0f88b77054a1bd404280871b024a242ac85c30b6a26ca152c2a516ee4c22152c0f511ae4b3c0fc81db00ca0a9400292a302920c3491d42a581ea235c96781f903b6038406f80d901a6019437882a5034e00cc01a810b09e205243ad883b0e8e1f8c063830d050237846f385f70c3e491c6ef42a583e201d415292f903f20a9498681ab11ae4b3c0f881db00ca031c3a08745245e21844298de50ee61d64165814f25be360a986c30d060a3722152c1ab03f2076c07080df00ca0a9407a922f018e0c3497f52e58b6a1564603522f91ae4b3c0f881db00ca1d043a2886110a61dcc3ac8149029e043491792df8b3e0812917cd1d252a34da152c1ab16ee062c0d281f103b6019404880e91bca0b1c15282cd018e1d044308773245e08c459582609bcb03a446b92cf03f2076c07080d900ca02643da87390e6e127442988630eb21d0c0a780c70ab20c346ef8de70c3e12626e1c61f0d01235e46b8d9da5be366e07080df0cfa36d246bc1f911ae366c6f3829925ca37926cdc8d716ee366c14c8dc325ca37126cdcd9d0fc2214c3a281f103b6038406f8065010a0c3406380f12595235e6ce87e110a61d141b481f103f2076c03288d7261a366c6be8085061a03c4063530d96ee235c6ca4d9d9b3a2ddc1b481f103f2076c07080df01b2034c03286f104fe00cc01b81a709e206ac6c58de11b7e03c4042830d018e1d04430877307b2080a46bc0df01b2235a6cec369259e037c06c806504fe0a1411885f7248e36746f98da10c260a646fd4d9d8c3e4b946ce82991be14c0e2fb8280a60310141a352e581c2037c3068680a5bf4b3c0f8807525ca4b7c97cc0f124da360a96fd2e526020ff40fc86a50d3209b41c981f103b6037c032828f051637246c18d9725be20ec3ad877926064be4985c6f107ae2e0a981c7790eb6076c06980650de205240a7810b0b36069c0d58204a5cb037c066834703e20a2c97280e101be1014981930b0cfa3682985cb4b2613038406f867d1b894c1e41d87bea60b36045a58d7ca5cb033406f80f101d235f49728d1ca6074c040f881db01c2037c03292df10761d6c3bc92cb25f3076c06980650de20524101810b25f14c060fc80e101be4b3c1b692ff8cfa379a905c0c724160822967c0df259d4bf620292fb858e0cfa97cc1ab034d48be0ed80cd01be1be437b82ff1afa48bc19f52df8616021496ac747018d4b4e07380f101d2358c68d842105d60d2290cc6f1062a4ac2901c019018e4864389479390321e4a6cbc6f11b2e36dc0469202a58b4b141f583a3237635ea962c7c110321d2293fd27f1af52d2e1198b4aa5230c4433e527f874637123ebc8530fad499611982fca4af1f0c3f3520781121bc416d82c0a3770c5c33e516fa4ae031a6e3c05905c2363e11982609a73031c297916f0e813396378927f0292022c08581a697ef36dc1d18dc897d31bc49034b77811a2f125a5c6f1011a0b641614b3b8462371a588c05d25311ed603280e90f69216601d803d1a72345c92e8d3e8f6b026403b87a38e5e1ce23c4c11102911d561d182ac8cab041c32a46d78de21b5a38ac07124e51b5e0fc831507fd19561fe86a50d32485c975839286bf19f46e942b181be28b2123c0850559069603a86a50d320f9438883fd048e1c543aa8b110f6a4a6c1ca82b10f120d7c1c981f916ee06941498da486bf0f9412387110e2a1d5496a8b110f6a01d494d839505621e2459582670dee1a842f686b70d5e0ff404586f104da01c45f486550f461b5c2ad8181023200e42338bf7184e0d7c5a547a390ae2164434885b0f461f2459d84090de20f5c2398bf697d31ecc14e893110b91e26357829b051e36cc3d98d8f06f2215c6f28869080e1e8c59d42b18e220f9403a82470e2a2c4494d87b50d5e0e541fe86a50d3218bc3d9885710ba21a442287a30f122cec0d281f9072609b419b829c834b1c441f2871516221ed435783fd0d4a1a640d28393079e2b020d2c7150eaa0f94388824716221be404586f1034a474c08c81d905c2042c03a929b072a1ed435787b310ae21a43d18b3b10ba21143c482c707fa0da4032826d06f20a741948be91a9a36046c3808503d60f5c0a492d305612fa6357840715812cee3788be925662cea588c3fd01161be435286990dee07c48fd92c516220e323d9c6af0f651d5638a871101161d540f891d323f600cc8dd4755848e339438883fd1a9e1c5404583e506d2019403a86f90d4a1a6437b87b5253635f435b80f103be49941c9826d178a0bfc17c9295064a060469c855b007a043436b814910ba1d5442288610f121cac14e865500ed499637c86f703f24a4418d8b7b862a0be238ac2470e220f9403a92df16f61c5494d839524ca0de40fc92911b260c541478d96a4cb4abc6ca8ce507fa1a9434c86f10726366c95f8c591b2e0a6c19787b317d22cec42b83a110d2499262cc08b0df21bc4189833f019a04040d28c1da3a604640ec47158e220ff412392df255e022c1f286a50d321bc40f881a523f6366410c8217183a0e4c6cd92bf24ce1c546cb4c1da42e) (q (ReplayFast.packedGroup 6 0x14ba97ec589260a4cd497e9288a60b1bc46df808d23d32f148f44d4f805603920c9cd4f0106064c047851b09da13c42798433260a0c0c191931d1a554c169988192a3ff0b2419a41939a9e162499b81930322001c37892ff1bc20c8c20183ff06d2101469a8d8b23fe37626a7c5890de20e8c6a78029004a00ac06d80dd058a4c1299bc06f1a9e4ce46958323266d4ce62c4806f1a9e4a84047851b09da13c42798433266e0c0c99453378b124a84998c51b0cf94a866f08323254237626a7c5890de20e8c998835f011a2f1418e82c50466353c99ac6f12667023418e82c5006e146c2784d4f9a9e36ba998c3a325fb162400386f725fa4cb63788dbf011a2f1418e91e8a6570c7433e52fd811e146c27684f109e600dc21984410a2e4bf4994c083263b03d4255921ca5fb1bc4181830901ca0b140808db6a3d30b146d782331a9f0a2c6cf400781ea001a152c5591ac1083e2ac8c04800f083c15280e101be001c6a78d731b864c726a7c007054a083c5bb923503b6038406f80651a9e47a40f981f525fa031c3a188630ec64ca46e18dc5264f35849938de6a653356c6de8ddf264f04441d1819aa647002403b51e9841e47a491780df01c2001c09992fca3d348bc1078d4f054a2ddc91a81db00ca031c099874310c61e343b1923503b647a40cc8dc50746379a8f4c1db019a37146c88de723d20e8c163819b00260ab298dc74b018d4bfe2c48d5ca5fb4bf41868ddf1b86379a97ecb771b7636f46e19316a5f3214c38b52cfa62e379a6becb771b89353e003922f1a6716248f24d2b9bbe466c2c48de086bf16249444007a45e04cc98d922f06be0a941078b77246a076c06f80d900ca0f3c98b80c70e86218c3b1878d259e001c0f98d951a564bfc0ca8dc50026043c08882ad1a660b1c6be92331a9e0b3468c4d95a46a49fc0cd81111ac134ae0d582a5041e2ddc91a81db00ca48bc98b80c7259e1d0c431878d06be06446e28d2b1b2a4bf46989323058e4be2991c0e1019a034c37b80af016a008c02d84f10a1d4bf692e8d309b2b06cc6a44d2b81b2037c06681db041e0a945bb923506be48bc98b8065018e4b3c00381f31b8a4bf43a188630f1a0f3c07080d30dee35f46ca932b265a4be416391e71a564ca428952f9854a083c5bb9235055a08ac6d04d9580764cc26bec6a50d3249cc8b9838c800f083c5bb922f1b8a001c152820f16ee48d40ed8065245e4c5c063874310c61e343b1835f019a037c1d1819500260ab416383429a3f36040d68d3c800f001c152820f16ee48d40ed8065245e4c5c063874310c61e343b18d1f0746066c00a8013055a0b1c25593229a3f06ac152820f16ee48d40ed8065245e4c5c063874110c21cac1af8d81095606bc691925d1b2a00fc03b400783560a941078b77246a076c032922f262e031c3a3883b0f7e1d0c431878d06be0c940c893271afa4cc4003803f10b2365468f92f905594cc6152820f16ee48d40ed8065245e4c5c591532f80ca052a6bec1af1b0235f411582cd05594cb607080cd01a613b405885891a5d4cae1078b77245e4c5c1af82a5246a076c06680df01b2017c02b8d2325fa34aa994c44109e14c9e1078b77262e076c06680df01b208c413f836926020faa992c0cd01be0d0a991c2a5041e2ddc91a81db00ca48bc98b80c70e8e20ec3df874510a61f841af80cd01be036424385f726430a1419f8369080a0faa97ec065018e1d1c41d87bf0e8a214c3f0874310c61e342528435090e17dc1408285044e0da415692fd07d54c7e2ac8d5ca63b0a946bd5317861a3712985c36904fd4c162788dbe8f131cbc3fc435f8f12038406f835ea5af0c341d18015002e066c27182b28f13038406f867d041e2ddc09992d30f120a9491a81db01c2034c0328de71af6364493f81f31ac2044406387430e8a218c42987630fc2066c2c48df7233613c46f984330882156424284a51bd51ef62ac92788f13038406f867d02661e242038de68f13083c07080df0cfa04cc37a86f903fe10b41988b7725a60a9437b86f11bce35ec6e292d705f208c41078b77054a49fc6bd81db01be0364032827f1bba0da41be83eb1ac21e243de52ff854a083c5bb927ea5af101c1d18abca5a74c341848dba841f038406f867d041d4b2e1d185b517c537466e8860b1b95366e1d18c0e841f083c0fd8d9b1bcb36d41878de69b3703d410781f303f6037c06986f11b6a36446f38d9b1b8a0b14119828b1b41366e1528d7b0106076c03280c70e86218c3c6876301c2033406983a3045a0ab416391e9032a066400a85891bee466c27684f11be613cc2208deb094a4872107d2d70d4a1a640a18de51b364bfc96583cf0726083a967c2a5258b038406f92ce841f0db418782a503b60384032828f0516083c6b18d6f1ada35942108b4b25a624449628d6a841f0a2c147836d061e076c07080df00ca083c6c19305045a0e8c1f587bd10a61dfc13a8d9d1b21083e145828f06da037c98583a31b2e4c5c210931103221674519820f172d4c5e6dc8b4b1b314c2e378931717054b2e965931aa5ff037c98580e125964bfa425c86910961a5a98dc0e101be4bfa965cde50286038406f926325954c2e6cd81430d4a1a641e7839326154c6611683a3058e0ab23c4c8530eb21e22985c36d26160f5c98bc6f10b462e0298ac3d91701) (ReplayFast.packedGroup 6 0x1d1c41d87bf0e8a214c3f0874310c61e343b180d1062601c405a8bc50746066c00a8013266e0ab42fb82c726414c9e6ea807106fa4af40198156a63b1f9c5bb80b501060194378851b0a3a07a498e8ddf19d236f46f683a3061a304c06386670e061d0c43181138ec61e343f5819903364b5c08984e4a63b020c032931d018e4c9c99f830d1ba94cfe3f38b77264e36e21f1c6f503fe16d42e183e2a63b146c98e53278a3603443f3831316ee020c0329327263a031c8b8932d9b0e0c346c053278fce2ddc05a808300ca1bd40ff85c3263a031c2da83e38de2303c66282a907c636ea98ec7e706264c2697e8d278e8a214c3f0874310c61d8c982933726a237823f3cd270fce0c549844d279a4e04cc3f34d278fce07a428e86f1062a001c1ff84131bae1f9c3788315000e0ffc2098da70fce146c3788315000e0ffc2098083263a0c2c97e8dd908724c143788315000e0ffc20980b501061f7c43187eb09ca13e46dc835f1a4d4c7600383150de2100c1b48065018e1d1442987e10efe4c7499b801704e94c7618a92fca633165c8ad41158332066c27286670e06044e2cb81150226456a6fcc8630fd537ae046831101c913b604784ec8fcf1f9c6f591bb1af937ae3f391bb1bca020c0f38065018e37ac25d8bc503ce020c05a874310c61d8c6cd932702c637e26f5c74310c61d8c3a088610e56079c05a808300ca2f141d18d2da63a066a3f3c7e71a5a377c28e8d7c9bd313dc8ad4d2d8fce02d4041806503ce34b46f280c71b2b1d0c431878d0ec6079c04191e5178a4b5c3a188630fd61d8c0f380d101ae02d404191e5178a13941d184f309ea13e40cc8deb1a6206ac02d80b09a5b079c07180d701061bc428d851d1bda36b418780c70e821d0c43088630e6a1d8c3c687eb1b2a139400492d71b7a0d7c1608d2d058e02726cac30f01a2035c04184f309ea13e46f48d2d06be016c6de931901651f9e3f391bb1afa1f9c8dd8de5095602d4041818b000e0194352869903ce031c3a1874510c6214c3b187e1265a4d340839355011e13c4015803501ca0c446ca933f02ad34866d1835f1a414d563a288530fc202d49aa93370e86218c3f584ab01061bc46fb8db5178a153c27285f9074637e427a8dfb17e2132c6f55355887237da9a6d1bb1b371bd42e180b50de236445e285b51b354cb6242843308724d1c6fb47e78fce36a40f48d7d01c602d404180650a36378421c8d1f241f4bf49824d1f8fbe1f8443188530fd61d1427280c709f20c2c42ccd2906be36ea3f3c4ab064a020c03281e70fce379406387410e862184431872b0ec64cb4152885902b2483c03b485981ba02d40c5800700ca1be435286991a3e055c1c5815d00ee074c01f8858a65b1d1442987e10e82218439592e3895601949a647e783ce020c03293570fce4d54063830f0ab2153c6a881631b611f9e28d81e701c6035c255808300ca1bc49ac80c7061a0c3c9968da308720d7c16084851a420b1c3f384f925c6487a9acc0650e861d1443188530ec61f849a88484a6af146c0f380b50106019437a86f70b864d54063830d061e4cb46d18d7f06be16d42898d2109f2323a9aac51b01c61d0c3a2886310a61d8c3f0935125fa4cda9a9c0dd0d4a1a6468f815702d20e2a68fc1e701c6035c04186f10066042c08b82c50336065c1d18d1ea6a3079c05a8083002a10e40cd83a326594d3e063923702954d3603b8009090949a60c586f103ba49a46c3934b870a100a9a4c10126894d1e04784f0a68b01c418980e4a68737141af8d30a68312d42974dc38642370a994c3130cf9374614782931ba14c8e06880e30685481e190867c978b37140468bc51b6a0a2c46b4de786120c3c6d24da1a646121a1afc311240d02d605a8d7d016a4d041af81e9010603d41868065018e1d043a2886110a61fd43f0919b1b4237ca6a7cd4f09e1368603284ab011e168c2ce84850a5e10cc27984ee86bf02d41af8d7d8266379a1afd341011e35f4071830309da13c427984331b422ddc994835e9b4335f46d08311016a486e90d8db49b4302d46e24d7d816a03d46be80b5079e37949a081e901060194063874110c21cd46d0521f807602726d0c08f01061bc46e282c1058a0b1c01b823309de3684279921f007e027469853418b1202d46fb533f82c20e2a99ec1611bb14cee0688346a6730a3c6ec84131b994c16032843926094cde03293058956121a981c0c70e8a214c3f0848725fb17dc33c52a181e603a469240b5816a0c8418b830301c603542c491e9233613b427884f308664ca46d6828f1b9547a66e68193851e36ba05ac67d032602d48f4858903d2020c00386f50de2147428d8ded1bc24a8420192ff01ea0da408885590b3a49e460383050b86485c6e651e98b1219f437880d70a3647a46df40b5a6624bf418693370b1207a40c9808300ca4bfc08880f5018e1d043a1874510c2218c42987f50ec61e343f081950cfa03d406b80dd01a214746f684ab260602d415652fd8b124c1497e808f0a3600ac278533780de064c97e830d266219f4041858901ea07a403280c70e8a214c3f0874310c61e343b1874110c21fd4395806f01ae034428e8ded09564c0c15680b5032a4c760028076a60701941138017045a121c9818dae816b06ac37b82c7263a02bc05a805b0a1d4c7669780970b3a)))) (q (q (ReplayFast.packedGroup 6 0x37437880d7000e06a401980e3050217dc1629317095603d403281ef1b8a021406387410e8a2184429872b0fc23682984c6f101c6035c00381a900660b1408583fd26124c460f58d60a6134c5c07a80651b8a4a8e042927f818e1d144298759246336d40328d61244b0db40a44d319b2247ec698520f8b3e329a900c5570aaa456a69ec0131af5138e00980070df21bc418b80f509c635c404592090352009c08c8d3d00264b1c6b892a300ca146c28e8de11bbe10e491244e3862e138c33e4d9d8dee022c044808f1a36144c5e28d7489c7138c00981ef0a3a037406b80f5062e001c03286f11b3a35cc042830d07fa06a40638d5b02161d144298759029249fc1b68dac89c7004c0f7851b01ae138c07a8317000e1bc49008dd71aea021418683fd035235740858559180a0f8493c5201a4022ddc0f780dd01ae03d418b800700ca1bc490783fd035200cc08582810bee4c146ca87e3061a20ec6a9875b2639483e9008b77002607bc07a83171ad60c346cb5201802607bc28d80d701ea0c5c00386f1241e36bc6eb8d75061e0214900520f83de035c18b80070de248c40d48033058a483c1869245861e368a907c0f5241d48c600981ef01ea0c5c6b3830f1b2d138e07a83170026001c37c86f109c635c404592090352009c08c8d3d00264b1c6b892a3034a019428d851d1bc248c46ef4d43811648240d48027023234f692280e489c70c5c07a867d03de147428d80dd01ae34f41868085062e0194063874510a61d642718d4324ff004c00380650de235cc1fe81a91ab600cc085814906d24af26a1c013000e01943788d971aea0ff40d48d5d02164c72271cd3d010a0c340f78065018e1d0c43187130a3a146c06b831724fe021400981a5000e01943788d731b5a37b40d4822d09c6042c08c8019007a350a93fc01303de146c06b80070de2365c6ba8daf24030ff40d48d5d02161ef61b687bc9a7b0c5c00980070df21bc407a920116ee35ac04592090352046469e9345248b040408381d89a7b004c6b583fd1aa61bc404580070352046469e803d034a019428d851d1bae3674918c4e3244b12ac2ac8077090a486e3ee872aa40346ec07a831701ae146c28e92011b3a375c0f7830f241f0c5c6cb4d9d8026001c3788d731b3a36f2900c013000e1bc46b38d9d1b45375e00980070de235d46df8d9da48a06a26cbd2fd1b2b0194043871f2609004e07a80129b271f443e7840c9a5b489c3ef4ce98af216f25fbc40717c11efe98993108227466c31640b587460db45c14013816a04cc08980b50f7e2ddc9678d7d03ce020c03280c70e86218c3c6876316ee004a3dfc113016a4802009c0b50316371493f801282271efc6e980b597ee001c37880b50646100c089920706f2375a089c7bf0226364c94e41139b96147494e40b597ee1efc05a808300ca1bc46968d9516ee481c969851b0a3a07a46748ded1bbe36f406383a30e86304c43186670e06044a6cac1e917ee34b46c987bf1b2a349c6d44d95810601945fb8d2d0612031c3a188630f1a1d8c6ca83a3002536565fb8d2d1b2619f418e92249b2714741478dac9a5b1efc6e5851d1b863694693cdd10ced2fde5fb813303d22fdc6938b770f7e365a693c7bf24362fde6c9929d1b26481c0f484ab0f7e020c0328d27261a031c3a188630ec61e345fb801307460a3c6d44bf7810601943df930d018e1d0c43187630e82218439582a3016a2fdc6964d278f7e36546938de7060e36a2693cd951b26020c03280c7244a4cd418e8d9d1a4d36563df8dc91b6e4cd418e934c9b27365490787bf1b262ddc6ca81331b2f374c967808300ca031c3a188630ec61e346e28013074635f2009c0b50106066c0098331055936560f4851b1b262ddc07184ab0f7e02d400380650de24c242018369070a48c46ca8305267e32a41548c049b2b12ac0418065018e1d1442987e10eb236546cb931ea67f15646aa5231890236fc6a98439246215643af925709094c2628d80e30f7e020c032933f0a36364c5bb80e30f7e020c0328dbb1b6e0c24984520f83ce35f26c9c7bf243607a43df8d930546483c99cd23d06163692907c00701c61bc49aa83ff0a36365c99c8dae9b2f020c03280c70e8a214c3f0920e9b271bc407180d70f7e020c93482c504664d5c6cb83071b25365e07187bf1b2d4d5e071851b00ca031c3a288530fc24d5c33c85f7051e4c146d7535781c6365e6d2828b1b2d4d5628d80e30f7e4d346d49351851e37229a6c7bf010601946f39308a67f4c34984d309018d49a66db9225851e368a6cdc0c71bf21d0a3f3c5b5139d1efe9128d7d0f7e1f9c1898b7700e202d40c580070de2366c08380e524fe252a912c7bf26521f9a5e2c4f913411efe3f387bf244a2f140998dd78a3a375a5e2c7bf178a04ca6cac485002a10e40a88d5c978b1efc3f3800706261bc42018385242e1bd42e183cf24d22ddc05a808300ca2f146ca80c726420aa466293278b3e32a2990c6f1181e167c6024d958a361efc3f3800706261bc42018385079e485c93480650e8a214c3ac8d951aba044498ec559029536563a288530fc21f9c189920e978b1bd42e18d811aa616d42ac8ca28f7f07a498e8d7d0fce2ddc98e92cf010601940638d950fce001c3df81e703ca4c9c6ac47bfa63a35f43f38b77263a4b3c0418065018e) (q (ReplayFast.packedGroup 6 0x1c08a815f19e90456009933d0a3a492c00982a5032648d408a88630e861f7c063815f0b12147492580070dea1bc46828d0b074610e41598c0f02c616f2159c59f0a5504560af87eb0f1a1d8c2c4800719fa341466f822d07464b5c08a82b28027064c3f38d6301f2004c8dd47e7a3760a940c980130e261f9c499c0f91b151f9e1d186f50b861eb62c493208a5714ac242471381f2361a278c00701f233da152cdc5000e33fc0af8317000e33fc0828d6b1b7e01bc0c986f51b0203e400980e50b8616243f3419383260c341858da8832749146dd40138a3a492c91a80c70026064c15244e38b123762152c0d1034b0c5c1a341938dea170c00386f908564bbc003819302ca34120c9c007074605948b5932080271d1c41d88170e86218c3b18dbb1b7e35ac6de8d810b1216d42d3854f26a63702003c193054a001c378831f08060de41ff8b770df21bd427181a5086247ec9118013066a4b449334013854a064c0d28007063e1bc42018385002607b46aa41a589c6064c90b81a489c7064c27882a5854a064c099819307fa0c8c93181a587fa004c0f681e31a99004e0c9801309c6124c099401381ea064c27180070de20c7c201838506f20ffc5bb86f90dea1c4c0099209034a1c6610c8430834b1bc400980070326100c03a92172535004e0c98013034a34f46b58305055235b490b867d1ac6352c37a86f10a3a170c9728d728e27064c27180070de20c7c0328713011606a40858719018e02140438dd68e33064c00386f1063e100c1b480650e8a214c3ac81490326001c378831f08060de400992c28e27064c27184f1800e1bc418f840306f2004c6b744e383261a9434c84e309e20ff46cb86d78dae4864209838e89e303cc078819300264ba46b144e38326001c35286990de2138c18183ff080610141b484f101160ff490481a924c60e3c0d580330216104c16293391a6913c63788193000e0c0c1ff80131ace0c1c95c8d6c89c7064c15292490de2022c00381a9021600cc90481ab07fa064c03283ff0806498c162840506d234d404280c70e821d1443088530ee61d6410181491a990a9649981930026001c35286990de20c541ff840308264b041c741938026001c37881931ae2022c0d48035054a3784278851b1af90a960098193258e35c4378808b000e06a408580270066138c6cb8087054a36a45bb8d431afa0c840f68065018e01943a288530eb24c2c0a442a589c64d440c9c4e303260a945bb8d43092607bc26f91e5011e001c3788d3d0352365c08c80651b8a2c8c6a444938a36481a152c4e303260a9404780070de2124c0d48035261213c2249cd3d054b004c003851b268e00d48e987ac83271c4c69e83fd26221c4c0c98b771a7a1bc404580070352046408580350066138c6cb83fd262e0a9403287191bda35746a28dbf007a0214063807100ca1d043a2886110a61cac3ac8077029212741b484928e331c4c0c98b771a7a1bc404580070352046401a84e31b2e374c98b82a500ca021c38c80c6892709fc07184928e331d04430872b00e201946a48df3007a01dc14d849d1bf6184c24b419383de138c15287190326490238cc7131bca138c69e80870de2022c00381a90216365c1fe806524fd0a9638984e30e322ddc69e83fd1b2e4c4498b82a49647021401e8b229a4f101c10142a59a7a1bc404580070352042c1fe80651a4e021c063874510a61d646b082a50295349e0328dbf1aba02142ac934e8e331c4c6f28d3d1b42021c6fb47138e32481c27187190e26349c04580070de206a401380351ba236946d6849b0c160a6c6d94dd189c61c643898d270116001c37881a9004e00d414784e31b96374424d4d278026349c6b34d318b0e16048ad47138e32481c38c8d3103de138c6cb867d063a1c4c8f44d97800e03c4079924325411c4e21c80871bce1bc404580070352042c1fe8065018e1d0c3a2886310a61c4c3ac92691b2e4c746a84d978de2022c00381a90232042c032822d003200f41478d3e9a631c6490384e31267004c3d6471989c6001c03286f101ae0374071851d01ea07bc38c83fd035200cc08582c51a8624cc6e58ded1ab6021c063874510a61d641478149261636b2499c4e30de2038c06b80070e3206a401982c51a8604640f780dd1a620a042fb89329a874c349698db69a63138c8f484e31bce07bc07a80e31b2d1c6600981ef01ea14740718d6d1aea35cc1848d9689c7138c6be84e3000e1c6469883131a8634f2698c4e31bca1c640038d3d1a860c440f786f10116001c0d4810b07fa01946e29231010a1d6c41d87471a62031a6d0c6f10116001c0d4810b07fa07bc6b082a51b6a0db493c8d3181e203a46984d438df21bc46a14d359aa634d46c0471981c6037406b84e3000e019437880f51b4207bc91b8b77262e34f41fe81a90066042c08c8281250a137c8cd92891ab6021406392bd0e8a0da438c528596ee4c5c0f780f500ca147c3098dc5010a031c3a088610e5603d40328d491bf600f425e8076a46f36840f784e31bca03d407180d7000e01943788d3d07fa06a4019810b058a48dc26f919b251236b46ad808506da1c6a91bc065254648da912d2251b6948de07180d700ca375c6d18d53010e0db40639237250924ce25580f501c6035c0328d951bae3514042803d126536862718d3d2612) (ReplayFast.packedGroup 6 0x34c628e8dc2833307a45bb9235018e1d0c431878d0e8221843fa86f90dea10ac0cc810506262ddc91a80710dee19f41a180d7058e0bfc027807d25c20e5424e81d3257a02c411384f30eaa36042da852e833301c41ca9272816b001c05a8cfe8027004c0cc8d2b9ade001c0bb8cf490cb02348ac4013802606646b88d671bce35b46b180f71aea021c0f08069018e1d044308773080e358c07b92de833306644328dd51a4b001c0bb8d0490cb06640098de110ca36a25c5c31d0d0121ce036805300f921966c381dd0106372407b8069060e031c3a3883b102e1d0443088110b12339c2da85a70d821c14439887510ca1bcc0d884f70b3106660cc8d25171521661eb88589a4b377400391f2971706645c58df69a331dcc1014b8b802606646e9801303321bd437c842d0b862e2c6c84703811a1be437b86f124420b020ccc0070e060664156cd251a19066600981990e06346415686f1063a023416282331a511c0e0cc86f1063a0234162823300261c0c6d78dcd0512367a381c0130332023418e86f1058a08cc37a86f9085a348c69485c30e062e2c6bf47038dea1be421686a50d3234ac1c987029a570a240b28d989a53001c9408cfc9a471bd43788d830b12170c2da8c4507ae303a0ccc013000e06646868d231a4b05dc6ec4d239b7e0e8c6e686f90dea10b46c584071a431bc49878be09a3f1be437a81770851346600382ad1a012fde0b2839294631be437b82fd03aa28c41d18bf70b121bc45f08abf080e0b2c68e4bf78de2360c69281af0b12291a518cdb71a4636040d784070b12295246bc0070de233fc6808cf722d60e8c5fb41998026235c0cc8a3102ee369a518c1991b460e8c0098da50df21bd4378842d1afe101c2c48be08333004c46b8199055b16240bb86f90d4a1a6437a838b08521efa0ccc01311ae379c37c86f5085a28c407e806903ce020c5d883a3045a09443a188630ec61e3415682c724aa34640d58199032a044497f4251818e03ec1284d1981fa1be45e2d25324a92ec637a85c31b6e36045c5c4070b1216d46224a318dea1be4009842d0dee144c0ea86f90dee0bf437a86f10b8628c41d18589148e2fe46078be1157e025c1008d1c94631bd42e18db71a46360427c84070b6a30ba46bcde703ce020c0038cfd19fe340403480fb074608b4063874310c61d8c3c682ad058e0b2c1648ced19f2022402c80b5246603fc67780af021e06ac0ca40b58746235a009c013258a02d45188d7c969705dc6ea40b5946202d46fb4b238986150a05ac6a50d322c8c1c98a31002602d40fe4b23802607cc51880cd01be1be437a811502ca29062158346946348bc00949338af2171246bc6f50b86001c378916b19ee16d460748598de22e2c5c184e116fd1eb61d187ac8e0716243df40138e0635ec3818d7d0e06004c1af82a30d4a1a6442c8481022a235c1c98df70dee144c5208db506da24ca4a1c4c900f924ce9a18d3309f22eca46bc013011a1bc41888a31058921660f380830e06004c42c8df7011a0c4437882c1058e0b1492582270546020c6b0934311ae37cc0888b2290b31a6492586f10026023418882c5006600a416082c706be2d2c352894312651c0e3788013011a0c44162835f000e1a9434c86f70a264a4428e87031ae635c46ba8cf51ace346c51884f90726352c1b6855917611c0e00992910a3a1bdc1af85130de2023418882c50546001c3818d051bc221646ef8a3109f216246ac855919051c0e04187030026023418886f105820b1c162835f1696492c4998a31178a36bc6ae8ded1a5e0c3c1b6811119c315640779278978b1a6435283932376034437b835f0a261bc40468311058a00a401082a30df21a8452085890f7e19e403e8629178a4b84267836d03ae34ec6d58d210366140c5364bc5977a15642a8859f1bde15e45e44b238872011427c80ef013a006497c873894831bdc28986f125fe346427c8bf907c22eca499c00712663432518c03300521a9434c894382ca0e2c0ab4933800e33f467c8ced061e011427c80ef123b45bc04e401380261c0e0f481ef1ae114ae1b68db4816b16243df84211bb9004e05a8d7d016a37dc29580b51af6004c38147bd94620f64520470387461a9434c83930566162448e452b9b8a02d6352869900260e4c00386f7062e02d43888d711aea33d46b38d6b1a9601b4082836d0e06147407280890a563672381cd671a960db4388866719c21bc46b9855917022ef4152c703074234c205ac013054a1ef403984810a3a0c5c352869907261bdc05a810501ca022428989331bc234ac5e28d2892671bc41d1890d129625644a192ff09c20db46d747bd862e1a9434c8393032648d492587bd1bc236a46ef8d59087215642c48bbd1baa09cc2458d1f22e61c4a3dec6f107461ef448e92ff0b1236bc6f6836d0ab22e0248ec7bf04464c823dec6f50b864c8497f8589022236bc6f689330f7902d635286990726001c3788cfd19e634148b580b4854b0c5c35286990726001c37b8cff1b7636fc6d18d5300da04141b682a50a3a03940448937124614ae28984e112390a966a98dbd0ab216245de4013854a004c2958d7a8fcf361c37a85c30b6a3312295c11502be14aa159c6f50b12170c159452b9bee1bd42e185891afa0ace37883a3181e16d46c84115800e344a009d1bb0026))) (q (ReplayFast.packedGroup 6 0x379c04383e303d609443a0874510c2214c3fa87590f1a06ac295810d1a7e351c2d8852f01ee34da3c6c1eb07fa083c04586f1034e3394085836d029615446d8465587fa083c04586f1241206a40d5810b0a55094604382508a5707ac3a0874510c2214c3b9875902920db46d28d7f24ee349a1f1c3fd1a9a35540f080f7080e031c3a088610ee608242d98d5e855b021c6f383fd041e022c00386f119fa34049368cf319ee0db40f58407018e1d043a2886110a61dcc3ac819319de046491f81a6832704340a440b5816a01c400983fd01161a9434c86f1032607c40d48033257a0e342108654832702d400981931baa001c6828071020a0c4c15692bd006635f48e980e1240d064e05a831316ee01c400983fd0df21a9434c86f50dee064c215838d18b249cc1b5c2ff02020d1a0c9c013016a01c41b592bd0066474c1fe8193019a05f40ed80e10de2022c0d386f50b860f8c6c58d5d1bea16cc2a88bbf07c2301a1f1c1ab06262ddc1fe9329259e35840338347080a364404380f924190dae05a8313032604141564193816a004c0038d0d0326344a156c395068d064e0038cf703c2021c1898b7700e2022c3788d310fce0f8c2fb86810502038401981a8816b004c04586f1016a07c40d4803303261bc44ab4193802602d41fe86a50d320e4c0038193055a07c4904810723f6062c1f283fd06d608642a6878d0dee144c2958df68f1b1bc404581a90216009c0c583e507fa1bdc18b80e50a2614740f787131b7e35746978ded010a3382389c8590f7d15363f08d5686df001c681436b884205dc3df80070dee33f46868cf306da1384289878c816b004c05a8de1000e341404586f90de20dac1af8311058a00cc0d381d902e237521b5c0071a0a24d4036810500fa12740438d8703164b1c0ef8da907fa083c352869907260f940c98dbb0cce1c4c06387410e8a218442987f50eb237540ef80071a0a339c0b8817d1a82378c08685bb0292052c297836b06de15346f4477f91ae1efa05ac013016a041404586f90de21dfc1af8311058a00cc0d381d925c20d1a3bfc013016a1dfc6f286f90dea2afc2158a31016a0414520493580a224d2518c10507fa1be437b834905fe4a545184a4181161bc41a38a4101be4ab249ac08b0df21bc449a452b8f7e3584270852b0f192afe05a817107fa28c66fb8d6103d635248e8810d1461290637c83470692037c17581d9241128c610780871ac2031c3a288530eb2489246bc4e11aae1f843c6477f862e004c05a81050df21bd43bf8a4090b313843c647e186da369a3c6c85917211dfe94680b489c7094c8aa420f80ce01a46a840b587fa022c0038cfd1a1a33dc679830f03c20db4689808700d2001c378831709e2031c3a288530efe02d413a8227045a0b1467f40b5862e4bf2009c013016a35d46bd8d311ae610e41078d2b16ee48d46b88d6303c234c46b9806b1ad60c346b680f7018e1d1442987590fc21d044308773080e0c840038cf500e21a9434c878d0462138c13f8281071a17dc1048167090e122c2ae8d768f1b35b41908d650cf20a5c3068d7889c734c46b9806b0642001c67a8071046209fc0b8816506d24aaa107c0b51aea004c5bb8d7b1a6235cc21c83211ae235ac186800719ea48d43f38d790952083c6b181771add083e03581e101f24c0a05ac20f1baa083c69280b4855b2d2c682420f816a083c156817702be1a9434c838d09c61efa156c0b5041e0ab468f42b3898e188a107c2b307460ab40098b77000e1be437b86f11a0204543c687eb17c20cbc55f8d0305f208c410747eb800e45aa3c6c0130df21bd42148b77000e340437c86f70de2083c1188cf905f20b248b58abe841f001c6988d0b064201c4378827f06fa33cc8b5820e855b02d400982ad23e2041c18987eb068d0ab605a8007055a004c05a82b311ae1e324a6c1f301c9235e351817902d615123c6c3a31a62001c685878d087234c40038d0b0fce3444254806b07460c34083831316ee48d435086f70de21fac19f92b7058e33e42f7822b0eaa1e3c42987e1090e45ac31a8c108fd7001c2108d028fcf0c4c30686788f1b001c37b86f119da144c27c916b17f10ace00980b5000e2ddc67f81771b7102d61598de100262ddc91a80b51afa361c0ee8dc901ee2ddc6a18d311bbe01ac06387471076205c3a188630fd610e46dd8ce70dea1bc42e185890b6a1f9c2728c0f0b4e199c27b83a524010ace37a86f9016a10b40098b77056637346c58dbf080e0e8c690476384620992159c013016a1bd437c842d16ee1d8c1598bb08ec7004c6988321016a1bd437c842d11ae079c5bb8d43246a481c0688a3117622534691804f04a21d0c3a2886310a61d8c3c687e125ae19e45bb8d31129a01c42fb860d1a66127403e4d33890e1a0c6f848d796ee235a3d6c0f901de34721f1c00719fe13c46858d11061a01ac21c84a9249d02d60098b77246a07a405a8de10b1235f40038d051b0e2ddc69887131bbe0f8c2da806b018e1d1c41d88170b4e15642a78d5902ce378a05ac01316ee02d46df83a31b161bd437885c30b6a066660785a3180d02d600980b516ee0acc6e240b580260c4c5bb80b5020a0d1c5bb8d331a6225343d681989a674cb42c483e28f5b1bd42e18b7701f21eb46c0494d8dea170c378806b1b7a36241d185b51299) (q (ReplayFast.packedGroup 6 0x208e42d882a8f5f216c3d7478790b61e1a40ec85b1045200643488508f2f21a43cb401990a600623f4c85310011d4642987508fa321843f447cf8fa21f3a3ddc7d10f751ea63e887a88f3f1f443cf478b8fa21e2a3b8c7d10ee1203e40e880e8fe720743f9476f903a1dba417c845106920b6422882c904b2114412481190ea2042414c875105d206e43a88288f871f0c40d48078f86201a3fec7c30ff91f6e3e187da8e2f20ec38b48179076205a401c83b10051de641d87788fab218c3ea46f390e21bca433c86f0de5214643386f2909f21b4379484990d61bca34bc8510d2d204e42786969023212434b45999022166238bc8130b31006638b801892af0e8c0f3830d07d524d603892bc91af1acc95948598d92472a40cc08d23491fc604691a28fc301848ba40b7811202da059c089016509fe038827e89d7023c27544ef811e13ba143c071050d0a0e0388282850301c4140428580e20a12162c08d05890af604682bc857f023415f42c1811a0b02161c08d05850eee37883ba892b01cc24a415780de055a058c089016102be04480ae80fb01b403e43c18de20f021dec6f107790ee637883b88f83022c89e41a38116068a0d0c08b0341069e04581a6892f01cc24b449980e61262063c4df018d1efe003927a8f5b111c8c1479b80a645da3c6c0071a1d1dfe0038d0c8ec3001c685475b800e341a3acc0071a011d3e0038cfe8e97001c67e4747800e33e23a2c00719ed1d0e0038cf28e83001c6764737800e33d2389c0071a091c460038d108daf1cb4431874f025d195633887008a9b1e9c295c8450f35126e21287010ce20992231c67505f111461e4914a885f033c33f44278cea143a1f1c5eb08fd0d7e0d781b3207605b47bf42b380e6126a128c8190f81083e21786fd084d031e00986a50d32031c1fe86d6818f031c00983150de2100c070867d23c106a62cf8aea818f004c90b83cf0df21a9434c86f503520e3c10780c706be07540ad929702ce1bac12885891add09465138a8b0d66194456040c7841e004c34c86a503520e3c12880c7242e1c4437c81d502b64a5c2c48a8884a3041400986990d4a0e3c8f192170df22f1400981fb062a041404480e5009e485c37c86a50d421a8c175815b00fa090c0e98153007202c4246846308a1031e37c8013242e075410786990d4a06a41c786f50dee031c6b18d1b0a26170c2da84f904a229ba063c013242e083c34c86a503520e3c06386f903aa162444f825182b64a5a063c013242e07a410781050d321a940d4838f03f6478c18a808701ca09446bf8d811a3a01a4185858923c214743d68d89018e13e421c874b09ca0a963e187f084a307a42c480130d321a940d4838f03f60c548f1820f020a039437c921703aa021c3788db923c214743d6924b02b64a5c52382a92421083e1b781a980261bc418a8413145a0ffa05ac8610ec1004e1078dd90026083c6ea401380260ff4107825103e21a9434c838d016a1bc404581a9004e00cc13f83211bb902d6009818b0d4a1a641fe820f071a0f9437a80b50df210a412881f123f61bdc2a685130e25094600980b5041e0dbc0c586a50d320ff41c683e50dea1be421482a51baa1dfc1288b771a85094600980b5041e0dbc152893500da062c352869907fa0e341f286f50df210a404586f70de21dfc5bb82b323a6069c06f80cd04fe08c417c80b303b205cc1f182511b090ace49a806d07fa1a8434c8033023209fc1418183019e0c8403e84d105650a96009893500da083c1fe86f70a56033403e8655252a0a940c146558dee144a295c013126a01b410783fd01161be437b86f1241206a408c81d9030603f403e82a5899a143a107c0b50026001c10781771a1a341404381f1241207140d591fb07fa001c6808cf3250633b4677830900ce07ac02182a501321cdc431874324e90a9600382c705964abc67f420f816a004c0c58007041e2ddc6a182a5258e34146f08d871b92019c0ef8171010e03dc6a0810d02fa14ac6f142a58dea1be405a842d00260ff400382a51a1a37346c58d5d080e05f46fa85c10aa216cc61d42a5816a083c5bb8d430dea1be42168013054a05c40be83e300ce07ac3a080df04a234dc6c6810d0aa21d1a128c6f50b8207ac3a280f7080e019c043808b0de2094432a81a68e8b1bc46e785510b6630ec1eb8c0684a3019c0388033021609fc1b4825102911d0600980b516ee350c1f181eb00ce022c37881a902161d043a28747829609463ad883b0e8e09423a2c5511b191d060099209035602d45bb8d4307c607ac03380870e8203dc203920c8e83004c378808b0352042c0198087016a2ddc6a183fd1ba601c41908d3104fe372c1b4933f01f249e21f1c087016a2ddc6a1801307fa0f8c0358d5b1a623582152c08707fa001c680926d19e633dc03381eb080e0a94677810d018e1d043a2886110a61dcc3ac82090292052c1b4859b0f7d19560d5920c854b001c67f8d0119be1be437b86f1252a33b417e82cb257e2b2455e86670549083e003820f251a3412295c551269d0ab607b808724ea16ec90a8740841f001c351820f25163432107c01307fa02d46f3820f010e0ab40be83e303d614ac06680e70caa031a295c013016a0ff4352869907261bd437c842d0f7e062c1f282ad02e205f449a806d09c201f424e83fd041e) (ReplayFast.packedGroup 6 0x401c16590089fef0f2c044808b043207527a6c3cb0112023404582f70842075276fcedf1e9a47ac4854edf9e9a24ec06a802f01163fdc13f8edf0496242a7fbc2c71f3b007401782609e9b24ec46c83e11fed3b7e802836d1f3935a66b4836d1e9a3e6c0db8ede9fef0f24044808d12164a3c122825305fe19cc5004f5581a600b40ab46038c061ab26b4c08901163fdc7aa81b71dd533e6046808b075a35a467c5241854e0eb4335923f905e1ee2421c843109d3fe642788250bb53d5e044808d01163bb47fc81b71ead48ee417866aa46f0f8449b523585fa48c606a92309e07172c781523181920d1a912c01d005e099a90dcd7f0cd53d9e0c889dc9e07190c2ee4ef38112022c7818ef28e4f1af43934f03a4363d9c0d98f029de73bcc7fe4f5b8f523d6a393c373109a1c9c42f5221869e46ba3d1c0770f4620d290fc0d501920d0a90ec725109d3d6e42f86d49de73d6c0db8ef2a43706b40d78ed09e0f06cc7835219863208e414052178626482290ac05b0165484e15391d924e20e9a908c23f04821ab2906c085060a1d22904c231050134ae21f8d2aa403041c210833ea3f7044475951f5810e48a28f9c29b217141862d885b520c147c60fc83b5034147a635f8704a3cb07d407251e3896a43fa8f0c51d093147761888342a3a308cc15e51cb9e6e010c7c551bb8c86178c8d2d1530da9468e2e585e0a33b13e427a8ed2a3330ccc8b251839ae219aa8bbc68522eb1c9442e4d479a8e12128b7c8070e6545ae01d84f9013545662c484e4a27b012c09750d5811a0c6c072503b863e09fa7bfc12523993ace033934e9bf701846fbc5eb04cd37d603080389be317546f7c6cd0d5937b62f986710ce602da157c30504560b241574de981c60344140802100f9379e0fb811f02ad371628c8dc49bcb077c91d814e9bc719ac1a4c3cf05460ee21a0c349019e0d026f0d1a70f91377e15390d49bbb0fb41aa83b89bb302b40ec4dd78ca2191c5bc46dd87361b742bd91968dbb088c38486dd0b8137562e485dc9ba718046e8c81b103d373e38487009b9b04640d049d788de152a4ddc9d70b4626ea6e5c6a70bd9372618d84009b8b111c24a4dc38bb6370640e88329b7f1acc4274dbd8dce1a6c2f74dbb869a1ea41b04db983fe17026dbc8571b5936d61eb83aa9b6747646d8c8290cd936be239854a9b5b1adc6d5c6510da936a61a683d906e53696427882f0cdd368e10e842a9b431adc4264d9f86360ffa6cec7d50fed366642b884c9b2f05042a44d918ba6174401c4d6d8b2a35b26c6c69b0be5362e04380850cd9362635d884d1b0f4b642054d85827a15126c1c33305a936061e287009aff20bc4274d7999c61b4a6bbc34f075935ce11982be9acf021c0428d669ae34b244194d6f99c621326b6c083010208040e04d678b9619ba6b2c31b076a4ac26b1c08901fe03926b0c01f04c1357e21f84bf2321204e300882d1025357610187750131356e02d80b09ab301741334d5783d207bc0f68fa29aab49843ef4d499a923a420a8c0670ab2491c8c781509aa7010c03380eb1aa2064c39ac2550e6935460db80989a9b0c2420383ea9a971d2412883ea89fb03b427e8047013935261848ea69a8f486c03b412d809204b26a2c04f016135060fb811f034134fe33a85149a7b0344067867c9a7702643ba82049a6f041469ac05522e934ce0f5836d0291186e07780470a060272268c05309a201f230ac6150c361ab2225c44b08921ab2697d1f5029104b6125812c9a27041c6894d2b89821252693c06f03f60392692c41d0e01348e01d84b50a0601dc690c7a30135347e12a92129a1f0ffc20083c71a1d34762c688489a3713440c1494d80de2532689c419068d34462008d0f86aa4652686c4131a170c541a343f187e20392683c5bb0a5d341621a8484822f045c0ab4775a4c21dd205ac0b5032d340e1a783a69a03140c04d4cff836604ba67ec36123861f1c20442f5819e03341ff42f385ea0bcc3804cf9a4e2476267bc43f232133d601b847e99e71f54279845c99df04bc676c14b04aa1d32673c55902a13396914921299c30c8c33f4a319462081266fc43f056531660148260985317dc1594195873e06525e2c1ab025d2ec640887a0969710d424342fb8a3a039217bc2fb0dfe0bda55fc32307fd2af63fa852e9483080c518c8750eed250e0218942945b17ac13149438132247639c88758ea204ba438c6f310df1f3c2054445888a110c356486d83d248a2435c32308010e461b083710f561e821c4c3890d3e0e423c8c791260e0faa434c0832439218e040891c8a6f1af48ee45358a6a14da307c0730c1d1d56042875490c303d49a047b581021ed242dc62f2331214e378919c90a344dc614419383be064a422c073128520ee0ef932e906b020490f482b89763aca03bc06500ed177e35885de8bc31ac42f041958106065204ec08101390abe04282ae832f020c0cb419b8106066a243c06b090d0266040809889cf021c273448580d61212245c06b09151226035848884eb01a413a415180ce05420a5c06702950536033814c829f019c0a7414980ce0522272c08709c9026e040809a813f020404f43658d660d921b1c6b306c50d9e359836686c31acc1b046d58d5e1b5236cc6af0db1178e35885e28bb71ac42ed45dd8d621772404c85b1011))))) (q (q (q (ReplayFast.packedGroup 6 0xf7236ec6b311dd0f761ee841f081e26f47b186dd0b3e27aa1eec27301ae035433d83dd005e09fc069840307c2430a7b1c709111a1bac2b88660883f264c06a83dd01260f2420780d7011202347b1865f0ce619ec17e82ff064a091406a802f04fe107c503893b04e642ea20fc41f0daa215c42e91c31262235c46f913312093d8e4c980d5081e035c33d91129eb320744204f0d8c76281a4c9c6511e1a18bc20786530c76281c4c9857d23013c361ee840f01ae03540698f0d0d92100c328893b07c219f487c4f0d8ca2103c317888d0126191c3298a01133619cc2e792f49dc71b24446c7090dd10f76486888d07ba49dc4ae4edf82560d9267cc709129f15d437548958112022c10c81d08127024c44a895d121a1af46d5888d0d5e338a26cc47309b1223667c894f1ad222342c8894a99f316344a54947a1a63cdc16590e0912b024c1eec3dd0b0b16144a343dd8ada103c3848f5501aa034c8c086eb0d3a100c111820f030e34dc2a14093881e0f7444a870b012615b437580d701aa034c364868108060f8487c4093912a0f7404989e111b235a445983530322164493c8a0a935319642f64929849e178a44ac585135e16744da488989f213d477145858b46167c4e7442581aa0f7e017827e87bb0f7c49183dd12510f7e20789231ad2222c0c883df1175024e20784251fee024c445892303220f7e046808b203a0a9c49b40939eaa103c21280931fee1af41ef85851112273c47b808f01122254834851508a611dc76f89d4912b1abc37988010f52215c95a884d0256156c111818291131abc06a802f011616440c883531f421bcc3dd83a906da09fc8094585884a3d542078ff707be0d4c3578089003a022c2c2859103221bcc67c8ef11f421eec16683a920160db494c90128b0b024c4e782230dfe1bec7b143df913e222435e840f011e02342c2889507be22b22c2c6af011e02340458671114e22b432182a70daa407486888570b0a2002444c89f0d7a023c04488891352163c44a851508a611dc4538edf84b246ea4d4c3530d7a1abc37988010f52215c46b83631352213436a82450256229c2ad862f0a8a1a9c2f749c1844610c2490c3e11bbd0f7e15384e121a1024e044808b20f6109404983df0d5e227c2c686f30f52248445388891353096446b4921913e1634357880110ae1bcc3d488890d7a4ad4426812b0ab6158c6d7889287bf16a444583cb1351024e049892307bb166c49040939eaa103c21286bd0b2a1abc044807f011a022c4008857109a157c4e083530b2a0a9c909901d1f863c6c1ef83dd012647ea280cf651eb206bc7674425881e0354044802f0116232413f850111760d4c35e8f55011606447d0901306da1092443c85723864ad2280d07b110d103e939839b1dbe103c28088bb1fee221c35e8f0d11913ece1b188e18f52217c426450187923ecc21185011de623844458f4d0b22248a7a6c6b724d1238601788e08a0300bc80d850111c33d346ac88e08a031af481e86750a0249a4834c5970b222682280c6bd114e225445686431b56172c42b88210bb61404934503d8792022400e808d005e099c17f501b9f66108c1e48ef38ce61c0224dceff1de60e8c24d4fb387923e76044808d05fa0bdc33992249ecf15ac2a14f57904a1e9a786c59124d13bbe1a6836291c30f24044808b03ad103e1cd8edf081e23844864e458112022c09e81d69ad30f2c044808b24c5238635e88e104960d347ab836093531abc46f892924a64ad43d486f30b1a248a451cf61035e3b1a3dbc6af07c22b0224dc089011635a477944258f6e0ea220fc6bd0d7224ba207cf5507363b7c7fb82c724e6103c2108177084a126c1538eef083e47aa24dc0d5005e09fc046808b2022406c1478e44884b3fdc1118424883f24dc45686bd083e0074017849b1352165c9344425883e109420a842101aa00bc13f8f0d1f3a3d9c4514f9d8d5e24a446f8595049623be8c288d691470b1c00e802f04c202240468fb312021c0433888ef012e3c44770836d1e39103e1cd8edf1fee103c7ce8f6724ce228c0c889cf1246165493b48a3811a222c45186bd066249a42dc903c9ecf0a9c7b3500790ae470c46b4f9d858e00740178f9d24ce3bbc13091ea9f3b035416380c9011202340458eed1f3a401c167834320353bbe044808b059a0b247774f0d858e0074017826101aa09fc044808d1116222412591eb1f660e8c78682cb2101103e1cd8edf1fee103c44588890d7a092c46b8f578f52217c6d5440fa46e10747aa839b1dbe49ec7ab82c7003a00bc130841d081e035413f8171124641a447b527b858e007401782610b22064493d91ea9203092c1278900a4f7092c93b88dea4f30a9c67c48ef849623ba93bc6bd24d31abc93447b78f6e4b246d552758b9617727abceff054e3d5a91bc70b058e3d8e06a80d301920d0c201842c9eaf03540698403246e3bca77fc08d1eae3bfc0d781b31ec53bfe7ab8089011a3b2c0d68efea4e70354069808f0806004a934cce31b55499e163921e9ecf3d9c4565263843a075283dc219027a0742837c4e10cd141a6046824b23d63ecc1d1906f1cca0a3c8404fb3a0f63ecc1b69068a4ab191c2ee52538112022c09581d69dbf25747aa8edf1fee22cc924c19113c149162c98848a487022404581d4a3d70224046808b1dd2) (q (ReplayFast.packedGroup 6 0x408c286502d80e601b43b08d24a047036401381a28a1b06b40d5807300da1d84065807100363bd480b9027205a02c42868d25051e408a93cc56f0b89480629488a09c6f10740958ced80de01b40bf41cb81b2032c013801b03964d0c0574c59851642124e5c01b18b1220e039806d083a3a5c4e58ced1cae220c2d4806d00e601bc71b81df021a052c91c877701b2009c07c8205035606b40d18e4c910701b4039806f1c6e107474b89cb19da395c0ef810d029648e43bb80f90a5208140d581b71c1603e4036807300de38dc0ef810d029646340388e750196018c00d80af24023a0416d85291d16220c18392d4a40303e4036807300de38dc0ef810d00e239d4042830b1d653abe0db80eb013533b6039806d19da05ec7584ced80da01cc037855b025603640138ced1c163abc72681a3038e0602757c06d00e601bc71b812b19da382c2ad810d01ba07940a58757244e480444b89ad0a96064493c819b1d5d4806036807300de38dc08681e502961d5c320922719da382c06e81ab025e065c0258ea924f216247574ced80da01cc0378e37021a480472681e519da33fa900c04300da01cc0378e37021a01c473a80db01b2009c0d191cd035604bc3a6875104aa1ce4699814b1d4202f40ef83b50132395c74082c70596480474549cb80da01cc0378e37139615447584cff808633fa98bc12f0ea21d924e5c56f13953ffe34e85449f1b010c0758ffe9c3b17b46acc6a70a91272e03680731d2e01bc71b85511d6205ec72b85b50b46272a20ecf8d1ab201cc036841d26723a5a20ecd59083a3872862c06f00da127c71a4f8d896a3e3220ec17508393e56167809c9f1b01cc6ac84ab21f610740ba8f8c9eeb173c2f64e1390ba1b623e1c5a70f861d7a6acc41d0a823dd46ac806f00da15bc0bd84ab1c224d7c7094f89a62e349695b8423884634927bacd59083a3e24039806d1c3e12f47ca86e500e23df424e8f750cc93e262a0841c9c430f1c0d14e1b8f520d9a6acc41d00e601b42a08e1b09563e224d8c6bb10991076038806d005210749a58e21218a26c49ac935b1d1a39dc24f8eab1ab20a24734535b894e26c6039806d00de3ac471b85b10aa24d3c4d850c5895612ec03990c5051e43aa9a7c16d0b7d4cfe36a91c506c545d68ba87b2883b1074710c0731c4212ac25d8f929c4301cc0368e211c3d107699f934b083a4ada99fd33f269701cc9a584ab269d4d6625584a726b14cfe99f8423256d4cfe99f870102da170495b935b0956129c037806d1cb238ec9afc5b526bb15644d8535b893a01cc9ad912907364c5a9adc07300de01b472b8eb10b7638dc2a889b0a6b301cc036885b1d754d5e12c836726ab3d5c2f15353897643aa9a8c28f21894d3e25d9106a69b0a24745534b80e601b474b84a71d354d0e1e281a0a3ff47fc3a7534181b6032c1a1533f81ba01c4036802b268e4cf6063877e91c3238495a5339893e3a52997c25311f14cb61e688caa5cb1a3c1b150c580e601c497290c4a25312ec25e91289eeb17ac1458f749c43129c71053298fc649348c69251001a052a98fc5cf0bdd4af695e8e78a63b199433185cf0be54c5e06d80cb0cca19cc1a153138b92176a6acc5eb1ab118ae8e183668c4f18ac34d8626a54717ac95153118bd60bac1324fff836e4c0a77acef51ffe06cc7824ef5836e06b477a4de586da0c3c6f2530f8cea02b428b51fb83ca47ea986c8572617470c1b0530984a6235a443c8870db14c1e12c85e2a607247404d488191023aca97fd2f51d2d4bf6039806d1d2e12a474e4e3d80e601bc0368e3d095238da97cc04100ee11743ea872c9c3b01cc70e84ab096a3e3270ec07300da387c24f8e1ca5eb12ac25a90faa5df1b2c1cb888c99fb0d3467e52e9866e10327d8c5531f6141c68388295214d4b96039807100da129c25d8e7497632ec41b0490f866e243a971c28905163a32970cdd525bf3d5c1b052d9886a116a96bc3cf07254b4e39687d508b54b46492827313d14b3e32e8266a58f037406d807300e21b24962c67d0c5536063788d80a587101495b52c188124afe3e7887ca57b0a247474dd9879a376295cc2911cc14ade06d80cb068d4ace147828b20fd4ab603980712557173c31452a3803600a413352a18e621f8c9714d4d83c2353294dc6a70d56090a94bc1250236074a948c2c5057e0d54946c3c507754a2e21a84a109094a26011802b006200dc89c8546a50b13d4272845b0fae1fb2941c51d092949fe3099208a4f70c7c9a5442f81a210ba93cc50b24cf11042755263821e06cc0cb5253847a09fa91bc3c70e01066e2c4819aa427113c35651eb861609d28c2c12302ad435607e807ca1a7213c4178668901b20bc40650d190521e826eec3c31bb91dae0388281005e03920e0c76b038141ee35c86d2a0d31c2c8c9503d8a9614e423f501d8ae2470280dc5cb0bb5402e22c86490bb53fde3218ff7104a177434686930daa47141b24ff78f4e21741b2868f0da93f0e0fa90d49f4304cc19186789353173c4d44f638df6145a6e1c5cb1b8619a24c9c5cd0cd124b61e68675015a0bf220fc3d908150f764c9841f07ba24bc7b1892d1f42375412988de9f43264c20f8709104220fc04983c9081e035406984031ecb10a419286849ec7024c38483c924e63bca1eec093083e1c241e492731de6) (ReplayFast.packedGroup 6 0xf5c94748e9805623a26b8c6370cda35c483d531186220d1a97ec8570da51db63b68366912300ac44852fb9ae219b2951c6b125454b8611c831905894b0e1398cf0a547172c6d252a18d6e35ba94cc55f1add4a1631892e09a7703ac69d48a18c622282286c0f70a194a0e07a92a0a4f710dc942527381e208120a8c1ed02a1365607a8d9490331aa440c4cff821e33fa7cac0451f29066e0f4819a9a0303bc6804d5180863542691c0ef1a451d561868754a48f01ac92347b580761ed2560c6af15813abe0218eaea4ab0c5c8b94cf9873633e28bec1fb24f535ee3188dd48327019c0c94845820a211241ac0e9106935d6383917c9ad7020c0438d75010a35ac99a8d7aa41b1bc40d38035240a03849a381f900251e3e303878ea1ab013c86a52018de249ca8f5c4410a9144a6348858aa18b033c06882bf006e13aa838c12b0a9141760958366a0ab08742e15051846209fa6bfc6b31afd0b568a782d4a08b1acc3794db186aa0e2a483c25324a923ee37d8d6691e723cc47588fb0a4623b247dc8fb120d359e2a1869d0dd523ee33a8331116d23ce47988fb0ad61bec2de48f391ea166c4794907920e359c45b80870102021416a8db10f29359e33988ff120e359c3238831207f20fc34250338c6a093c6ea502d86260a12811c033003e099a40cc3bb07820f1440c500184620a0a7dfc6a90c513e26355838e9eb3014c94c4f07822e0622782c22d23d521fe43f8f0720013be608385be9d1b1b342e7862290b73a3442d4eb7820a0d1a749d19505b2214a415ce8d10563aea746c4ab225138f6329865118fd38de2f18e319eb21a12716c1272399351607e8d449c4f08cc1324e0d8d5a1114703c5d70071374e21b84f509c93676201840107864652692c60b25051fc611c87f098b341c41478c588cf319e45068253143119e6125824f145519de33b80e30cf133c638288790f5e208c1b886930c0122862e48dd31ba91e3e34d86a10d4e08f4210c3130501107602d80ae8763116c6ce852e85e3020c08881e52405072e1a6915a805700ac21082f1095601bc03684a71c7500ae037806d08421e3c178802b095605ec713402b85e212ac20e842100de01b40158dff036e07fc0e5856f02560764900402b80da10840378cf10ade156c3a1878f05e2107424e8e07095238f429486e51f1227cc717802b076222840dc84a599c61b62015ce3d00da01bc0388e2b093a00ac00d847f0bd60a2471443b180da1084037849d0f1e15bc71e86e50e863e247178529015a0cc446541cb88420bc40e58453094a43120e5c78f0ade05ec037806d08420bc42558e271c6a01b4210806f00e238ac3c782f1083a38f429480f9254638a402482291a4a38bc1838e0d1bfe072c1d88e25079a06b44504e0d8a5210740db82cf265a4802692c6ff00de01b43a18d248a1b06dc28643b18762032c037806d00c6006c0e580b3015e389428581cf021e38e4713843903ba480a1d8c0db00de01b401480850102020c7168dff1c4a0b941d882bc9c0f12ac8624d5d81ba036c33e4d33838e02c2210c4210ade0bc4294935c978b0cdc1044a41805603749a349cb83b2068a441c2470f264832440c0eb1ab9108617884ab084121fe0db81ad1df1108617884a708411d763e492c90f65108620e812b00de01b40c0878f05e21074036849f1d562204210887f03da0434036806302921c6c3ab8081010e000c3208e0d1d6e142c3ae487f80da036c07d887e884301b43c7841d021a10840388e7701b20da41b68ea510d601b475e488180e201b473b80db060e21fe8b98e8c884301c40368e7700c6108420a8e8d1d4a0c1c07d836d03d61c6c1ca887e8f1f0bc420e806f00da006c014878f1c62043424f92fd1d2a07b42ac88811d0a220c02180491c0e4c44731488380da1e3c20e806f1c6204349a582f103da15644408e8511061d5c3208e3700da01bc718810d00e239c406c80cb025e06ac2b7822508320e24749836d123d2206036806f1c6201c4738830701f62202441c78f00da0bc420e806f1c6221d608684548f1f12ac178473d80de061222ac1ed0ab2052a178c07311060bc497a888300e60bc422a84bd2211115603982f1110601c4859801b00520a2c6fb908e85e30bc4441807308aa1cf49a9873d26a2220a3aec0cb00362f14058473d82f60bc2286c2cf0131115621092b687c7073c38042f191061074039850d2096290482283e326820bc481643e380e601c481c803d1e0a03a41f184550e72026416389cb051640ca22ac3e300e601bc7d4810d007a21d21f1c0731e0a01bc7d4810d00e240e401e80db01b2032c01381ab1dea06841cf845520a207ac187836d1a661d74145825120660fac202833f058e0b641f1903e88ab009c06c81a1073e036c0658073082647c481f92fb07c701c40399039045a0c2c0748081093a018c015801b048e1e3c3c980190e7a0a2c41a8293206613cc22a905d07c64152520c8830a1a01cc038828f20711436441807300e201bc2868a412046077c7df828f1f99408e441841d01e200f4039807100de14a410287770ea2408c1478feb1f7d408e039806f1f9a3fae086812e948338dc24e841d1106143425e84bb1fd604349618a409fd701cc036876100de3fa48118fea948303c401e81df1481408e3728f888a1b10740d58883096a))) (q (ReplayFast.packedGroup 6 0x4fbe4c985cd106615fc40442bb9bba0aec27693ef09dd365e986844f8d4e113a15dc4770ce229049e98ddd033a4d6407182bb268e11346cb4cd999b251c657b93b38b462bb266cc3c70d66137c9d9884f23b220bc8a091ad19b23114a35c66d28ce19a415183cf0d220ef40c5858a99b3137c35993b3109e20bc8ec9141078e3364a35947128cd336635986f30f521bc43868cd90e020d3433891eb86c613bc095844d23d551ae26f944325cb0f3ca334cd98d66213c41786f109be1c34380867109de113422092e519b237c45ea53b3878e1bc426f93b328e60ccca3b947128d61022a3bc333233651dca21c6cb06aa0f1ca21547789be0f3c1fa840926621f1c3e29373106245044c98caf28eb1b043825473988a168c61d547187b22f24a37c5a3177d51b62ba9448a8d71f1c3e2883128d34504a33c6690d1a1c129d9ca4109be1c343808671288213b427794290d6e038c068851b006e008c2268441066602cc1a293b10a924ecc796855b02560b349da54658afa45faa31c24b27ad4f2635e93c8a8870ee43f89442a8c31a9c355844d10a613bc33885f2a8bf0964a2ec64328b71adc98354598b2a164c53a5457888213ba993d3710b3a4c9a9b8d3711989515657e8cc904b2190c65486bb260d4dfe12c8cfca61714a456f444f88ee15243388a410d52174c2279431268e04640708d9703454c1e3d9915510ae1a4c9854ff79606335412c86431fee04ac983845326fd4c1e12c864323764c1c34792dea6ff152c2ad8cb126fe1aec3499154a8a7015c057530d869a11dc3388bd90bda0914317930ca8a3216c36c544f8b26163464a544d879e1c8aa25c5950b1a2a22a24c13d0a95511e2af856318d94ea62ce93a8a88b164c2c68c90a8870e646d85441a882163c2c68c9ea883331c2c98c96a87f04f42a4543d979e0f64626543b8a16152aa1cc6cd0bae1ab2a1bc5a30b3a32ca549d437198e164454954378b1a16545455435969e163c5b154338fe20ee2a11c6a70d3a508a6cbc08f1b2e00e4220851703921522a18d19507760c6c15f542fa85e28a42c88b62a85f16342ca8a26a85b2f442c68bcaa8571abc6b75429a85230bc2c78c44a85316342c98c2ca84f32642c78cc0a84b29542c68a56a767150c2a4855b025621349d98856a84709ec3164d798d5e35e2972c6af1092469c2a185490ab604ac97293c8a0e3469c40e836520e21782a10c4532349507e8a986d2a83b11648d2541b82563bba838c45320e150661aa83f50771505ea0b8a770b262a4aa0bc5970b2a327a66cc99319b150562b98544a827504c617859714ad504e2c9859514a138363668e0c883f080420f5411a8222d3c2cb8a28a823164c2ca8a22a81f2d442cb8a2aa81b018402e8548a8171acc6dd51ef932647bc8f454098de20d5436586aca80f469c9eb5359a6b20afaa02c69f0c51500e1ca8db0a8031acc40047238e461b529ffc35507814ff61ec8cfca34b469480d53dd864a4f729fdc25319f94fe610c81d8a6b3174c9ac53f18f524fc26ccc27f0c51212e1a6884b1b314fde2d18caca7eb093c8aa53f3a34e4fc63478360a7df038c01b82bea7db03fc05753eb84e641da688c1a31a220ef29f4d0d106c14f961aa8ddd07da1b2c1cb87f1071518f6241863d0ac24f9442653e7903621529f2c85d105a17fa953c5c90d724a9a9f1c34d0d8a20429d9d1c310624ecc1b153e19eae0d9a9efc355277f1b341c7513ba77e44ea91bc6f1246d4f760ff840ca7b70d2438253d984b24f5e1a68360a42711349094e1b9c361bca9eac84f105e264a6ddcdbb0de54f4e1e1835507da0eea9e8c02b122d4f3e02c80b090e3080443853cd87b221c29bec3d926f947168e286d2a79709141b053c98d6635ba6f8c6f106aa37c2986d30d0f6521be437887c9a23068c68853c7869a14cc8ad53c586aa0fdc1dc53c38b964f068c385dca77f0d3498650d38b96434a9dec6c90c594eee0689346a7734ad41b1834d170d4ede0c88a64a76b216c42653b38d2619ba9d8c08f2272150c2a28441027200e29d7d1c50db14eb60708400a75700d49a353a98b3e32926cbc4791b2d4e9e419881d20354e9635786b116f14e8e2b1856119614e860158998a73f4c742fa52998d764a629cec31105894e6e0198035058a038c9a3538981be03849c4539983f20ffa6bbc18b1aed4e5e0958362a72b0f3c1b853938e0e1c029c8c6c307b21c129c7c20d01c94e362e686b910964de29c5d1b11a0548863599220a3570f5c3d991ab1a0544a695a8da5a38a1eca406cda50d121a2c337880d0b1536968ec8da5235a44a2120c241046617ba9c4c2c5006e4d1a9c3d1b30e094e1623889a8a7070e349c0c1f7023e068a9bfd30d0db14df63d28eeea6f7190c342537990ae1b529bbc59d16d54dd6400884910ae469c97286d4a6e7195c2e79368a6e3168c6584f758cae3dd272ac6e51ca94dae32b92ef26d54dbe2e58906a6db35ec34282890c014dae13f8626a6d31b243115367a34e0d9a9b2c7a106c1216e31588569057216c41553638b4632ba9b0ceef1bc21032271c64b09c5478e8f18e9aa6bf008c1334f079e0e061a9adc33d06014d6611985f2a6a718b4312865b23214d4623885f2a697018428b534388f64d0612f85f2a5871b0c1ec92c2a66b07c4072532d90024a3e42b87b2a0f7) (q (ReplayFast.packedGroup 6 0x1ac48ec914129f2168c6d98c84a6ff38dc9bf9470a78f13ec661537f9c6e1ac42e593e9278e521c12c833326fe4b94358940b21a613845da53c7a8524f1a9f4ce37290a510c1e794fb28e653c49f793b304b20ccca7387050b021a3c9f49466a7df2a9c9f79474a9f751cca7885a315da1ac48cc5475a8ea2d62a78cb6315ee53e412c833329cd52162e586b128e652145538af715da2adc299939129e221e2a42c33326fe521412c94e7272251baa73c5cb10ee20843cb883123460b5ca738668a6ff2d8c5e494f726fd4f1e6228c3b166a2e5c36093c6a9f351d465154f787b22f22a7acc8f08b231c2a79c0a903b1353e0478d4ea9db0d3435894f120e314c48384e37a9da38daa03c259280d53c61a686c7101153be0c581d2a9db33e434e94e0a9d7167462353ef865e4b0271bc59d1c6e4fbaa74c3370c8e1a12a71c80129bb1f1c9544e37a9ca38dca6e45e188a6178271bd4e30b3a0ccc2cf91eb04b251b4a65845318ca191471b54e78122114c26f8510a9cb028c9d454e38b3a06a28d9d1b327ad538609e94df8aea1512a6ec59d2619536e2e5866a9eaf094c7ab54d98f3e209a16ac33305a93d5e9eb8f5724e9535e12c94d5a5be49d2a69d4c5081148ee42785cb247553466f08362a99f1734a66c6c504e61802a65c46f2709532628d9213268d0bee03982faa98f112c159463d8d7618f2a62c7250f9552f6342883f297a20f2a61c3310d09530626f84530a1d52fe32087dea97b20c48a084faa9770ccc42151818afa0e6c8c054b980b6075aa5bc3990dd952d63f894b386f20ee2a58c16d0dd537268ca8dc9077552be35f8c6aa95b0ccc34254ab903620f2a54c331066e2b2aa53c67721c55296190827ea9470d348d754a18b9e17c2a4fc1d303ae03fc0594def8b9e37baa4ec6f30f520d843478d6ea307460c36a447b8ce202a423d8516a9370cc41694cf18d8633c2a4cc34d0d7a0dc2a4bc089011e144a31ec5cd0c79525604580252901524e2da9062857751ac1dc40a38576028c23984772923521ca47c5250a522cfaa46c55f1681522e09c8548a913173433553778d7a35e2051d46d01454a862a186fb1b9547ae2cf859d16ad028e09e80a29b8f2d8c5a7914916e1028e051854b0ab60aeca43948326ee129635792a0882f1abc25240a3889e1c342278671078e04f410c854b0a9207640e986a70d56028c5ec85ed09a247ac6f3817f1b8e105c1dc51eb872a47aaa43cb63290b168c5ac54838b2616345a6548187760ef4046946aa8ff022c04683bca0a716d4829546b86b60d7401c5469842e076407e8180a8c3174c12151af8d6646ba8dac13d078e075ca1891b5004202caa01c5930b1a2eca9fcc33308114f2e35d86bd177d46b68ec91ad2291378e2ba839b0ddd13ee2e68de323d10aee9e584fb05764fbe2cf852519054f2e2ce84faa763195c37653978e1221629c2c13d0ae6152a9b5c13d27f10aee15d91a08d2b14c434a93caa61b167c61c44fba6e24c3427d847708e651fa9acc69d0a7a1b9a27dc4fb28da331a6f8caf70666328c3609443079e35c6960870489f72bdc35986b71be2311427d884f0de620bc3d4935917920d349cb8d70a6b3377415187f10cd64cc42e686cd198513ee15d8af7234237c4a1486b7191e13ec5e4813d1ae30d342a5855b109a215c27fd1c3264d13ee9e98ddd05461fc4998869d0d9a150c2a486771986156c0e48d7109fe13ec79f533187da500a993c24b06c14c369b882bb23421acc1e392e5109e47644179141235a51dc270915728ce19a415183cf0d220ef40c59148a5cb163ca3b4db389c2163c6d9884f23b20a8c417914125ca0ee2907c5310a8547be42b88310b0219b28f5d3d31bba0fb40e393590622083a6f8c3331b2f194466cd1770f652ef6314862515f714748c84a418ce24e12227c671246d0d969c883d925810aee52082bb06ca13bc01b80230aea4ec215dc2bb19b20f1c993859d15fe113c2928ae2889f137c3388477089e17b431787b310ae20c44c98afb0a5226a456c42bb99b2466c99386b309be0aec1b284ed0a364dcc2ce8bbd0b26213c4178993241d2ef62cf8c8286cb0f1c378867108ee113c38085ed0dbe150c2a585170392518215dd32719b20aec35984df1b2e213c379882f0e4a1ea42ce8db3177a19a427785c70d261134220854902560d9412282c90be218bc3424d979482164c2c68bbd09de51045d980370046113422086b7069a4ec42a4855b02563eca5dec3c7177a365c6e7c59f19552ef62cf8bbc85771acc26f82bb28860f3c1fa93311b9e213c8ec882f28d1373e2c6919b26e6137c8f7920e85770aec1aa83c70de2137c38687010ce213b427780e3006e113415f8df107720f3c8f7859d241d3366a38932719b20aec6e786b323b246b48a086f30f52213c41783c709be4c341a6936b23d54f2e9cb8548a6d70d343388477089e4f2c2f9530da8d62f226e7d32719b20aec520919b078e1acc37884df261a373c33884ed09de038c28d803700464dac9d8857128f60d3436193ef28ff323ca3ec52318e14fbe2c793ef193551ee5e4858f17694c36125930ca8f308dc130530da64e336415d930d198e2f2435b834d06c21ea442f87b3109a193c2ad8c71027a36ba986c58f261a51de2d18c84a61b4c9c66c82bb078e51bc227930d286d) (ReplayFast.packedGroup 6 0x1da41dd2830956463441d8015000a351aac1c08323f556063588800aaff163c424557d9b0e1b52abdc56f25cd5346a689542aaf30c0417f833b05894d6e050935aaaef02240478514aaeb054c1c75495878e022c04680d301aa343ca4a548381fa02caa1ad483286955ce2e8846d0bd955c6354869b071955be913872ca8871adca21488180860784440556d8c3a1ab2ab5c3cb043a0762ab4c6cd0c5117862c985e0aacf174c12e85ee84830904162556583e24732ab1c3592399558607084ed0025557e01c819d29014b5e96b8722aabb07d46e4538787ae4e1c46b555b854e0b4a6dccdb90815434603e81808e83434433543358eb20cd43a051ff869e47faaacc4770a2d23be2c988eeaaab11b429c8548a19f433c607858f17f5433e2c6859317f141f6045808d23293ca637e81d89e47023caaa4f0f9e1e433c79482cd21113c3e78782c9059e3c8a787cf0f059641f28ffc3d707511d1e3ac801323fe1d1a60ec701183a0752574c3cf15810cd6574833505961d3a680c0471a01555e0fc91cc9ac300cc6b05555888200e2aa9c4ef0ba211042f95551821a052a18dc31b058947fe13591fea3fb00dc01991cd23fa0384aa7d347002555362b7854aaa971a9c2f95549a86e551e655859f198d1e963d28360a8871b04a215545863e0a026d4c6c31b51550e1eb840aaa830674094816303a554fe0aa81fc973f1b34a9886ac971b2e345cf553d87ae2df2a9dc03d00ed547e414866aa567547c73192b320d954e6125829caa6f092c46b553582461ab2a98c3572a69542e03880db2a15547ea98951eaa6b0d6401c553386420a025cfcbeb07c22e7aa98c295051239c2a97ce9d2a5b438414790b8aa5744e401c81390a8954a60ec81d7041a4732a93c0ad0a255496355838aa62b0f5c98a5523a1ea437c203904caa430f5c1d3551fa1464acc7424b8d87b20f5c5c6551d8f5e21e208ec11b023a1ab2a8dc57d0dcd3fde35b8ff6aa33195c3648628a71f085c9c7551783ea0ffaa8ad50721460a4c742551387320e2a9c5c8d707ae4e2aa88c34f069a2e12a87d0070f6546ce8d99390a33f09cc8cf550d87ae47a2a85c06f01b20ffc1c455099666168c598550785220a6c7384b25962a0f8459255058a52149462e5503866e210aa80c33716790fc62b7854287df0fbc1f854ff8b4631baa7ec3331b721032a7dc55b0c8604f4a10854aa9f31aec4c154f5843653629aad35506c146a638591a8a9e331842c78c74a017172c80554ed9042094c2f1544988a65122983c259260d502e151940aa9cf1a742a154e5843616faa6cc6fb0b8950cea199473814651cc2df54858a7251d62348542a8e7086c051545d8e0e16f2a21c6bf197950ce2b780a2a817137c33753f5819e033420053f38cca188a9f4c21b0b894f0e2e58668a5cb146c6a752bf862a100294cc6bb0e4547261ec84088d2f45dc36c457f84b21ac4361940b27b20d343d4857f0d2d1c5e1278716a2a7536416b4ff78d821b0c5e34dc7a57e1c126b7c6c90e0e15dc8e44cdb8e0e15dc2e24b7188b21934494443d995a158466d40a3887a028c5b88df099b7532c63c4b71887a5392582c34d1fee4f222f0c6af2531138e1a48408887b10f427186ab06960d6c1ae83551ade17845b88cdb16062f4c12c83610f52217c35e89f113da44ec36a855b0c9215142a18dc718f5178627186ab236a4b942f085cb1ade138c1aa86b1160a2adc57b884b0a662bb2582c2590d6e454a2f0c43d1ade138c5b986ab160a0d545ea86c30bc146d62ad8d849fef156c8da85449b8f050423280389763163c64e45e184b2331c5d8857f0bc12ec62e586b11761138e6e38d6f09c610f466d80a31fed46b62c791aca36b04ac8d744e3a36a138c6e3520f8d4e14e45de4e078baa381a8dacd6f087a50dc663515d88a6483a6e3d3e9278635bc3588b5916c614cc2b08b45299650d48da818b22ba371a9f4cd6f16e24b969e18d6f154e2d6435d92e4a78735bc21e8b72a5bf04ac9f44dcf8b964f0a6b7c5b125be373c35b858d1add384e70985dc89c71adc27152df9b9e47ac35b92df15fa138e2e584e2a5bf47ac12c945d1b9d468e96f91a2a7df0ccc2dc840c8bc31ac412c8849103a469c1b3836102561a4c2f085489b9f16746e753e988a6152a6e7c43d1b9d4f962299384a787192c9fa53b3a5da14ba9d3c643274d384e4128e12a74f1ac440091d9278620fc41486850592536a9bfd3a729b538de71b86d8a6e308b4441c30511054b96127915290971af4425515ba7e621228a9c64320e31b4c71bd15324e935be3588d6e9be34fdc660443d9c6e028c21e8cc1087a38dc05193f6887b38dc21e9370902f4b5440b85a69b670d54a198db08e2f191c19b8e3124e910f62e586b11c6e36cc9f2843d0e2e168c5768bbf16b2321412c86c3069a163c424907122b52ec61a68bb08e2f172c3588b6315ee328c5e482590d820d341b087a70f42209440891a30a62114ca7a85710a8510f66d993e51c6e13cc21e93b31c6e36cc9f285cb0e2e2efc5ac834d04b20d843d38825120d1c5e71b8db327ca13cc2d1843d8b961ac40d58b6315ee328c5e482590d820d346f8871729da1fbc419866906c21e84272843d102137c635894ed109136ce71b83c727d24dfc1aa9443079e36cc9728e3726fe51cc71b8df09b67)))) (q (q (ReplayFast.packedGroup 6 0x49343b3848b090e498c2a784a31c2238ec2a08e34884b023c71c808909f237fa132ce5f0c5e099436480d701aa109496242658d92035c06a80c901120074046802f011618bc97793ff07321ba437d86fd0cfa0d1c17e826513fa3a0ab06c08d011639f2923c08d01160f141de4e7d87860ef2696d2471a5a066a4fec089011a0bdc32389fd11a60a9c4a94e5f8c8e2802701ce031cbe0b3c73e560b87463a82b04c0d701aa19f475a5607868e0bdab02c4e113c1580e06b80d50cf958062b889d6abff192c129885b0f6557f633885ec9ab311dc6ac8bd8abf7165c40055f98c921aeca0fd41f2035303e32595cc949329246078595148d29262c8858d149157de28b851308a6137c6e15425a84a16542c88c44abeb086409e8dd8a89f164c2cb8a489763513c5d88cc4a68319cc23e9340abe70bfcaf8c101016157be2e9825d17b1512ea258a910b223312af6c477261d57ae2ca8800abd3058c1c655e7a68a18920a6c10d02993d6e35e8f5b27ad57965b6824f154d578e129824b160157863498360abbf1f743ff47d38fa6117a8fcd1f90bb557763ee87d2abb703d46a3557d8d7a55f2aecc0fd09b54db6025936cabaf1b341c943ad869e0a9c1d6553984a6543a87bd0b91fb20db487b51838b9a18dc8c14b9d973a54e2aeac81b0f41072e2e581ca91970c9446555d3849e49d208ec11d00714ebe09592b50ab64ebaae7c6ad0c5a08f4ae755d185720efa67ac02119e9573e18f838104fd5736129945aab97173cae4c67108ee17b295ec6730bdd41d623b85429c1b54c470649e984e627a2735d075257a39aa83ad075051e0a2c8455075a0ea0a548554e79852e0a2473c55c780ca03cc18292d4ab8b00dc017802900420f1c15d53078d6e4c1a518c10d03be28c2a41c04f2905570eaa784410025549602f85429ff71af46d54f01aa4a3fec78045f58ce217d2a92c1b71e0143ce87985f9215d519e34e952497372f9c1f08b9a9edb08c41c2903a8e530c7416246878d0e20bc33494670d121ca2343c87b109e1a1c3824f6b9ed6424c870828921713dae7b58297051a428a7b5d07f052241b27aecf5d1da93d7e76c8f5f035e3db27aecf6b035e3d72780cf01035a3bc27fdc1b31ff533763288cdcab83092c1278b78ab7f56fc590824b157156fe129824f153151e6029947899bb191c31d8cdc8eeb03ac0db8eaf0eea082a1efc3df01c956f601f8076ab7700c423f55b98222052aadbc3cb03a956d690882bcab6708e43068280ab63042c0d1520b8612482a7d1c1e11f4556be9068736ab5b00ec03b55ab8d7a1aec5d143a986a60ea2ad4c08501063bb2ad3d0b306da43caad2c7db0e7d568e029826704c2568633985ecab3f1c1c2e2522b81f248aa829c5b120a52da62e78b68863308e418c827ea5d70414975559d8a32111c15952c1a3d20cdc960516d862e4cec8b6478f8f1e485c2f94d07894e341aacdc3210509212e359884a9ecb37546bd8821079e20fc7b24d4b83de352a108c21107e6083aaccc82d10f5565e31b87b29af747a492f8d7a84af095c46b5595872a0864107538d8b2220026c5c6af0b2e4cb23c8c6b70d5e17343d98ac119b2249442b885d03de0cdc1958339106220b46c589930cd617fc300806b087209cc98d822f054a4e34996858709ee1392117c3a1045e1e4412348cb8b96209441788cb0bb92ba6574842d064a3362ac9c0611e45564638385770dcd54b603a95152a59563e2c49012ab1b0adc051558b83e20682ab7c43900d6021c0f2931b25ee0a9492d926109ca091c0c8809e9a57184c6955519807a043c0d680f1032e55bc03b541b83da1544aa8541588721212673c1ed19cd4db621a84a108b51cd67578735032544b689687c6a6bb1aec470528584a64a12997c4730ce626a2968c593100144b695d89f29b9f04f4a0a4d5da836151a4f9c34f075127a61a98370935b018c2cf859d135927962cf8982931701c403786a90d360e3a4b5c34f102123e68e1834f0d2a2042465d4db048a0a8c17c48a180e601c403786cd2ad21aa41c940639aba018a124c5cf00e601c4a8c406392d600ac4c5806313e609244f4863b0056262c039806f1142279432e8ff326ba44b2450c02b131609244f486bf119647a41e788f925a24cbc45048f980e201bc1cb83889197172443b887910f62084411872526d9092603980710cb6189a031c24913d21ae46d588552282217441688571062470c328802b131647a40f789251196018c47c92b511ae04ac122825313ca11cc4f6c6731ab217ca031c06313da1ae42e6866b19b21804116958c924b19441988cd8849300ac4c5807300e2018c313865913ca562c31686cd124a27b432887b310aa450442b883110421adc2e587051b9e49d466c866b0f6e07bc124958d81f6220aac5c6b70056262c03880730c4e19644f2865100da171c8aa8cd9052a0a2473d496b92d6032c06d8347066e01cc03790ed26ba3f42ac4c47313514a4618e92112521561e30f953291431afc450450d8086143269fc0ad1a7d378e3848de2a0ab1c2c82a53438cea4d0a5ecc67117b13e560768f949aa303ac6a855678ce6559a9d2c6b3274947f637891fca27f1b2c89f4df39be604cc8cd801283971acc0e54de580d2379238dc0670e354b9e38592e6a653019c994558583be55426a3c4b50082) (q (ReplayFast.packedGroup 6 0x3c4c80990b3213a3eec074803b08720aac15482f081db18bc04980ed004a034c06b80c901aa0632076c979000e282c049829b0526019406a80c9011e022403f808d005e022c0c793ff12ba03b419f88d9054e426c86690cb1e32432414084af087203a41ea83d30bee493a076c0d501920d1c1e680ec831f001c06a80d3011a022c68740ed8112023417e86731cbd001e049829905360a4c06a80c9003a0234017808b000e2574076818f27fe099419f826120d60de483f418f81260a4c14c800712ba03b406b80d501a60094064862f031b0f7c1ce83472a5903b6485808b27a6583449d83cf069a1b0c1c840079416024c14c829b0526001c06a802f01da0a0472f818d06be109446c955b0f32469c0c744258ce641a21afc979121609a646b91c30f8e4e2c83d83a3081106360c689f6831f235c485418d8ca6266c5208525135503b6459809301da063c134818d0112023404590111e2206bc0d9903502da3dda134c08f0112022c78b835f2031063e044808b1e2a405c0d781b3207205b47be418d8126022404584af031a4924775418d854e03a401d96050f4503b6032808f011201fc046808b216a3c4c80990b3213a03a401d818d031e10e415482ab2405024e07680930c5e3c34365870f0c5e15fc06b80d50cf609a21fcc671292d09a601780d5050209a41fc8e7a882b0d5483e43f98bf23ad2132c08d01160d541df40ed8126099431796031d19024e31784250126487c04980ed011a022c31783f907ba491c1df84130f4a1a7c4468a0687f348c404940ed81aa032400e807d068e18bc8c08f0c81270994317809301da0fe420a449b9dea3d721fcc3f90936035406980c9003a01f4200802f003a098406a828701ae4604670893b12162364503824b27d5105604980ed082a0fe224dc089011a19cc46943f981aa034c1ee83f8882b03b404980d501a60224046808b0c5e10046ce87a507861a7c50387ef111a105492182911156381472381af1ca503b604980d5005e18bc13f80d501a6023404588191b390256044808d1c06025470082c91c09025616582cd1cc1024e132808f011201fc046808b0c5e024c24d889b110a24ec5058979113e128c7aa895d0fda0f447258e7f1c123a8c7438e3305520a9c15580ed08720794088956f25aa480c2708767012a065a251c0d5011a022c1de84a30dfe161244fc26512f224ec06a808d005e022c3178a07050e227c45d895d07820ef448586a90dfe0f1c2f788b313c209142c88dba91771fb41e885f91ce5226e132849b012618bc44d88bb0f4a25ca45dc0d5005e173c3648d98913f34242fc8cfa9137099424d888b11361e9606a80d70d021e9475a489b81aa035c340892f07b23a9a445c0d701aa19f49b947ed811a022c740960b1c991e962fc87ee8b0b414498f449b8fda18bc45f8585119e0f5c3d2849b011a24dc153832f21911e9645f862f0b0a0f5c044808d113622ec33982f705fa237c12283cd069e41ec3d2888b035e580c79d489b919e126e7aa80d701aa034c01280c901120074045807d07be15f4377817702e2074424d889b0b46227a467c0d701aa022404686fb0dfa1c1c17e867d11aa2326467859d119123561eb808d1bbe27c42ce89dc8b0b18bc46a88e50e0e1612472c62f11aa032400e807d0afa18ec37386c912a922fe31788d5012622fc49e48d5811a022c1de92470dfe1bf447248bf8126244c31788d5117e25dc06b80d5011a19f449048e581920074017807d0afa09846de48d592260d4c0648089011a19cc17b82fd11ca091443986fd06c2546c3d086b50d921eac1f089e912e51fb604987ed12f1024e044808d2c1a024c33983c905f91fb649d862f080a23544ae83d10fd9235601280d301ae032406a83df2402023404583c1248e0e74355869f28f23daa3f6c405004a034c06b80c901aa0f7c3178425140e0e7487944258192009406980d701aa0f7c33e862684cb09943f6842491a70f1417e4425884a397a40cc69f1f7d128e313808d01160f0440c9404884b035c06a80d3004a0324044801d011a00bc045862f00fa0f7c2be918108020d1c212869f0d92234c1e0817702e2074413389fd1dfe22ac31a88a6884b18bc064801d00fa564421284a291a71b24317919709451fb6132862f1cbe15fe36580c9003a01f42be94b6894709a431889e70b3a2752134c9eb0b3a2762132c4a304ca0354069862f04d215fc503895525de0ffc4b983d701aa0074017828104ce39cc1468e648aff09a425182652c1218bc2fc863501aa034c0178a0112a64bbc1ff897107ae0a04739426989460994b0480d5003a0234017808b06aa0efc134857f0bf218d44698901050239722bfc01d005e02340458355077e09a46ee80d5019227ec48288d504b20a0419f92b91cb9128e132960901aa034c31787ed0fde17e44fd8a07125e280c2e584a30afe10044dcc39b111915fe482924711aa15fc4ec44a381aa034c20184a28fdf035406b867f0fdd24361d1893d07b224323f7c0d5005e0a1c73d47ed8d3e0354069808d011636741e084a381aa00bc14380d70d023a9c73d85f9125e0f844aa426584ca58242ac86471371109606b80d525890996212826501ae0354069802d0c5e055c3668385258910962fb9609011e02240458e251bfe38e42c481e90872109427287ed0fde) (ReplayFast.packedGroup 6 0xdc43f8edc92f30d5ca119438895b0c34765444583d6019c5058979088a1cac39787dd04aa052400a8edd1a623b5499b89590bee12b2222ca0b1a2e351c769844500ee127425584bd1daa3b6c309849692f307ac0048005007e0524763875f242e495c2fb933712f1355e76881eb1d8207840b08ec49a13495c7698d091daa344e2a7928a9a1f101c9054d098d063b6c76e895d8c16567244dca0b113614ba422c51d13e20c5c4b4801d000e211476d42ad810e282c28e89131d8a01b44f885511bca3b4419182ad1d9a04144b4895d000e3b6a156c55100d2021c0f18a0b13e20c1c15691fb1d6606acad88ec29a0f03c403b4d05a652121267dc4c70f59282e07a80f914152f8e24f8d0497371d7c4038564971318246fe4b23a4220b12570c0f701e6282e76289131bf9281e309828094071d7c92b84889403183476e49fd86863b324fdd18f029d27de2ac848893e348bc76e49eb85b20d0a4f4c61f10fd279e0fd815693bb08c46fb49d9820e25324e5d1390d59139e21b84e692bb0c8c692851d006203924abc3211db9227e20392290ee61d24128836906fa35344ab8ec1073e3b0c38d889f021625724dcc1df03c23b044d7c3851da1268e3068edb01a2033406780c9134637f44b489229347183414c8eda92f325e476a499b870a055c090953492f3187c76e490d8ab2243213cc1ed03c63b04762815f04f237f24bbcecf16763b1a4b9c1051d9a13244724971803a023c06480071dae3b6c03e84c911de3b524b4c06d020a03924aec1ab03412566042830d24a124de2228df491df24f407c806b010e24dc766894b11de078c9284955a602082249bcd37233a03e42da852f0ff2493449b49538cfe3b72477c8ef03be182476048ef929601ac04380f924521fd421c924d090e17dc47780f91db2341c8ce84cf0afe10bc76e494b86060c141838ecb1d9256cc76e493d894e240249bd4150ab2153c76081671db1248624385f91db509e614a8ecc847709e411d823904620bdc1e283b91a2608ec11c83bf00660f144e54885847208c417b806b058e248476280f9126e0f240ec88851277104c767490d82ae3b02442c2391d96021411d822700663b441dc890d061a068497b88851d8524de11c823125d60bda497d19101a201f2491c6831d9924867678edd062e040c8b8491382ee3b3a486c1e103d63b140af8ec092170df47674905898615fa480ced911df05f476748e58d063b6a46fc8d91d9d12b690c8eca82d33b3c0b281691bfa12b476c48d982c23b140ee8de71d8518260b28ece8c07182430148d58cb219cc98e48d389823492050c3cd01420762467d3f91bc24c9a464c5451b0a373245fc49f09563aaa280cf010a0122ee45d8b9907c22f9245dc3d907ae2e1a459cb9b07b20f5c5c448ab8c3e566a451cb9707c22f8a44fc0f104051fbe1e287ee9137140c27a8ed6911b077c2a9814e910b496c3aa487f8a3a0aca438ceb32652206600a8484851b0a3484990b905163a72146c81905260a347314819a0da0a6473847ef877e07e41dc47edaa2a54ba3d2cb1f156e09645e8471f851a0a4c736429787ae0f645c240ed9cd60a5c076871f1cd60a5c0768e608f470f64a9e42979cd60a5c14c828d1cdd1c7e1488e5c8cf71b04a574585820a15fe02a807c895f0f5c8b240078ca2001a0c8c2a7011e0224046808b012e3c8477684e103222562251c87f1ebd1056044808b2b6d0aae2398dcb1ecd063e2b58dae804b00944d1858d134100962c78593139d001e003818f004a26ac29289f6804b001c04780890a2246842378a010c8a266a003c00701ae00c401282b2812b022404686fb0dfa0bfa012c0d70062001c8c8939701aa034c42c80890df618bc2b896030d921bb437e800701ae063c01280c9003a02340178399068e0f7c17e862504c2232435382ab164602520c7c00701ae00c40c791911ade0aca1e9c3c320f90aa635890d2831f271c2d189e0831b556c153951f0f29024e2ca887080ff0d3ca684007812603540648007031a0f4c03f83471f3901fe0c7818d0192035419f829905360194047808900fe0074046802f01160984154907f210e40248428f0b20f20a041be8379087212bc07485f71f6a420424381e5061a1c7a1e9c18f0d9618bc37e8ae08723228c7a9435f9dfa3fd40d98f6085e345049c842ab81aa03241a380ec85530354064801d005e0aa20c7c02501a6035c06480d507be063400e802f0802063c92382a9867e0984076418f831a009406980d7019203541ef82930802023c046808b031e4044850909f0b12252c4b483d11245063e0c6802501a6035c06480d507be0a4c7aa808b0802355c032808f011201fc0c79019202e3bac7cf9015095e03a42ac830d0e3e50520c7cf55031a035406984010526009406b80c907be023c48690bf1f7a42f42c48559135d063631792ef031a103c77183dc831b034c06a862f25de0234045960d1b3a1a7c4dc40ed85260a6c14c906a800f035c06a80d3004a0324046808b0c5e001c0768d69079606344ae80a3082a0efc1ef88191e19063600380ed1ad227dc049829901aa00bc0c682810c8e194c500899b1482242c4d586b311dd06360498293141603b40c6862f1e1a1b3432392ab140106361cf806501ae035406980250192023c044808d01160f7c7aa840f216a))) (q (ReplayFast.packedGroup 6 0xab46fe823b1b2a0c3c0d0423b83be07ac18841219daa05441568dfd05ba3b5c98287e50e3a0bec0908ec906163c1411d8d9506d2237c76041218032001476d89f102423b7216ec2dd05f50e864f892b71bd50b7600c89f1011e4d1476481511dba0c5c072806f1d8208ec9958eca84770ab46fe8a0b00ca3b3c2098ed11aae0db44ac92871e09068649d8ed0824b0c6438a82fe8033038c1a180e3055a37f4032801913e20b1c1d086ff068e0b741768ecb1d8e0214115828b1d923b3c8b984131d8a076476880f103c204941868749205a24d43c9823b0eaa06821d0c0e3068e345c2118ece86230c4476842fb834a3b720a8c5f70cee3b72002c2ad1bfa00142fb8151000a001c4f885f91dba3b54149c31705f5001600282ad1bfa01c41498ec882a305a4764403f847a0a02002cedd000e27c418b80e5000a0ab46fe829305323b2490b8ec6800b001c1568dfd0a363b5c28e8ed5260a495c39984bd14160e84764861d00ee0ab46fe80191a2e0014020803f1da63b1c38a8231126e0da41c1815087430ab41498dfc8623106476242ad855a17dc1d78311088a3b32156c2ad1db60e941d08ed5055a3b6c2018ec90bf2248c222c3a11daa3b741568edb000e244c76289f1062e0a941a38ed7080a282c2548439090e078c2da87e30ef20822201c3a11daa3b741568edb13e20c84a9983af110a1a0c4fe43af855a3b6c1d2c10512450e8676e88451d9a0c4615688e4855f3b34763831113d50ab63048ec11dba0abc76a84c90c1634946e280371dae561c76482ad12010abe1578ecd1296182476089131d8a282c480829183be129c2a98291002221c2148c4a705210e1e26486131bd21262157c9131d8a25c476e89131d8a27c442282a51daa23bc76b42a58a360c5c4b441a183423b0a148c1df0aa6341213cc49f1695089e1928edd0a363b5c30b8439010e089c0358a0b003227c468a826d046208e47638ecb060a0b2413c874924a2220c3418793249a0abc24284870cce24342ab85550ab2204c76083a1135d0a1e6988a06824b3b3c14381251d990a1e1868085137203c403289f1113e3b3a0b4d02d1d9e04961b4837d06f20dfc1bb8ec1088a3b42090c3210c1a1daa013c43f11a5006676e81211d8207b40138ed50ab200640858a0b1d6600d40438ed70a364d1a091c125024e100a013c1211d82048c1488ec91d9e0db476880271bfa0da44f88169050e3b342098400850f009c0cdc28f1bf905a618a828f1d99009e091836902423b040198027050e3b42013c2a502d2009c01689f1092225cc0cd42a5806a007c497429b81a24642143c36d1d92255c13f419b81ca0c8c76e4169806a0acc0908ec10032042c28c8ed703da021c5058eb314160484760806703da006428c8ed7010e48a439580350aa2125c76c84bf098e3b4c6a38dfc8247048c0908ec103da282c08580190a323b5c043871a824700d48c8819b231a1cc41438dfd02463b240b48ecd15c2351c14d8ed31a563b6a148c3871db905a6019831302d1048e1438dfd051e048c766428783361d7c3fe849d1226130c2638ec51da63b642dd889b1a123b344228edc83370484760819b03ca3b0c0928127006a345c15986151db9066e0908ec102160522091c1211d82019c00c803503360c4c18a83111d923b4476581eb010a048c5059250833704847608019021600d4013802d13e2345c072896901ce041c6fe8ec503be052438d918d0106000c3988ec300ee0494093849d097a183c76d41699dba187c1404123a50e30a4782412182423b7418b8ecd06423b241478b8882433b7433e82871d9201a408f8ec3010600640858d151416048476582911daa3b7428d8ed703d2162430b843925aa494498d8767249a0a940cd819702d2505427283a50bf617f409142918a3a3b72091c555263104860908ed102463b3c1bd88d882470a1c7648069023e3b0c041801925aa1d9c0918edc82d305a42434123821600cc28d8ed7075e066a090c11f1d8604840858033079e3b7431087670246146c76b819b07461862091cedd050e3b240918121005a345c4a986031db627c414882931d9a25a46fe46219416047c76181e7050e3b24034808300324b5230ccecb095b0b1494682be850f242c14344038c32188435643af873e0b121c3c03513d10a1e019827e80333b7400c8303021600cc1d7851d0a363b5476b8403050e0da430b83871d821564673918f28290e1e01980190606100c1438d17023e048c1c383851da24a442564617895624f46fe4403875e147476a851b1dae10e400c810b006a007c013802d1a2e17dc3068edb0952121c3ef922708060e7ca35819b0c2e049c7614403875e17dc28d8ed70a3a3b5400c8303021600cc4f882c51d960c34768840322fa0da40a8c1511d810ebe00c8303004e00b401989f101ca0ebc1628ecb061a3b4414089a312ed0ebe0168303004e006401a801f0066345ca3583af0502185e30b956c875f00d41cf80190606042c09181271d824d1c7618ed70d0217dc30f8d2d1da9030e94687f1078100661818edd0cfa3b241858ecb060600cc1628edd0a363b5c28e8ed50872009c1858ecb060e3b341878ed1018603040858035003e00b41cf946b076a0ebc761858903361d943b4924d054a374c7698e931d8e08a400c803f1bfa34dc49e89209a63) (q (ReplayFast.packedGroup 6 0x47a2760c54f0aa23f7a75fc69f0d52189275ac24511ad3ac628d92669d53226c3164ea7a612470c3e38ea3866e2aaa749c56f20e93a0e83a86a717b138ee0c58e3a9d0315cc4eb4e7f8c8e248249ac9350815155637f85549cf73bbc8d883a89cf30f448dc83a89ce70cdc9fd4e6d8d7a4cfa735c6af26e9399621f85429cc7040c4394e5f803a56ea72ec659263d394e1eb8e349c7744b42054e39873a060a71ac75d081538c60b085c094671b441ce431f86160c7c45f47bd8f7a0f5c1f08a3296270f641eb8b12836306c420541298252381a712cbfb0b2a29121d4c3d107513886341904692a71aa44a94e11869e383612994d49c1306b4aa14e05ab1616fa701c5290a46323a700c137027e00e26ffc1531c19268e35f89a29bfb0774a8c429181f20a426fbc1df029d37d632595389bd30a5473c4de5810a571a6f0c3cb26b5377e14791f289cf13d42734b638ae62d8a2bec3990af90a9604782a4866b488c19a4d9981124d2238fc0e92b5908461ca8210806300c46cc41cd839a1c7a393c1c50e4d375604095a89b9b07dc8b14dcb8d321a8433b86290a3a466c94e80129b8b0f1caaf4dbb879255e26d1c6b32939368636493529b3b15bc97347478de21d1a6ccc01d2929364e1ab94389aaf31942cf8c708f871f0caa84d478f5a144a699c0ff1ab534c635786b316d534b607f8d329a5701748de4d1783ca56e220dc05b0882142c23f44118822106c380431d863a35ca45fc69d1f11051e0a384a7117d051e0a384b109763aa20a3c147224534562b6945c9a1b050409c8e069a130c7c1424d058ae636ba673cce7014533be31795028e4315d43904ce78cea48da614c6c926e64aac98f832120a130662ca8848980f137466f84da9713495c13c4b63827e11d42a34b4b84f6090a576c21b15d9065e1cb819695db15b4acf4117a30a045c2a24ae188ca150a508c13d0311282e2b78d8481870e2c1c693810185281e8bb86d4940304aca7749fd8b9e2f624f8c56f0b7d27ae357932c93d315bc2de49b98cea36024d8c65b28c926be32b92ee934717343004977812e165c8a782d68c3b0cc430e4973a3d256643004971863e0ee24b4c63b299d25669f08dd492af16545084953871a0e3c18f803e92970cdc6c9493d8bd2198249dd48302fd24d68db8370925f1af4491c6af23d92486129890c9227011c22d95a501352436359884f0de620943d489009217096441091c3120357842ee48ef855a1892472c55f136123860ec81d1078e38b246fcac1274123661a7935491a71834acd48c78c661ae4935489f91123f9244dc44b2321221692f901a90e316cc426c54f090a577c2b24845a456231c89e481383aa015c0e947e580ba01640eb47938192034c112476b854e52223b4c66b247e0e9a3b3cb8b19c20ee23aac11903451c9e08c81f103451c7e07f86b580ae02c2333d315172518863218ac08c3b191c71890328c33454c2ee46179b2217c230ac6b322c90a6614c90c721320a2c75f42998e3e39ec14c90768afb15f436586ec8c1f165c3794609879a074a2fec597109117ee1e282f88aaf534c34245558a2e144c2209346888b1fc4aeb44139c420ee2207c6fb0dfe10a2201cca70b3e330a1d7c3c308550dce1aa956286171a74355838c832f1c2c1e58da2828f22fc25a8eb0824301c409041458ce617ca024c145014601242d1869d028a46d46d088552282215c4188cc50d3a1a7c1e3907d00c61ad434d8705079e0ee415182b929b633049a0955f08da50fa024cb590d3a1a7c0a28ca3078e0c2c35a814710ae21548e1883100920f3c1dc819728c62bb20cbc2a31962536c8ab8cad2bda32120a3d1b510990126185834d0d3a1ad48da8147009244ea0a3c34d236a3eca024c6b50f560dcc0f681ab0091051618586b50d3a05146038147236a368442b91c311ae2d620a3c1ab16b236141f083530ab61c9c47081ed009301240868cee828b051434e8dcf1b0a50fc5f9855b08a63064afc8c1708ee148c5fd4145861606ac34e835307c236142ad8da10e4e215c0a381450b46470c95d8b6326ba27cc46b819700924c5a1d2c3cd033a465417081d087430f649fc430b8d9a19441858bd107422adc9838b1e87431a746e786b50d9a19441858bd1174e0e8433a8bd3283a2ed21d0c6cd18a60f341858bd10ca21ecc42e8bd311961a5a185c6cd0d921a641858ba7074219cc8b0870d2bea0c421d0c6cd06161ad434e8c53074204ac58f8fb3014654421d0cba70a9211dc188c52317690c2e36686b50d361a7432c84730a92150c2f8812b0ab609149da8b1e85f719d405142dd8df6143a157c6752a4d0ab6354869b071506362e6818c850f07bc914423b86464792113c50b28ad06861e5842c833703e4914416982020b6c8ee4005800a34f476e4151819e09fa090c231126d006624e87ac800b001400c8ec9055a066a00cc957000a0c9400c89231db5006650080191daa00144f88281044e1daa00cc613050d00161568dfd1d9a001476d812100323b243098168803308ec00c81a11d960c2c04282ad1bfa3b3c5058ecd024201cc0a8806513e249449438f0506d23b7418b81a501ca103c209960c84773b3c7668d0d1aad006600c8ecc83430ab46fe828b055d048600c8ed502a227c416e8ed702423b2c0468deb268a3b241d0806f1d82) (ReplayFast.packedGroup 6 0x316029811100fa03140689206818b08c4029811102a201f406792090bee435474689dd018a050c08e81e51dce053c7f341e5894e0da41b9411d822243547a28053022201f406792090462054474680c5028604747f641438ab6014c088823102a201f44ee80c90fa504760888e6320be014c08890d50462054403e80cf24123a344ee836902863e5c0b8910a818b031408e817102e6441a08ec0c50222435408e8f4302fa3cc208ec0c50222398c82f80c5023a014c08890d50462054403e80cf24123a344ee83691f2e050e0a18734818b014c088823102a201f406792091d1a277408e8053022201f40679209046205442fb8e6321aa03140f282790fc6463416f817102e63cd216fc369000a064c78441e5818a044486a8f3d02fa3cba062c2310222014c0a88e6300fa039c06792090bee031408e83690102053c0f2817302fa0b7c7b4810d03da1c6a16fc1df0e3604347c341e586d2415c0ef871b021a3e3c0b890fe829f09e40a487df0bb249843b182c70c350476029811100fa033c904823102a23a3408e87830bee435413385d90bd63b9c7f381498a06011c24f843504f2577422e411d9dae04747f4817d1fa90476088879b1cc643547b6815b02ca059ca918f931e86446482d81b711010316088879b018a0f04029807d019e4824036823102a23a343038f5905c60b7c5bb86cd21aa3c040648355139503167ac80c500a6044403e80cf241208c40a88e8d0bee0da4731811d029e0794832817304ce3dbc2f5810d20b20e040a441e582224354029807d0462054416380cf241217dc0f2817102e644420f2c36904ce17ac0f28d5303263cfc1c0cb890ebd07960028f911aaa09e208ec1110f3604747e8816521c50476029811100fa033c904823102a23a341c18b77058e0c24268811d1eda059487c411d889a014c088807d019e4824064823102a23a3430386cd0bee039c73190d51dce3f8c2538b3b0702573c0c1811d03ca10cc2218fef0e7e121c27e8fe689a3059c0be8fda889b3fc47b6911e87070b1c0298111046205441b4879b1cc643541c184d1089a1e0e0b2816722211346268830521b23c9482081731aa63e02268d0ef1e5a411c0b98d531f091136088879b08990e0e029811100fa033c904823102a217dc3cd814f070611367e283051fa10e0e029811100fa033c90486070462054436680c90f3601b47b683831a86272a0a7c0c506d2154c0a7875f24ae129c244411180a608c43bd811106061e0c90443c1a1da0c1486b437383da15644fd89f6863f02040438ef683cb023c356844d0239050e89285031e890446088877b00a608c43c1900082233bf43bd838709a205c46a6816b063e014c118888924320a04aa2953301be3b6c8888369022204641b983c12399044607d814303ca3c54033871b24a2044491c902f111a400a78ac0850106407a76dcedb21dd3bf63bd805304621e0c90b4ed99406052a3bdc4d102e20c7c0a18ed904623bf480095450ef535360b984d1863e050c76c82311a9a40041409545019e3c54268817d0ef53c5676c854a9e230f141dc4f0d89f214bc976809c9dff15ac2a54edda272152276dcedb208d353611880530f063bf21bfc5590aa2446218fced904620c7c1bf889f0462014c03690010502054c13380d51b22568a1bfc31f1db208c41bf90012a8a35340b8877a9a9b0c7c1bf90010462551476c877b02fa568c3ecc6a70a8d1deeab895a286ff3bf418fc2311e1a400418f837f0fb254cc7ed44219c02151a18fc23100a63c3480095450fb2099c1308673259e1dec2d4828101be4864210807b09a23b6418f84050e1a3bfc0bb8225071a0f3435283e305f90c7e1189533050240046a68395063e150a6a6cff11a9a167c6214d4d8abe167461c47d984623c3414080d5200201ec2688ed900a61f4e036815b0fa51dee1188f0d05020354800807b09a23b64029806d1e221dec3e9c153251200e23bdcf0d2002014c1188f1104ce19742ec828106060da4a9995452432108403d84d1070e18bc76c849d048a09b403a8f1f03fe060c1ca87d31e761dec3ec8f148ef703dc0f08209053e1dec3c2878b04a2470c42f8d4d11ae1ecca8047d981ee1f643bc820903c23f8a3e9cedd1f9a3f247a78fc11f9603e40f0804b010a10d491487d29e77101c7f14f1f9e1a08c4a998fdb02ee3eba78cc04b08bd3c567a88fdf1fba012c21a845e9e2308c47868281060654ccaa2921908420e1c0b5815b02e23f547d28f111fa6101c7e34f1180d63f8c07c81e104121dcc91480851f893c3602988889dff16c477f4f01a5c20bf277fc5b51f553bf676c8231113f014c13385cf2b4504a63538128911308c43c1473f9112227c2818ee4890f1ce439f924d0ffa121c2978fe90b763ea277ac6750a2d3bb60ef81489d1b08c474682669dd7077c9154edd80ce01ac7e64edb852243b276cc053046211cc1334ed7858e3d6276ac05304cd3b4e36a88571062281c164866a88271ae48c141eb80b2099a0f2c41303ca077c0f58ffc8827104c0ee81e71f4d104e7d18f9a8783104c1e04d559aaa186a436c08310d93b462a88d169d9f13d43344ecda00e1b4a765c3c307713b260f181ed1f593b1e2d8949282a3054403e411d80da014408e4ec587f651ac6e44ec3810a020478f4619865e093c30c486f90de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82e1a6812b267d081e1a788c681b71c2c1e59258803726b46ce801a81b309cc31d8cf081973de470c828b1ee502f610580bd040d01c63858223126501be1458fb880db1c3c2b68ffe80c718dc039402b8ce64582014d121218617e488d401b8052006c03180d90056099c037839901b6032c038806d068e197c076416f879a0be2039c6b9140d00ae015807300da15cc23984d480df00ac06c86cd00de1964956406f80c6036403783990ebe05bc4ff8651066e1c8c35d89b682df1d7c19b806301b201bc1cc875f02de242412984090f8e092641091c32bc2241a0b7c07100da036c06583470052006c13380ed0c5e1d7c0378c0f253223c2037c75f066e03641e788a10c5e018c1cc806f12120374478406f80e20364039806f079e575c014801b00c600ac450865904ce036c06583470c5e0d541a583990ebe26b42bc816f04a60d848428fb521121ea42a9885f0f66270a0b7c3d712a1037635d8a068057018c06c839900561d7c038806f274223a406e816f0c5e092446f83cf2bae0d541eb893e8493018c06c8399274223a406e866302df00ac129898d0496230433982450ebe01c4037806d1bd24af498f86a90d3626441c9863f0d72513206ec06301b223a41cc93a10056006c014816f0492264431f95970d72215c42e91c3105a0d8446b8693069624fc14c82610bfe00ac06e806f11be0f3c7888983171615647f9429981ba036c038806d0d020a62124c02b0d9a4ab4607898c82df18bc3af806301b223a41cc93a10056198c19b86cd02de0d843d4885f29f21b520b7c07100de0d2c34792d681b30364015816f1332245c06d80cb00e201b41f88249068e03b2124c02b122e23a41a6875f003600a4122826727ae09243d089910f56467a1f8c8e900561d7c00d80290c5e260c1f8824504ce4f5c12487a7132224c419b913287e3018c372802b0ebe036c065807300e201bc1a383371122094c4c6824907e22642448c07100de3ed467e836d20d513662b984d881b30364031839d19b626b2440c34d1cd9036603188811122018c0b680d9019608940bd89d7031e225c45489a713f2165c32389211205225e448806302da0364065822525b607fc0bd89d7031e3bfc229869d073a564431788970f8e208498988a511fa269446dc5972801225e974875e912301bc0368573027a060410d89ac911315cc4708d8491030e7432d92c68fa70f34056867506011c861e68673272518ce05e807687e309cc7dc90a70aa642a20b7ca3300c705bc03180d9019601bc03685730e42061c09e822482df1d7c1f886af00c601c4037806d0af2061c0ff821b02de18cc1c488bf079e470444b840b13ba2672319c16f11e201b403780630af2061c39081ff02561d7c9be891e82df1f4c036806f00c615e40c381ff0ebe0fc4038816f11b60e2445f950b079e150c9ef8e3508e6240c31988fc8fa70fc435d806d00de018c2bc818703fe1c8409587d3110201cc0378fd50a9e3f5a440c06f00e20e24031807300da243c26a84732bfe24aa3e9c75f00c61f4c06d80d900e201bc1e7840107fe102c45f93df0f92150c964847319ba1b521f8c0630fa601bc03685730e42061c09581ff13861f4c484875f02de01fc49c83f112b521be0f1820487e301c4037838927be0f3c4378a0482df1d7c06d80d906d20f64200888880c71d7c0b783f100c633b4015807300de04f4448898304023e942ac904a87e301bc036856f030d05be0ff802b02de245c4c5895f0e4105be0b7845300e201bc45f83f101b2032c440416f8ebe1f4c9d0802b00e201bc4b28389117e0f3c4e581ff02de26344c1897d00c6361c472497d83fe4b6c09588e908161f1c8e1825306cd05be3af87d312ca272c0ff806f00e20e241e788bf27421abc015898302de1c842ad8d8882df07fc015875f02de04f483a889112fa102c4eed5fb0f8d272e037806d19da061c2b78541027a018c824820111212596037806d12ca061c015891703fe01bc0368185131704ac3e993a10d7a1d7c038806d11d20d3499f950726c12596015895f8ade2794031490f911201cc03895a706da154c85b488980de22247e9855321e92206a1f82248fa701c403787d3117e262ca04950a8fa722043e9862f0ebe4e4443d8725066e1a12444c07300e201bc444488191024f4244fc6c90dd522063e9865b01b6037433f80cb068e220448790e291031d7c3e9865b01b6036420080dd0cfe0f6487c47d39102036c06c84010ebe00ac3e94889ab4e3f7a3e9c88900e601c448b898d07b209243e990f313212226963802b122e264431887d2910335d44d647d380e201bc87b4783852a39da1bfc37f1fc11d8e2ac8ff08ebf257c2d189648e7f04f40c0473d80be52e239acd412662379a1dbc6ad076e56d2390c06d0e791c6e294852517d90d4e1a9834f163d181e83f86e5211113f633884771c39134632e84730ae24a8437344878d961c82226c96929561a12221c10302f215fc2a543c18d3a15c48ea43918ba608c42f7438789f220d21c1cdc127850e06028807c86e7578caf2429b85360e421afca850b4629ea171c427253d0b7e045933485370d7c0db81ad1dd107968f5948682a33cdc0db904e829f1e7caad41438c8e38f208ec4c323bd044621f84c3053503160298231022201f406780d1241203141c38cf7113d) (q (ReplayFast.packedGroup 6 0x3cee5078595156d3cd61eb91429e633cbc544858f14e93cbe2c8859719292a46a2c8a910b2e3272796c6af1092248c40e868d0d761af42ed8bc09e470874ab581192b6d26766c29385133a1a7426186289e3f04f43044f15aa3a1c12784c3e10e093c0637d86fd05f129c65388e6d8b2e39b277ec58d14dd3bde5e8859514793afe355869f24a63afa774c92b15c315cc2a2857315c226b26f8d3a91be1067e1e28035003e0aec49f82b7033e0392773c6a72916262a201c4030b3a4d8a76ed13b16693b6e76d85950b2e2ed276dca370b2628ea548d45915213b5e1e6954095bf11dc56f4d899b120be2762c24b15ad3aa607f82fc87d31b441f44e8d82564b6a56acad50a4a2b6a73bcb3f0b1e2d0a5d9c5970b222eca538ca870b1e29c2736c5911921305e60b859317f9371e1ec8dc72391364659a8593165d179e2f38d909ccb11acafe4281a4320a0271ec05900ba076271ac5cf255610fc5de4df588da37d256fc62f0ce213f42fa813915bd3876385915e9c330d5427d4deb925637aa703d31f0df6170a2f8c5f10d4e150a700c0e3056537fe0678d5a85030a0418982f889af135c2f84df58b9e11f467e4deb935a4b6a6f4c5910b2e324a56fc62f2ae6001c2f686a70d421a6c56f4dc588e64e126e0c1531315364629e86ac957f07e455f4d89a79e0bf21c7c6a90d360e3c1c683912a89361e06880e10449042627093d4816f02dc0844d7587964daa01fc30b007d355e0bf81830a9215cc2bf4c7ba88e31ea6a5c7f1266111161aa83ed01464f4c6ee938108890cd699e833499fb24ac4c6477b88ea1374028854a89af1dec26b4bf797ee0e2a1fac38b071e0fd46934ced887e2bea63ccc730a8a150c23489ac98e714e449589ad08f2152a2eac5d70ba92676353899d0a89175635385d5135a1512630c5391cc92fce17c81eb05f92ea6a92854495bf26dc2a44a1184362842477c35507da4e0c9e94889827a22221d7c3ed075d0c563668315062e23ba1acc3592ae929960ff818887d3050c1f449dd8b2a2d121f4c3e914ca1ecc42b8821106227ac4ee8adf14bb4c1c5af491598ba297453048df864a2ea21f4cbf30f6621548a0885d0e4a215c4188821058e299429b88df0786101435786f1073e245440083e90cea232c534859522ce31ea1f4c3e912f731842cb8a6887d31adc8d2927529b61c149e1937b04560fa407d84f512f6220a5f9c7b310ae20c44108a650a6e237c357880117e6277463d858d18e9277635b91a524ea4f0c02689dc97eb31ec2c98c6097e70f0c48cc21d0e162ba248ac39f122a24649bd8ac1061203ec6a54a658286237c3d98bf314ca27ac2ca8d9d18f12fce42a914110ba1c9435b89eb0e0a1a141e785ad064a068463c4ba9879e068246fc9030c86240c46f8b47165a309c3d9885710424dba5a3c7b305e22152481cc730b4631a246fc5371752237c4818a35162e1ecc4f5945f10ba165c5588ba1078a19d44658bac92072ea446f8ba5162e1ecc4f5945b28be21742c7824515621c945d089030fa52c9e6fa8b409487355c2ce85a318cd1ede1e680ad03a914de29b8c770a6e53fa310c56f1ac514de0a1862114861edc5218537171233f229bcba9168e0f846ba85369487290c6764621828618845938bf30f6e361a5f9c3cb17522d1c1f085372252062c095821903a52c9e5fa8c0f164d23f65f9859317d9188647e8bdb0c411cf639e80ad14650686385821d0341270638589c09b0f37d458b4d75a76e31ca5edc7a317b62e3a6b1c21b03b2074c86a8dcd03012f6e3d183e117b5355617e823703d50b0e90882c29a9b4e041c94d2b8d623fe2686c595124507060e0858a99fb190c6764cf1903e20a4a6d4cedab56248a63fc92b0a8931762c8859718b929762c78a5c973f28d42ca8ba6971328d42c88ba49487290c2c88bf096ef2ddc2cb859518bd2dde531859314b92b66067917a9467151429d9528914b229427c84f51e5d229687e85031e651cf62a2854b0a7614e423f873d00b62292502d1cd2b6d27ee9eb8eef048a04ac4fd484b88a61a54425473d8e7a11fa4ffcadb0b1a2b624fdcdd927ba1f4a4fccb450b262cfa472c3cd11c923f65fa8c7f184a2ea447e8b4686d70dac17c49f78d4e1aac75449e59c5a074a4eec58124f5272e2b793e893871aec491401b80363b7216fc01b05bd04a600d81288843006c21049b7803634aa4d6c01b1c01269e00d8dfe934b006c762499d8036343230bc01b0c2d266600d8e06926f006c49b49918036564a11dc01b0475263600d8b9e9317006c6c842bb80360aea1efc01b07bd260e00d8dc492fb006c9c7496580363c8a1f7c01b07dd257e00d952a92b7006ca984951803651aa49fc01b290124e600d8fc29267006c6f549318036358a072c01b01c900e600d80389257006c89c491f84024aa248bc20125d1243e4dc94329213102415183251259240e192937a91fb0f4435e834f267e14dc391957d0256062c19981ff0c122b72478c2530b920d349f19364829f053c93a48e9a60e2b62472c675015a0bfa465c72511961a1246fc643175d053e0a78826918f20fca5648c18cc617ba2abc3370aad22a695494c529592296ab281d8914319c428b48978036022401c913928e922461da92048ebf1b34159468180660ae4ab243f1820e4c4214cc6311ec9) (ReplayFast.packedGroup 6 0x4bc1ea80b4955f2abc58e4b1597322abc58a42179e9a247c1d48651042e315662a8cc9147728ec2c88bc8999316342ca8a3918ab532c62942179dee1adc10b942c98a33e7c4f64c27a796248a54acbb514eb148c5d34a5d8a522e8248fc3a90e473d3429bd40328f50ea648f85370d7a19445af86d5069a4cfc42b812b23864f5c1228d590a6e194493b86bd0daa4b241d4891f0d5e17847978a748753297429b83a916be1af432886d510ae470c42a87ab0e46518c5684a5d8a6e0ea45af86bd0ca21b5442b91c327ae09141a6933f0256247c05192771ab22a4248fc6bd14ba19441d4853716be0d3499f812b123e309c62a8a950ade152c6288cc898ab0d3432886bd267e04ac9838a1b0ade152c57e8c5188a616447964c27a866309a48fc537075229745af8c27069a194435e933f02561b5442f87cf18a2028c62a8a951612247c66a4c558ca24c1c5818e812615309e35e86510daa215c8e188550f561c8a52ec53718aa14dc1d48ad10ca22972544c08d011248d21d4cfa50a6e2d7c1d4834d0d7a1944639855b267e3e3c89d43a98a6e309c7d28fa90d7a194436a88550f56215c95d8b5f069a4cfc0958f5b048a3eac7d6856f25b6152c22984791f5e2a242c881b50752304a7d7c6ab078a41f47af4fada89649da7d5c6510d7a1b5442b91c31f222a527d4cb5f18aa1af432886d510ae3e9e8e18f909f4b1af432886d50a6e309c96486af14ea3cbc4974a898ca23cb253aca752afe2a223ecc57308e61f642f94c278a6e1af43288c270daa215c42f91c30f9e3e944fd8b5e9f4b31442f08fa518a314dc5d89276984f14dc6138c510bc214dc6138c511f4b1b445274c278a6e14946138c349f47356423b95ef1f3f097c00d4c278a6e532c2948c269f3743547384f97848a3d6a10bc6d510ae20c44108f608143085c0504f618b9646947b092749edb165c2c78a549ecb164c4914d3f998216445464b478ce231cc2f08477073a34fc2a545378ca22d1c29b4c5f98be158c2b08c8498bf316c2af8c5e9ebb1b443314e39a1aa34dc1804d3f9eda145a612ca230b1e289a611c6632acd293e09e8c231a7d287e09e83c520fa38e44d649dd93ba288229bcc251eca14dc368839d0ca2287c2b786bd0d5e1b5442b92c92386293c7cd89231f2e15847ae4f978682437c7cb867108ee145c94f91e29f2f3e5c198859115913e6e50f856f0d7a1b5442b8a4f18e63e6c2b08b3114a6236c6154c7387f257bc63990749f371af436a92c910ae1abc9bb8f972bf616446164f9794a255fc52a4a1f9a0a04ac50f4a4fa3862cb452793d711b609147418c1e9eef567426a4f3d878a38e2612cf650a6e30922edc5cb0bb645744084c258ca23ddc35e856f143e04ac2a58453234a30f46128f3d0ac250aa50fc6bd0daa215c8e186af143d3dde35e86510daa215c8e1856f0d5e3ddc0958a1f90023bbc50f859116653dde36a88571d02152c22991a5166e296446d8c309ecb14dc3288f649edb479c919929f1e0d3d96a12892e9c730d6c15c91950fde1d5229bc5370bc238e27aecb3128c62b1a2f0c5e11dbb1bf44e54e398ca214dc09e86d1184634fc7ae8e390ac20fa271cc6bd027a1b446118d3f0da6215c41091c31eed34fe10d83cd03b2029c6ec8a0b0ade40f2611c21b0af238e46f381d30dfa1712425c3e12285178610d813d0ade34140e9854b1bce11f4a3490d0816b02d43a645378d7a194429b91371eca4de229bc6510d7a3e5c29b813d0bc2308c4258d59048a3b72425c523185d178609e85e11ab2091489d8b330b362cc22f0c5291842178460f45378ca21af436988571062470c4108f970a6e308c62785cb203649d48058453048a30bc69f8f6c8a6f194435e8f97109614a429b484b909630c42f08c3c90971af436992c910953e5e97e8f65a70a114c410901b1b8a53ac62745378ca21b4c42b88310da214dc6128f65286539ae79692df1cd529ee53d859119453d765988ac71eba30f27afc92b0d56399415c826d272a3c42391c6510e46518c7af4f9184a64f5a77bc6d925921abc60c84171f223bda7c9c24513f93e462e582531c253e3e122812b1ab11c8e35e93d70e460a24a4c4f8986622b1a7c3c7d307e223927c2c2ff273a0c022dcc5b925d13e060a0813913153df69878965055d3de62ca84169eef3ddc5669463166d3dde93a8f6f84a6093c54e4f3b8ca21abc4008ef71e764c1c60c4f6d966a4f645654f6ba82220027b4c4f713253d9683885cb283e3d8612284531a7d3bf637e8ce89b232ecc51b957f1471306650e8c19163d212e357884b1b222122732c92b05724a6a614c1b92551112677e8a6c833f125c2248542805b00b40cf431586260c524b5c6b312d528462b78a10907703c441d489183f222424cdc5d11cc90c7e041831e91f31acc47c41fb83f6266a1d2c65718510d761ae83a48337078c0cd48c99c5a23223c8c6b327c508be186822e8c7f18fc3c842bba8fe0aea557c8210d5e4c1c2e5901b156a2abc22986bb11f12f5e3288bd7260e2aea69fc8e5281634fa7afc3d115853d761a694d690971b6442b91c31042172c425901a9eb316445a64f558d3a27da7a9c7ad0a1d02ae055805f0a2d3d465d8901b1e9f5114a134f459e5e29d27a1c7c11b913cfe2c68595150d28f651e859117953cf652c8591188d))) (q (ReplayFast.packedGroup 6 0x194448c48db924a2a82111c70b04462ba2210cfa908423b6c7a644218d7a24bc23984210ab63ea432886d510ae470c51488db0d7a1b5442b91c328c6291c4914a298d7a1944a08892291b705143538d5c884324bc23980b511b60f2433981450d4e17442e9842094273ae45b7442196c63cbc21048db8ca23ea446d86bd0da6215c8e18a131f5528765238416941f1964a5048db8d5e1b6442b91c3145228747d68a0f11b62aca50ed5eb143910862b984209453470c3578a291f5a285c46d8ae4945328a4afd8b4e925f3ea42908c530a423ea432886af0d7a1b5442b892f14ba158c5bb880094bb194435e86d510ae1abc70a8a6e925f3ea458a92768a433ea4290892f14ba2ed2497cfa91f7e24bc2948fc0925f14843288fa9125d14863288fa91f86148453a4fc39f7e3ea42918fc196ee4f227dfd48f1f7d14862908f789f7f3ea47decfaf169d3ece35e91c528c5284e7d68fb31426105a7d9ca17156e2b942cb93c89f5f148ca478b4494273b6c35e8a129f5b092ca318edb1b453eaea0884169f53367405a492f991e2ed43e8892e9f4b29ac2b089149f3f29842b08a789f1f215c35795fa9c2b38544004f458d5e2002539cf6914cd18f66bc89150a463d14539863d14d52d665ac85632919120e3338bdb090622ca5accb590ac22d127bccb77082d141e2cb85069eef06240c281f302ad060e2bf810303050f561ea8eef14a137fe5098ae484ef486413b836a9a9b353494642c59b7637fc1624f6d8e02076410d870c9b3f09ec5a593bf28ce05546cf4f59a43252ca3e1c1ed0f853896a278e249e7f032403e882b03213bf677e86ac9e77023404480c901aa581a797c08d1c6d3cb6a4b892a9dfb090c4954ef782ee171273acc59269a39d2569c33715a533c667892749dcf191c58547e58fca527a569c33115a5306e3238c1a94ef3b9c545858f14ed3b9e2cb8591192d04a635481289d771abc4214eb99ff64f9c4b44eadab3a134a509cf792856164c5094d3f8662281a631cf3f1a7d0636198818c9773318c5dc4eabaa2e170a744c4e1101939ae294852314dd26d62b08563136937a63468de891473ddc2874297852e228a734d4f718890afe06f82bf1cb1396e1dc84011cb30ee40fc91949cab151434e920e97232e441f083d917b92e465bf83d71721112e225918b298d02cea9480b3019a47326e8c0e3275917fe2e485ff1ba21772333c66707c24c545ef4e37abe60be2612d1311849385e38386ea9c2b1644704c595191d37a635893c09b231a5ca0b4bfd8dee004cae18bfc99ab306485d4cc9932e2e820eec1dd03be1cdc1fe874298fb025c16b4c558b123ae225ecc55097212f2631c4b5095643a262fce150512385a62ac4bd096212ec75644bd897a12cc25a8eba984b318c2928c7c970f1c9c2e24941970e25024cbc525174d230e4618e709313173c6f786f70bd9227e384889e92ff380c29494768bf342ec2fc910a9283441c2558e9a918712ac85944bda24e12f475547838f064b8c734828f21111e0e854878320e5224e73484ab212d06464cb897f1282230c449819113110b368368f13059a427260cd0e3051e3a7a5fec51709d92f5e191929287070e0c93a4005807a00ec0024bb99d12127c7454bb381e208223adc75b093e1d825ccccb90b46332a5c2cb8525fd2e1e25d84a71d2d2e1697a93389707038c9374b81811e14425a3ce5b1caa3962590c3f908ee3b9a58dd3e70da929ae641859114d52abe5578d5894e737a45394ab995722c562c9858f0b2e2a1255ccc5f08923de42c88c8e955f0fe423b86712aaa145c02c801b2bde02bc068934723412a3e2e6854f0bfd294661285971eb1291e52385970b1e2852523ca130b222b8a522ca450b2e163c5234a4597f216445224a4f9eda30b42c88a5094972ff42cb8a4a947b2084418901b29824f0a453c8a70b2227523e8c5910b1e29ba272c5990fa213924c8ca8f0b22330a157c7d3125a4c3c1578233011a0184220899113064e6a1d4d1ff1c124ad205ac3a9016a085c51f86510d5e1ecc96488490b222f3251bc59513d5085e10b85e1016a0ea410b86d1149e2f5c5af4217816a0ea410b8bb917a6532c2948bac842f0ea405a852517a502d610b83a9016a1784368856f168e0f547a64611aace097415c861104850f565d98a370b1e28e210bc3d5042e0ea451e83a9016a0f543288bc10d761b5442e872517321b4452794ad15710f561d4865107aa1ecc42b88212b7e49d21eac6b70ca20ea410b80b50ade1b4452783d50cea172c36a91a522aa215c42e885508a609142a585430d5614e450f891f1dfa2e2458a8561073a2aba58acb1b11f22e02557d31d221d247e33a88ca87ab085c05a83a90ca21abc3d988572592208480d84530ade152c09e8d90842f0ea432880b50ade248c35d8e6b163502d67a6891f0752315405a8f4d123e19441d486d910ae470c357821707aa28ee51d85950b1a28e23d2c3f91ab22f6409b813f13150f5609e80a31ab209141ea858d163e235c5c243d5963a095e46b8b82842f0fe423b885723864b24af795ed18a226b409585d117b209141b38c18816b3d3448f83a918aa085c7a683a90ca21b6442b885525923cec0518257035602d458a42578b1a50b43d28e36816b4aec8e18aaf16422ae45c393b9075a095c153810f1a06) (q (ReplayFast.packedGroup 6 0x4e404a82ad0b9e1bc41aa8def0a72105c2f885f30df61bfc30480a3157118262b7854b027a04fc5c38a4f148e1adc49f8333289917c629e94730682293c5238a510666092c844444b8256221a208c0d11a7a27da156c4111b8a0ab2210c6af082e433ca1a9537041510463688095055a108438686510d5e1adc36a885710ba4b24392844b0822200489b94ad0415112e33983cd0cc62702208c6d10842025432882ad0d6e1b5442b84110d5e2004a148f35219d104620880a288430dd4156441180620fbc23e846d071f308c10b43798b0213921bac21b13e109de13b8280867b03bc786433b8d5e4b247c7957f1f3d0ab632886af06761adc36a885712462c54156433b8676156c04a86510d6e1b5442f87cf06ea11cc7b386a7028a17cc4918a470df60cf21bac33b0ca21adc1ba8fa512450dd635b86d510ae20c435783752bf6248c2918a7286eb27ac4bd85970ac22a0219dc0950da2194436c885706763d14a0983371b210cee04a86510db2217c3e7833b08e615ac7b386a70d6e05142f986fb1af2287419ed4fd149d0cee35b86510c790b169d18c7a855b3854224426b81c61ec2120c3cb072a1c6204ac08d1b8a0252108c9e50a9106463538f810a9102560468a75011a04e404a83ed1b3a19441ca81910ce61adc1089378832315cc8eb84730fb217cc09f81370d521a6c2e981910896056c26a41918d4e1a844a94095811a04e40c8855b08e617c45078395012a090437d8d050a860c2c37f92dc848309ac2f942118d5e2004a088e250842291a0c8c08d08e6367409c86510da20e542b98095064a0dd206dcddd27a648641564095881e552c2a1408d81b6156c09c86d1011a08441e581910ce64e7c04a847d08da090404482db12be00cc19d419181b6156c0c8821181b60844328838e84231c2c06d855b0b79023606d855b027202341628095042204f410c88c90c110b1606d855b032304e41ca813d043235d4a418188811b04e436881910ce60f2417c8301058a4c7c04685cf14ba23520c8c13901b6156c6ce86d1067a0e541bc86ff0df206449cf438f884627aa1bcc0db1b3a0de41e784230c210de609c80db0ab63674368833d072a103c214939f0dea064623e846d06f2173c161884b19fa26d40c84379a73e198c8ef85ef071e3cfc6e0433d84220e54378835527a623043e08dee81b70de406d81390da21d1c339833d012a4e7c2bf878e867728a401c92bd1096198a120c673273e0cf42bf833b05fe104433182408f1f0e5409e82191e3e37340bf474786f2367409c80a307960e5409e821903a607646e6893a8c07212c6fa44118ce60f2417f808d0b9e0514366934108da284c4ad92e12aa64cf4208437981b6367419286510da20dd66c88416855b4e041c4426b8f1e0ab206dc13913da1b3450283cb01b619cc17c809525c209aa1accd290eb109ae1ca8211027a08641ac91cd0c11036e50283cb0da2180c06d939f0df61c6206dc13913da281406d80a3079604f410c889503b2520c2e794570e8e37d4161884a81b70f2c36685cf01b608746b481a106ea0fb41f9837904d61eaca4188650dee3bf46f78e2d1025281609c89ed0b9e281433983c905f20c040a28f9d14bb356c02d846d14264b8436680d11a7a18b68c8862c94271bc415c8cfc940b19446ce86d11ef2105c6c886b70662148c6ff48658e161c04aa9874690970d5c5a542c38d9a1fc416088650586038c4fb42c58ce60f2417c884b058927b636886770c0619443319112938317bc350870091b7554c009484b90961a6c33192bc91830f0c1f68db3081e1a6c46042c58cc64e7cab382c4871f0e3c2f7484b9bba0ae433983c307da0d541408d4c8f5708747918a048e470e544e046118d6e1abc8ed4423962a3e92208c41108460e2a301c39502711086125950e8273108409c85e10e45025633983cb0de2025228fc59313d502568b0809507de11b423e821705720be420882ba842f25444af892b0072150476b420b95ca164c2c68ae282731af421086510da2236c1a6821714ba147c10586731bc2554c36a88550f562acc015809507de11cc09c86030abe158c2928c5a8c071af436a88552282180c7848bfa8c071b5496486af2afe51f2105c55b0d7a180c1058dae8c071af43578dab10ae4b248e1946315ca157c2b18ad68a3f2974210821711b60d3435e86510da21b4c42a87ab16a619cc6f09553156600ac04a83ef0272147c292884b1425147e21088db042e29743288b530ce6554c35e86d310aa1eac6f08ab30da20d34015809507de04e459f8673042e00ac10c8de1012a0fbc239857f07961b4417c92e101da1e0c2f286630a7a3c7c0248b230d5a037c7bf43ef828a3e044f64139805602543398de108e611b423e89511ebe04e42f286630d5a181430186110a3e0fbc4c14139812a254495e95671316257c09c8ed696a71af436992c91f661abc5728b5315c616349344b538b2649a259fc325140d2b9657b957f15c92ace3508013028a4af41e78d3529320dbc9408c0b0eb128a633985d31316029c6dd4a1398022fec75c852917fe39745f648db8842085c5af88db1452284c5a78eb916a614a49978b3e9427108410b88db14522d7c7d7932f0a4a284a53ac473141d236e32886bd14ba236c491859314df24945534a5d8bc21082514c3cb125f) (ReplayFast.packedGroup 6 0x2846ab4a058a8611b44d648879a3605fa2f7c59d10250a063319567079219cc12f939f0bde0a0402d869b110e3e124fbce6b14c527ce339825f08fa4e7a2e9c6730ba609742f949ed8d4e4d0449548d59d52362211bc23711a925ce35f897293cb15bc6f5892b08da150a4e5c13d08ee55324e0cf53177126d62c88cca931b26342e995c8933b01649f6498d933626b427e497b8f4a02524bbc83f01221e5c16b457d8cba15f24afd21d2985254e35981e48bcb17940c8493b99ba197c84541438682050a477c5311d19050e0a18665211518b635892d0868f4a7c45140db87da036c36688ee8307532ca204155890e15d436586ed0cc2175437e86f50df633e4a6f854b0d5614ec29c818302aa24ec010827b19ea0e2c31683ff142634440508347125924ee29d86ab125624dc02d805506020bfc1f881889253094c5af438984a6093c552403f8d9600fc1c4491fa42613ba478c1c705f92216382864511090ebe1aa83ed2bd20eba46ad2111c6d112658a844909a23822464d0d50a2d060e0c1818491830ae4ae248b59d5a109a050c13d014118b607183230c59221e1f68db08fa315aca7240a981524d2a108c0b50037190c00d4207a756473200dc3e50fa257d41f2821900361c2c4e583e480370f94a1983e50fa20f2c36885d90f66215c410801b116a084480d8453040d08465af890b1606167c5794207a99650fc108869d0d461a9c35580e1245e226c9f9401b8fa21ecc42b882107ca10541e58207048a22d4a79888708a6084400d80df0a920b04142929a910f4c4c80d8887161922d609e83e4840f49d45af9307040d1f463e8855b027209141f286b70daa215c41094490bc51f4609c824528b61f4244bc03726bd1f4609c82450fa21b6244ad2b5140227ca432c2630271177e22985de87cb02d432183e48c0711bc1e4870b229a3d9a1f2c7b307ca21941e4885d123e096a1f2c7b310ae470c5af860307ca3e4451b8bd287cb2d7c30188650792096c3d9885723861c2c4f58591179a3bbc0da83e52295180e51f860316bd219643287b310aa450442b883110421adc44a839f110e225c2e5927519b21c1433580fb03de08ac441936f1169225e44387b310ae470c5af8f91157522563d988552282215c35b89eb0b22221c57e85cb234a114c44a8f0911f22a6244ac7b310ae20849b78a9a910f1ecc42b8821260e2d7c2e592750d6e3b4a432c7b310ae20842ec867924ea2d7c9838a1a90a303ec69c484b909616342c88a1690972bdc2ca8a149027167c53c425b8c86096c3ecc78f048a516a12dc64b04b62c6435e878f048a1b543e8c857104249d45af425b8ca21e3c12282c50b2e1e3c12287b310ae20842f1845908a6470ca2d95811442096ca08478f8f1e02545388f4c8f63215c42f91c325761f3c1d447ab88ea152a3c7c65107ab27ac6078a5084b73bfc09583d481ef096c07b8a3088932c5422447478bae212a268c58d0fa10f061e084d08e7b15cc4ce47198d6247e231ec3cd0e7907062c881c080af015c44b43b7a55e0eda310c6b311e1110e0b584428c230464702460983b20464aab460384a63d6a103cac3040e2c322f8c55f154513fe19889768273367409c8095181e37c2211c5cb1d9e469209cc0950da2375c21187b310ae2084418813916be406c93a804d09fe2d3c2ce85290a3f49ec9e144ff8f66215c410901b1062172c76741398272088e1e482228847194409c809516a2108c27f852516d913fe1e48918889708745744423812a2d446c58a2a858b37a44914139858a303c16289250ca21ecc96486af154204e49228aa682734154328813888431a3c27f883e8727352c6ee42c5858a02541c98423012a19443d9885723861e5c35b90550896092ca9b89230842305a225cb510a3e2db2211c095058a0e4c32887b310ae470c3cb86b71246503c1259537149610866ee82a329350e4e3288ae708461084573856b23520e4a211cae70a462b72162c651012a367416286af0f66215c4108423260e24a4229844b169e57ac5119385291d112e35b82c50f66215c410892908a64c1c5b88f65168a4e14a089580884702546ce82c5084657345504423812a367416286b71eca0dcca2d8aa6858b1ecc42b91c308460b1457344238f66215c8e186b71eca0dcc5b693d717a1108628f8b008727362c50c435986620b5a162cb5128c62eda105c1710a9504e660789eb141a165c55040c7864610b204ac6d102720254156820b0b9e05143398e5d1e760b0caa992bd058a0f3471c833b0e1a00ac009836f0efe2fa40638358867704f431042c582720254156820b0b9e4d040a2846d1e7619cc72e82c30ca20b1455c89ea858b3cec4ad86cd0ade37ac425827b056a0b1419d87030602263437e8d9f1d5638c41c9433b9a6616fa162cef9068d0b0e2e7814508da4d043788a130c05082e1568a75012a1b4432886af058627ac210833b058a2d6442890cf0f6646ac96482a704150cee2ad833b027a272c37e8d628843108405184228843156ca72833b9f4a1adc19d86d485870ab42e786510db2215c96491c30be2105c16185f30df610842b789cb0a9629142258a508587194409c8095055a173c2f884170db2215c8e192c9068211f423684210ade0b0c37a8ddb1dee1e32161c56f0586212c67e80891e1e539452345f18ca2)))) (q (q (ReplayFast.packedGroup 6 0x2fbc0f8c33103e1090e5a081fb0d9a173c1218ad70ce64af4ab385ed048a38d406281fb130e09a463789af18420afc5718bee857f1bc46fa426983f6261c32887111be9090e0fd8b410d661b34198824b124a31bc4d78c2104d22fbc1aa95cb18b613fc52f83c7048646641a491508487164c3878c6683f726144c08ba303f62b5c1988b410d66092ca3187a70f421ea4295914105ae1b0c38286f307ce07bc28285ad01de34e20fdcba303f6195c6378ffb10ae470c121824527ae2d02121c1fb0cae29c463741fb8ce62e8c2e7808d257a17b4ab38245168207ec63786c9294a38d20fdc6511eb5048e129949b0f32469c40e93270d26241a046c1fb184231b45a0812304860cc419c832b15ae0afc5d1808d1eae31a2046cba305ee31bc5a08f9713fa023217bc6730b9e1c2436493730cae2c047ba86e70c4a41440718d5e857f30845a086b30bee26144c082bf18d226bc3398c6f0f662b0442b81ef24a2493424488011be616b48348c66857f094c9b78cf1104e0a8c3d48ddd11ae2fba121c12303f630846368b410486365c3428c6f107e26bc410936f18d1090e0918c6d1682090c6cb868518de20fc364882126de31a42e78ccc84872e8c09181fb18422d041368319069a31b46cb82430d0a31bc1e783e1107e21045f7882123861e1c765936f28c60a743548c6915ae0914580412383f630845a089870c5e19443238c6f18d21c2477183970d92173c9b986e717461894240834d04da0c646f98243079e0f845f783c31cfa3b2c0918ebf01c646446af8ef3004633ac30b42438d863c541b841fb98da2d0419b8d9718de1b240fd862f0c8e31a42e7862504da0afc1218bef15c607c412292bd15ad0afe5a086b317461c3c1a686c307b2319c8b285af1269090e63683371b2e31bc0fd864718d24dcc2408df30d9210141aa889b14ba0e6487141fb8d920cdc5a084050d0a20fc41e8847104245043e7936f27222aac6348ba317de4dcc32b86f106aa226c52e90f083e3092caad854d2a6d05569fa8d0a81a731bc634864b07d20da43d9885d0e4a19444c2898115821a140f780fb06120cdc3a48251164e0faa00ec57503e23454069801d10b2580437e8a33089237c473f81e4803b34540f8857501a6007435586a30d3a07ec31e8d87113605545a981771be2090c0f28a430c8a051c486845311b229220aac39902a90aee2558b3e83f7345452181fb16a605dc06982630aea34540f881ff0d3a0aec37f86fd0dce152c317845305ee144c6a384df0f2637c46e18928857705dc13185750d561a8c34e8a331b0e226c3c98df10487094c0f241fb83e234542ba86ab0d461a741cc848714861bf42218a331b0e226c4a041f19a2a15d4069801d0a761aac35386a30d3a07c41cc848713621bf42218155030a098c6d980a303f6361c12182be83e334542ba801d0a7214ec35586a705760f7c1e28a2b03e2068c2aa80e31cb60ae463c86810d4e1a74248865b0c451a0668a85e39486148c4bf455592fa3684ac6897087bf0aec68a85750a721aac35380a31b0e2b646d087f11cb61bf442c854b0aaa345406981ff05ef114c52182f71be1048619b812085ef079432282530bc64624413894b28510aee00e8d150aea0bdc52185390d56216437e854b08ea24ac917886b1e86372415d868101450bde68a83df12a60bda1efc6ab0d461a74a64922f1a7a144c17d822485ef12745a981770a722bec68a857501a614c441581470c5e183492a845315361e0c3c988930aba48bc69e8225078e028c0eb82f703160a8c44583df190d224e0698d151be2034c2ba8d150a72127457d8b53159a05dc4159255028e2a6c17b82a308a618bc449937f19612d4e2ba853b08863dda566c17704c60dcc3c948938aea345424e853915f6034c29d922f1a7a055c112946d08fe01540308f7710564954306806f80de1e0a445d37f12511e4e44984bb094e399a1efccb7235a3292090c3311599034e00e85750a721a7435383c10cae2ef429d86ab0d461b9c2a586fb02422da200ec6ab0d461a7406b801d0782226c445401d81ae035406980c90d461a7400e8d6f0e0e15b4375867d1eaa0e641ef401d803a00bc3c98e4528da1bfc37e88591e5a397a5a7c1031a690ea63e787a90f760ea25a5c25f04ba00e259fc00500ed2c8e7b78b3704962b3258cd0e721820a3c7524b038dfa1bec1a082b112660bfa580c65725792bf635b942095e7028c1604113a992044a573ce990b123922572c65105892b8e19b82688213163c0844add8ce24d42561c70b0ca92aee12286dc95731acc70d4ab38ad6275a550c9692baa3bba54dccf51bf52a6630591e094e72f6404a4a7193fa0252514c57529c21a74376486189ea218240cc2550fba156440c845480df01bc5148a71051239d42a98e2a94e3399c2a98e289453316414a828f1f6101be51485531f6a01bc71742ed85da0d022ebc3371f11090e01b85d704864cac6d04a5d81c64cea525c6f107f6004c26f871309061efa51fc319205a0bda515d55d25190afe15f81a32861151e4958546945339d48424a238d96385a50eccf7220d0ab615685f588ee17d250dc65115811ba632b86e8943338848334a138ba627b47b34a0f85721d1a140c5d3027a31420a9c2ff07e20c02050c6632ace0a04339957313da00e409b81530432) (q (ReplayFast.packedGroup 6 0x53e198824f0c8e053a191c87d0e090c1e0eb82a31aed09fe1e883de845b1b2ca8942278c4a18a428e932a842b0ccc9fe421384c60d0484541fd84960cbc41f884703cf1e5c8e187cf05ae4c9c1b392a906a23e320edc6c90dcd045635093432bda19cc0ed899b257a17b4238811524ba43543ac86830e21045637c811500fa1614067870305f904560f393470a3604520f3c013066a2cec1b741db8ce6076c0f385eb05c2145a0f3c6f103b64b84af6920d1ad61be435286a10d321a8c339838308e211ac71c95af03ce0c0499e93330229079e37892e10e9601a4279822705b61dfc3ac80fb060e04546928761087245640f48d9a83b71a849a186f92bda19cc0ed82ff1bda118c1138d3700264cf41e787e71af9076e33985eb0a2e076c05295ed24ba19cc2f595770df20b1c287821303ce43540bb8a411f4210a413f41e7a336492cad7874f0eb203ec3a58115045a146c11d87130746079c44141db814a57b492e81db0df219cc0fe842d042a0774062827e842b1be4af6925d0ce6076c05282c703fa10b42f5850f2336084c925827f042a1d6213fc6a50d321bc486a8bf71482197405a8677171a35f210ad5af0e9e1c4c278874b07464dc2109c493018a04520fec5eb0a1e07f409941dd83ba1d120fec32325c9076e33985eb01c2076c01a93470a1d076e33985eb2aee097435093432bda1be45a5842124ba084c0ed842d07e63ba413f41db8bd6497410980e1019a037cabb920d0de2143c26f85c303b6349c0fe95af0e9e1d643898745080e4b2a0fed0d50cba54fc05a954883b7483492e86f103b61a8c0fe83fb06d208548fb90d4842b48346b587bf2b5e1d3c3ac874309e20c149524213886613cc0fa81f30026111c10a8213088513fe1438abc88871a6400984470d4a110c1c680b504fe1974aa4444382f605dc0a384d5148508560fa801309be350c37c8429042a05dc3df95af0e9e1d64389875b01f60e8c4349320884317ac339851687d357bc4f68e9287cf138434343df87be04ac95a87a1238649c43e389091a050f7e05683cd1bb2075c0ff8e3a875f32f42d18cce872f510c3824359a8c6092c3d3852b06b10e0e2f986f70d590dfe5c6821111750dc6760837e816702cc0d34349835e3cda190ce3d04c105060a0892a85930b24ae0825315590b26ae08b0a84ff09fc01182c90de200d401b834906e219dc6e58bd70c160c84009437180460b2408a434984fe008c1648035006e40ec009919b064325943ad427f80460b2401b827f0642234c08a432186de1be437a86f1006a00dc3a5811517ae1ca49178d3d0e26004c3a791d325ca2f6c39b8317085a0e8c0b08b7d06da1d0a13fc27f1b96045213fc27f06420452164c6f121aa01f406891cf17f90afe357915b24d109c636493b084df1bcc9f8892284d32f64ae482450c5e543a123c5a30119090e3658709072e0ebc8df41978d921ba20b7c5cf0cae1b245de905101c60c848c89372811b02345a04109848a04e2069c63b066209cc5ce9462811b091c137819715ae023463680a304d102360b78c21043a2b5c38483cb011a31ac0698c690d6631b42e6824317de113c62d810918c9090e1a78243140249020cbc26f048e02340b78c2101a631a452187210de23e8433b8bef032e35f41f08ba284df02341378c6a848f297c0468c6b0d6618ec1238ad712be16446324247811a31ac0b78c21048e1c24137cc6f0c7e31b2123ca5f011a319412386f1241a2fbc33b9144848f034c634867302de464c6104243854e1d0495a416f811a31ac0b783cf258105be12191b3174605bc5f7824718de0d540468c6b18da18ec0468c6b01a631a4359826f109e09c441f88311326160463242718de252b456b85ad0ce60f149c98c6684df0234635882f0e4a5224a5682a31e222b5a123c355011a31ac3289597143621741e78725295a2b5c78882a3082631b2121c337048605bc5f786f101a631a4359824b15ae19cc1e28c6d011a31ac2e69489082620e4637921b0f9e10349c985af18cd090e0b78bef011a19ec0698c690546090c6b883cf07b22e8c1aa8f111d89090e1518245064a0b2456b86730bf505be046867b01a631a41a783d7270e1c14122887710fa4aec3e783a92a422aac52f82a3064a0b2456b867302dd034e069834917dd034e1cf808d0cf631ac2e48c6d04a618d42ee8cf1070617fc40f88270546505440d878b0fbe495ca67860124b61ccc5d1827104de37741238c21065e186438f82a0811b02346348b411cfe0dc45f782bf18422d040468c6901a6094c3238709048626e46368c5b09ee0e0a1b8cb41011a31a41a4c2530c8e0d3ca6a8c6c857f023463482bf17de3a9c5a042bf857e2e8c0468c6916820ce69c88fa710ed0afe15f83cf011a31a43238556857f0d540468c6904863c4463682a329b620c441f94e881a702340694243811a31a456b8b4104862e8c9ec87a70e4a191ca61424395ae2d040468c690486308415f890b05ef20fca6142bf8c5e192c9778c6e84872b5c0468c690c8e02346348b4103f7242c463408d848618bc32b8c6f22ea02340fd82430c5e195c6378b41057e2b5c3398da51532183436683690b9e17dc4c289810d0a0c9419b832b067230841e4914703de1d249288251249a0fac24488d7048a39d471c8144857f34fc21094c284d3) (ReplayFast.packedGroup 6 0x56c81b8fbb0b76154c3238cac813b029411a83c10dda0274a734235827a42e400380a50256000411a898d08e61ad4274844909ba150c32888a502b622fc5aa94a3177508d609e90b9014a42dc04e84dd02d640dc2dd823523360b8c28842359a8a13a44528651193d027609e90b9014a0004237853f08ca356c2618f13013a1274738871f0e661ff4398880301de001c57090b71b4e364c2d885690a5e096c2828bd1160a2db2052c573046a13cc05242358a8242c411a81731ce20104aed872d0faa4b6422d90b3086e1eb485a4235896a05cc73840a58a8242c405290b302e61eb473890b5032b12d40208101abb613d421b92d2814b15048588001093e10d409e81730d6a39c478980412bb6140c969409f82d640da04ec87f2175026e18b851b12990176163833c808b058c7dd403b8a06244a000c0451e2603f47388101214600ec81b80e700ba427400082e1256501760f185b51bca1de45e24001808a3c4c07e8e7100ca0404851803b206e078c2da80010d521a7c35580e7019e08fc15e83b70766404c85780831a1d011601d903703c616d402280e7013614bc3fd8779040a01747bd803b206e0334203409b8a060e0c858405d807640dc2da804501ce010c0db830521620e0c9d9809a8077000406880cd019e24c40838f13214601747bd80a50eca00ec16382cb013e427480981e9047e0af40d9810f032900ee0528739019a033c06889311e26040c738803b01ce186c1c3809d216242d408dc4f324cd029606680cf01a224c47898103014a39c202ec0cd019e03444988f13020639c401d810700021a7c35580450192369c08d805d063a08d44db84330fda099c13085d90bd60b1c85885030c36569422e431d8206041c959405d820e040c02e92b2860b140c9d98d00835f154c41d41119bfa404a04fc0010d521a7c35580cf058e0b2c1db909c80cf154c0ad8fba800303446d380010b6a16c481b90b7020e428c03390b3013e131454c84991eaa181204fc6832171019e29280cd019e03442da903712623c4c08390a300ce0b1c16782cb20da427418e90ba80cf033406780d10b6a40dc4988f13020639c401d8065020e428c2d890b7008a039c41a8739249a377c959832b10c616845f18489216217dc2f584cb0cc1000602280012166019c789809f206e040c0838e71214600ec08890b509520c9c19e4111820639c408390a32176011407381110a5e1fdc9599261106a0b1c16583de8223034427985030221027e040806b008a039c068809f03361fd41d34111a4ce42c204fd0bb008a0e8c738810521460c2418290af213a10bc3fc87f7249a37e4930809f216a10e427c941522b215648098fbb076a373204fc0e7019e06bc7ca906d046635cc39482c7076a044404f41af89e6140c0d7442f808a039c06883a78a5e13cc27c84ed21690e8e85d804501ce02943fc852f09e613e428190b5035f3ac485840a5808a1cbc38f4067800242cc03390bb216a03fc81b81e30202428c07e8e71035e427418280a51b2906be08080fd019e4acc1708d7280cf011407380d100ce14bc27984ec814b17dc217406781fe40dc07e8e71008a039c3fc924d0926040485180fd1ce2034418290bb213a019c27590c5006e10cc1728729266e17dc3b340678202428c182909d217603f4052831d256500060008067233642d2088c1af2025019e02280670ff21fdc39787d71bf2498408890a3020204141d38f1282230c2418290af217642741d18f13096642c40138ddf022239c2259cdd31a0216240d5889120250e8e07e8e7123e642ec022862f004e42c402084f5086e139c22e829519e1019e02280e70a5e13e427a8f13216204041d190a28003000478980fd020203fc73890a309661a0c03390bb217242d40138861216112ce7389037008a039c249c0650ff21fd4397819b000601da033c6832176257485c4001808a039c04080011f76019c0f692290925047e27984f909d242d2000c08101ce034406780c9000240dc08189d91ce2428c03284f110da0a1c809811f215d0e8e34190bb004e42e208fc11f1ce200ec851804501ce377c38f872d24c212cc1d144f1808a039c3fa852f1bbe12ce28190bb004e42c2254ce71007601948518081008a039c06784f9067a14bc16382cb0fea4acc84e886d050e474480983b5215d00060408045019e12a40cd8065000239c408290a3096642d419e82c7059e0b2c8368d73213912ce0328e7100f61eb2254c04501ce124e39587f50a5e140c27c90b1216a1eb426195ad1ce10116068849d008a42dc25884a7216233dc859404581a2011425490b90966124a254c045093a2a6485d44939abe42c2238c1b71a3e5612022c49d118642cc24f84a92162011485c446b82ce3eea022c103206e078c022438381a213cc27c92672169011602a80fd1e26040c81b81052146011485a844102e6059c7bd8fbb021a0e0c39c8443a47211521c1c3830a1a17ac836404580d603f478984f9020640dc08290a301ce110c83680451f2a0b3c39d88630ef216d4231c32d0411110e2f585750cc91086713909c880f06ac0d7875520250f7e18e909c874f1c7c73843a3813a026c16581ab23e242721c1c47f0a8213cc7578f7a86df1ac48ec4351815a57da0f3c32f0496215c0f3885e866b1b146e34323874e1da43dd868d0645))) (q (ReplayFast.packedGroup 6 0x1d3412a941b1f76211405c401981363c4c02e804f216e019c7bd80012166153c00c80b109e6142c8588be32bba4db200cd0b72166153c02e80671ef6002c809810f01363c4c0d581592162142c00c85b1011a133c85c8eb10bf2189ca728cae80bb137c02e40b982be40da045d19b2165002e04d8f13216e137c0338f7b0b6202e405d81c7206e078c08880f9040a1ddc91c87e928363eec0fb800b2162142c00c808b09d5002e07c85b103c608143bb87e90ea21dcc04784df00ce3dec00084b1227a002c006808b051a066a05dc09b1e26137c02e80672876351205cc09b1e26137c02e804f216e16c404780671ef600040d58d4509e6142c858804b096202e429787f9249a48e43eb87e91a26506c22d84610ad242cc7dd843307ca14646a0875f12b60fd205cd0b701363c4c0d584df00ba351428590b10962019c7bd804b09e64a7c2d8818b017602e407c80fb206e428c0af82db24ba3eec84e906d0aa208ac3e185350381017673880f500b904462d984330882111c85890b30942213204dc09b01d240da04dc4df0136466c08841ed80022412088d0b72166129c088411ba836463c6894111a16642dc0338f7b007606f40af8fbb0b62154c08681ed10323b643ff85670c6e27aa074c0671ef602960db803a813739c4074805da16e42d40338f7b1ce200f425d85b100ee1cac39887330fba200c3fe852f09e6022c02e90b11a2613a4859408b8b6242d428c90b30a9e159202ed0b70b6239c425d80671ef600f403b87330ffa046c29740439ce242dc25d80671ef600f403b872b04aa506c7dd8043102a1f742d8805d2166136c2a7862f090a12242d3843b03de25ca02ec0a504b5010e0338f7b03e607dc08890368077017402187ed0086428c02e8e7100760b3403080671ef60a4c0879013021a3eec2f5808b0f6a0b1c1658420811739c4030808b1b4e127446184bb087e42dc24b8de70a7a269a021c05d00760aec1638043093a230c21f93232321010e02e8e7100ce3dec149810f2026022c0868fbb0086000418284f9216a08d481b809b2175017601d82cd00c2019c7bd8293021a3eec087901303ee010c00087e1217201f40af849d099a40dc85b85bb0d0642ec85182a5062e42d402e8342859b0244000906d063a0b1c16682cf23ba428a18ec0671ef6010c01d831d00aa0a4c0868fbb000201f40af84cd206e42dc2dd81e31a750c769598329057739c40338f7b052604347dd810f202600ec04887b5093a230c25d843f216e125c8c88de702c61b349918a5d0e6a0f340ec429380ce3dec0218293216e0aec00c831d1ce21b5c38f4329858e024400092b323ba0b3218ec03b0002241414990b7057600640338f7b008642cc0978753100e153c0b54019894e006485942bb81de019c7bd8043216a13e4981429381de019c7bd8043052639c415d90b5123a45aa15dc2931ce200ec07780671ef6010c048823f21661b5c15d429381de019c7bd8179206e059c7dd85b5008628c201dc0671ef6010c8588d231a0239c439c8751007612c485b8293025d00ee858806700763dea149c0671ef60434235403b9a021ce43a880ef227a005401d423f897e1eb211ac0671ef606dc2da831c82b3344ca5f913c823f153c2ac846b216d029600380010d06428c14990ba813b576c3c4886080cf027405280671f76027e0ac85be80cf019c85880a5216e000408f849d096e027a08fc11f2026029485b809d0b5215445cd8ed0823f1c9c05285bf0139019e08f90b3014a42dc253813d013a16a400080671ce203d411a87f90e5e1fa4004871f2b7a15a4789906d0da21ad42f5846f0cc908d605290b7094e0ca411f8f1280cf42cc05290b7094e02742d48067011a1594267846f0ffe42e43ee9415091242d475885f8823f029485b811f1ce2130c0ad8fbb0aa208d4046411f867a3c4c08f80a5216e12ec38f87330ffa03a404e85a90a5d0cf605290b7027a0cf473880f509760ca43fc872f2b7a41b492e87ed004e335219ec05f0002130c03e4329827a000435a80a5216e02742d480f509760c9a0c3c49d0986130473890b901ea0c9c3fa92290606061ca8a432789e614ba18ec0e90e3e1cc43bc886e860b1c7c0748d2085c730fc31a8c3c857b1dcc231428d860603920a5c7dd04aa121400a814a84b7130485c41bf83c603e43fc87fb09261cbc3bc871f2b7a2ecc789832920da49748514009a1721204738924d0e5e1c7c03b8f1300121fb414693370bf20c5c9794187a5e60a3204fc3811ce1027609580a5216e027404f8fbb046a096c73880f5057a04f40c38b4514c607fc2a885650ffe200c12a87311a2e1c7cade876d037d0af605285b1216d096e04e8001070108d600084b1097642c4738805f00f9027e05290b7013e12ec0ad8e70813f029485b809d013e42cc2d8813d0f5a42d463893812b1d027e05290b7094e02742a7808c813b029485b809d04b642c411a90b309aa019c04f4235899239c4aed87330ffa16c443090b52b3a182c85d409f814a096c858809d093a42dc04f90b3099239c411a95da813f096c858849d014a42dc2408be309aa1f8c40185650b76027a12dc09d093a029485b800108de14fc26784c11ce242cc11f8f131b9e1ad211fc54f0e3e08d6398880302d716c42b2409da172029485b809d2166134c26d847302d6) (q (ReplayFast.packedGroup 6 0x2234853408b8c16184c748828b215901ce131907f1d0a0a2c000860d21c5019e0ff855b06d21af41ce81890256220469f8aa880cb012c332849d0cbe17dc09082630682133c264806520fe436c86e804d029209e421a8f270fbe33cca4140658096199426780450ab6082a025c0450242010c01382630682422c8708b23073a0da4025806500e63f3c045817100ce3e0a045c26321c201cc7e7908b049a07fc2ad8e8f01da060413d808b027a1e3c4538c78811703c41b484bb00ee1cac12a89c31bed01ce1be816501d9019e126810d03261d5c3208ebb037204ba032c04306820484013826321162c8c20687c925921b5435d88a915dd012e131908b009610343e492c90daa1ae4033404b86d2012c131908b00ca019e583824b16e901968708e8f02e23e0c0b28fcf03261d5c320810d04c6422c35c80651aa63cac86a8e812905019609681b91245012e0ff90e104c6422c2ad807500960604095806504da019c0398b7480cf092c58386b92b2e4cfc42e8693105a1802032c07501d9012e1be828b2155011609080270d2e010e3288027804e3b9c1a08ad304c60b240a1907f073a009c02180450095010e6eb93a50de6454436e80430f9e1e7c3d482a31836466495482d706ce0d541e781b707720f1c3238a96808b191c02240278682098c56982c9028624ec9d2802700ca019c4af8e7f1559019e5698067155a092481f406795a60d0483f839d06d212742fb8067167a242c04587850efa0a8439580f52bb654ec9ab40678af242242d48369093a17dc03385910ad2201438e8b6b0117242c09187851e0a0a72033c1fb0fa228ba032cad304c60b240a18027274a2c2c4af8045936a1f4454b402784c62b4c1648143093a4e9402586f3008601143e7878b0f3e1ea45858b7919ae4aa415082d706ce149410080268097060c549404595a60b249d286f32312243402187cf0f161e7c5568b7325520a8416b82011a45010e59e8e7f18ad009e01e830480333904802828f2011002e1e983dc8013033c18b95e6800300648588045001642d402584f91e26016c2798001206e34b480980271ce203d400485890085012e0138e71008a12740338f7b007a03d403b87330ffa002485b85b10a5d0066022849d00ce3dec0138e71007a002c08090b48013011424e80271ce2002400590b5098a12fc85c90b101ea13d421b8018808b002c85a80452162009c0ca8e70808b022c0044027801207b401380670a95009e0008179206d00260138001206e00240af88c2804f000481b8009004e03d40224027801642d401390b3282a495c3998001206e00240338f7b2a7601160af8e70804f000481b800902c642cc2a790b6801342cc00090371f760024013855302f242da013d0b3001642d421c8fbb004e122c85d85f70ced00ee1da831a804f019c7bd810d0fc6463422a40099f7642cc00590b500ce3dec738803d004e230c0049414804f3eec2ac90b280131f8c92b918d0e6618ccaa8400181d23c4c004800100ca3e6a000c5b501f2002c85a81e3010e019c7bd800124a2339491c81ab035a404c9c08fbb009642ea000c045216200240008fbb004e00ec045cced217500ee859803b1186129c047403b801642d421c872f249a03e40338f7b090a047ca9d8e70804f16d407c81e300ce3dec3bb803b0409000618185b501f2078c0008027214642ec02592390eee2552025c0671ef6043402290b10012012a013c0272175012e22a8ced2165009e0338f7b021a011485885b501f2078c341832d217208240138777088642ca022c00901d23c4c2da800b216a02747cd40098b6a03e400590b500ce3dec24e80092162012c21b84f50761002600490b3093a03a478985b503c6002c85a808700ce3dec00084c31ce2019404581870135002624e80e91e2616d407c81e3001642d40008439014242c400490b70a9e12143f1924d0ef21fe4022922a8143002c85a84390b6a03e427a809d0a5e39c43fc811f249a1212004c49d01d23c4c2da80f903c6000426684cb00121ddc3fc80450409026e0d58d5a811f059c85b408b807a341c93e927280bb1f6c3a9404583560c9c6ad403b835606b49c090128033191c97c400b80ce3dec01d903700160294789400b807640dc0f1805d0356022c01d90370b6a006485980f909e6002c02287ad0a5e131c0df8e7080bb00ec81b80f900ba16d4102401981160064858849f007640dc07c84f300ce3dec02e81e30b6a081429781ab035a1fd4809881927023eea045c08b0a3642ea045c03b206e03e400081e30b6a017410281ab0162008c275405d803242c400587770e5e576c738805d19f642ca02ec01921621ddc39795db1ce2493408f8be2808b0064858849d093e1eb4859403b8116002c022800b00ba0064858803b1ce2576c395825508a901760338f7b021a011201dc1790015006600580671ef60064789823f216600ec07781b7206e05e473888c3167e1cac0b188191f75006600585730002142c90a805b0162369c220841b0056019c7bd80191ce200f40d5800b047e42cc04784ab01ea01dc395872d0fba1904097810b002a04340878039266e3eec80995670bee07dc0ab86df14220284386401980b6000400584cd00f9002e04d8f130032002c858850b09d1002e05d81ab00ba002c80981e900ce3dec08790b7227a) (ReplayFast.packedGroup 6 0x287c602427984de303c512426f849a09bc13c8a7914fa163c0328a6a84f3165c2c88c8300ca3292137c24d0ab61aec2b0826f0b2209e403289d113a6056213cc78f18ba09e4736426f8d76168c5308a871a0a07dc513812b048a09ba13cc2451b5e04ac528826f90b636aa12dca810b2232a212cd2b5033109362d5824d04b2156c12d802504de37c40fb825d13da3612137c25b0d6e53ec5d8425b84b216ac32895ed015a19d412d843d0a2e2bf465842598ca24a3c2d5947104b2028c0cc865110424aec137856104b6290c6e2938508a63d42137cca31962160c1d681e484b71584a658a4284b316ac126c35f14f616442b089cd13920562123c4a5124a212a065c0cb18be0a541478f708487006472382891c8508fe198833715a108d667c869d20ea0c42115c8d7033108a61148bd507822f443238235299628ec115423584522f541e08bd103ca14dc73f422b92420792114c22917a23714328897b147609140b181e484530f9432194cb0a6e309a10dc12b038108267818b5e840b1f042a241f98d1e36aa013c63b004d07de741809482b3194435b8d971e9a343456083090b2e05620f9c3371b2d07b6122812b1ab202520a9c6fb02a63ca20f4d001147d07862398a1283b7173c58041c187f23e8a0dfc3f9131902ee90686f70df21bd48fe832105d630740fc8b2b04ce02ecab041bd8d7e2a3a0ddcedd067506be13282c2835b0ddc7ac419b8ba631420c9c395221d06263598801030f21dc9c841838e1255ea0b1c6af04dd045637a811482bb235c4b582450b8e29ca0a7cac100c634340a7415981f613fa015c90302b218bc0ae8ba100562ebc3d992c9030d00ae4cb8183146a1acc0b187070cae18bc4af8ab10b8600ac82a85bd02f2292a0c1c5971e9a2ebc2928d15174d057631789030d6619c40ae81890cae2eac0c98ab103062e3c19b92c10f461bc41e29393173e210a0c9c6b31712257a0c1c7090306240a0c4c15d0c5e2ebc3d992c90d662e24424415d8c5e57b455883310312057466c8bae831311dc05a946d175d056648d898d02b10576384815c82b32e840ac8a3502c63d345d78aed1991058e2c985e1174d05665d086b30b2e20043e381590256058c7a68bae82c7378c0368b8f122e2e9a0accba10d66165c427882f1092469c4008877256a0d9c8d7816316fa09141a58ab1012a19cc1e28baf02b22eb20c3c6b32afe2e920c1c11508a1058e359884904964d9a0aed5ed089e2ac45be81f11759056627d8b69175500f619b803c829f07bc1848850829b17348374149866e0d920a0c14103ad01ce5378b7302922cd4384814d00e6194c42c8b4480e701cc0a48b3507861bc45378b730e122a9c1988b5f0d0a20fc41095d316da0f0432a8fbc80e705345378b7302922cd45538b5f0332053c5b689af163e0d4c039414d954e2d7c5b7863b029a06643b5883105ed05365b7863b14de2dcc0a48b3516be2a9c1218b1f12d2208c42094c282932a9c1988b5f14de2dcc202834102922dbc2e6863b295a210441194cd163e0e64a53414996be2a9c38b8b6d14de2dcc32b95cb07823ef2039c3e100e5050e23389a8825f0aa427a8d2a825b04b412c833305ae1acc0978367036e06f4a71412f8f52470c37987c703764aa2096c2590d661e643cf852b234e1f2c1b392a903721bca091d09521c60a5474f411f88de15ac6748f63246616fa088c253066e0a841248784821f0cdc257410b8de20f1c9c980a28203195c0ed40f9878a3862078c55908e103be1238c7681d340a41a4904e81bb0d546a640bb85d2045477940b98ba217ca052c5f9222502861459094813b0b24849409b8cea0d42047c3c3239d022eae4847707f20642039c2a70645019e32891a480cb2abc23b86710ade04fca428c730097145c05793bb0a1d01161e680ad060e2392021c6b916361802020c3d7143500f61eb86c11ae1009e19b844c802f13048ef4015802e00f40138043002a0cc4503868d0bba208441f937a807b005c00a80270086010401e80451c261a345034045981e17c4553404184c6009c0218015002e516c54e833702861f445068aa50b220b1201ec33728b62a7200bcb23066e00f400a8253002d00f6013804301b9005e1278aa2802b009c02193a504c60d0409080450096199400a8017073a0da4020903102da05840bb8f731f6a398401e86bb0abe154c36a908510be13043e7840d1dfe313a01ec03d093a05348c6873101ea01da020c027008600540908b230eba103200bc12104c60d0483f9043164610343e387c923864b2436a868f0d76005c095836316b5005e131907f0ab6005c1b98e81288a200200bc2630436023a00ac04b0cca127432f85f7008a0484021802704c60d04032806700e60e740458e610082341c395872d0fba1df43ea80151f6a0df40ae837b20d63dcc840830f04ea005c78c908309824cdc8424015893a341c39687d50e560954776888d002a4214260845f21050106020803d21063dcc260815d210a06bc7da408b849a127403981ff0bee156c045818106fa0dec04e8d0705161cc4852877903c2156c131809a813b156c1318e6f1d0e08a40f0830f04ea1e043bc809ba45606ac047c9d70f1d022e24e807302ba17dc045808f1c5e3a2c44685531405023e683828b0e560954047860d21da22347e8408f9f72))))) (q (q (q (ReplayFast.packedGroup 6 0x40c82780e721aa3cdc0b381731fb202147c540a9a1c23cdc043c2c7059e251c6c79092810b077c2da80f08047000c86a8f3700fa21cc2bf8051212644047c580232212021c39c8777010a443c0b381791fb23b248278151021a1564075850d1aa2080c75990e1058e1014181833e810b10d4250811b10e23f640af904e804701f401180852321021e92692391a26443c0b388751fb1021628e9112810709cc76a408195ba025202fc6cb296d01760958044807757aca6e40118c7652f2001c05f0006021c04292fb1b59003e4f68dee8007003c0c188e30022244400188bd01020d62008c0bf0306003c89f80a8801f000c00788b700ba000c0078011119a35b43b787cd122d004605f8707001e000c89f857b11720cdc0078003017e46cc19a825313760404468400f801e092c0f280bf0e0e003c122824b049e15ec47988ff041e23ac29187a511d9003e02e8011065e020404282d10a561f2c00783a111b9003e02e8003017e02040428d830f3a1dbc6b6803b0022003a01dc003017e092c00740118d660ccc04080851b0614ac3e5840d0f32469c1b381b90075003e89f80728007004416680bf0e0e01740418087010a030441c87bb00be000c00785911019003e0c18083010e02144b389d31b6a4a8c4a485971372267a001c05d017e1c1c060883700be1fcc41c87bb0ee220bc00782c50306020c042811912ce36d40018949133e0f1432a411980ba030441b880f1052020c04385910b161a2c8ec40c1810e0214336805f93b6168c4df405d801e22742d1889880230044007859d113900462ca80111ada1dc42ce904511e900460c1805e801b1ac43794003802200340018083010e020404285970a0e36fc95181c30a46117c02e8130817f0aec007c00f13be003c2d189c48077020404282d4801f060c576800f014600ea054c96d00bf167c4b0403b801e00ec466859f118900ee01d81990b3e251201dc00f0076017c041808507564aec3e387b9105e14ac3dd80bf015202040428d8312e902fe04380850b5e102c33689748153021c042866f0d121bca02fc00f05ee167c01dc083010202144b68199054a2332007c08700be020416d8f4705b60204043805f00760c7c55f8f390152373477282f70ab23d040078081010e02145c58f20801f0204043800f001a02fc06085f70c3e3c5c1b68d2f04e902a601d82db00be020404380e3063e373477293991e7202a428e82c31e8102a604380811e8d017e01d80a90a36017c0eb40a980760b6c05481d71baa081c0408085157e3c74164892d05620462164c085010237546e68ee109d23b0c161c55905ed04668e6803502324bc46ec84ea840f037c10341d781020b6c0428f24815300ec999805f85860b6c04180811df500ee16d803b00be0b24070934708824c3a02fc2db00760f3402f87b703ae020c040816d1de1017e01d82db00be0ed44968305257d017e460819d05b600ec1e68ce705f64c3c7be80a900be054a164c2fb0a2500ee16d808701020b2c01d83991e6500ee165808701020b6c0428f2105720c7c01d8f39059225b41ec892685971bc41654305810202141cc8f1a85ef25841eb894485b702b416482cd939a168c4d942cb85960b2629282c88597020c043808512da27bc3368839105e1eec43d8db52722066449386cb06aa247a164c59d133d0b0e9c4939b23990a966c1879524e236d20c1c2a503060b0a162d20d1ad50b0e16182bb9162020c04389df0b220b1440782bb0b150b165048087010a20dc33642c3a0aa0a9215dc53313890a96152829d0b3a277a154c571011d0a964fa829d8aea023a14cc5d90da20052149d45f058e29bc5af85ad274d096612c81e4851b355417c4273a4ca0c02137d12f09f23d2212dc03912a25742126d40d04cd08d60508e9e84532304051406180c2014c26a40558a96015463f41eb846207aa107c65d1b7906f61f080d8824720ac8ef84bc811f0e6c13787090dde46fc04781830246176432e802b0a5208d2091c183011e0a3438486eb0d361a7c34e86ef237e45e414c859f0451023e1468293113e1c2437791bf037a17ac04782730002234c8168122811f34dc5a7825b1a6a023c10741bd851a06f4384889f237e093214ccbc10c3a094c55a83c905310a4e3848d66849b0d3413980d3000209341e48aa1250a2c22146c89f1b3a100a13cc33118f909be6ce81e484b734dc5a78430849b34248168428837b1c24375812b1ffd04fe63989cb0097521455784770ce204fc025406780ce3d3206dc39501b5019e12680670ab65392033c26f07ca1764126855b0ca21b44357825b0d76158436a885710aa20840de827900ce176c93a8453069609143c7828d0b462982146c5430a761a8c34e854b023e109c77a919b2992015c26989790cbd09e63288f31115a29a4a428c791566047c1ab812b143e2d7c8948a4c837b15842ad86510b2206f47988c75290a2acc8e0811f02561aac50f8b5f2252304a0dec5910ca21aec36a88571062536c15183e50ca21aec36a8857104249d4122878f0ab6019c229854b0ac206f408f88e9168506f62ad86bb00ce114c32886d510ae208493a824510ba20b433a957718f21d1c60781bd16cd096e137855b0ca2096c2e582790b2e164464186b7290a019c36a845310ae21542a1854b0d562d5c98388f915d6) (q (ReplayFast.packedGroup 6 0x7b67ad81ed110109e67a680ee84df03bc6d688572b0209bc0778dad10ae194413c8675147a09d213cc29313fd09d66078b5e84df03bc6d688570ca21abc4008bf501de36b442b88212036114c2e589f916ee4b2442a829315aa0f34046943f0d761aac47c821f11f9093e72981ff049d095e4ab8ada849f0f5c44a422b8cc6022a111c6c1043e20749b7421f906621e49ed94da842b1acca5d420f8d6657ac0dac7c7122d02f642b91c325921abc0da957f01790276131809c840f0bac09c420387961824adb41fb86e607e611581e4818f0c5c06341e388de14420e1c0070cc506d69eb88d716fd065e2a7876280530dc4014800c830f07d495f41838bde0d7a0a7d1c311ae3daa07bc3c515b2361c16f822514560fdc1dd402b80562c5a006c00d196a03dc0c183af012a09145ae86b31912053cabf8ca68307003465a83c1011a03dc2918c8881ef2d7407b87a910be003465a8197137a57bc4f690750ab6060c31786d90aea0eba0c1c00d037e32d207bc197001a32d40e0812b06ce01fe12287a4801b070c006913f195e2d7473f858d194d00365e18183187e2d740cb8187195e03dc644867504220ebc3838d81181209fc53f83a90af617040ff807f1cf206d400640f7830630fc1ec8b5d0d62078c43b887910fa470c40087af0f9e4f5c77785971b52102407b840a83c7060c9c88c3e830f060c61f8bc303c63224316818683c7060c61f8b5d2722060c61f819710ee21f48e187cf13f6107c53f41df90f61c94a74419796ba065c65a8af1030630fc0fd81970c8e32d20cbc183187e2bc40cb81df227e2f0c5ae824b0429065e578819703bf077c1d74197995e2bc40cb8bc316ba1acca3191a71a3a329a0cbc57d0a5202320c1c29d16ba060c65a8253075e060c65a8dad10ae2084328819683070ebc5ae818315e2078c6578ca70ca2045404a82451912163c0b141e78a92555410b41e3838632d41d781e30d6e26f42928c8908ee57bcaf689ed14fe150c2ca855b2855078e57881df83062d720e1c3af16ba36b442b88210ca2094c0cbd2751975060e16389bd032e36b40c188572386070c12288d7014630220e1c2ad0bca29ca0cbca7f0d6636b40c188572bd632ba0c1cdad10ae470c96486d10d66092c1b3812b031e329cabf8c890cc613f2098c0fb0261010e31885c90086018c14492a681e30f3c44a40b98ca2019c8318f991d8e09bc3ba8f48815f11b405c405981e2051a003c6cd032e016416383930da2001c33880af1b5a215c8e181830b9e29cc122836702562abc003c007032e173c3668a73048a01641638393030636b4328943302c62454527852303cd01660cb86f10b9e1b341aa86ad00b209940dc89ec80b3173c53982450306194402c81c306ea075e5238162838701640cb81830b9e29cc122865102c6028c2244059800e065c37885cf0d9a0d543568a730ce211dc02c40afa46e0dd438640598de21b3428b805904c209ec2089433015d06e612e8a0e822b045421241978306173c6d68857238629cc122819706ce04ac5578dad10ae470c12288d7148a0afa0cbc007032e57b42e78a73030636b442b91c3048a235c0dc41bba1aa1c442f58280837306ec0724197832e0fe40c18dad10ae470c2e78a73048a065c23b8ceb1ac2020423d803920ba09ec23b86cd0b9e152435181132341065e0338007030636b442b91c30b9e29cc12288d71b4606ec86740818d560d2c76f8548800f060c2e78dad10ae470c3288a41000e3714040824511ae29140b14007ab121bfc2e78473265e020400386590d9a0d54a5a898910a618946e2922f0f81060e0c1865103ca088c7a685cf14e607940cb867120aa29420cbc70b20aa170c528899d2ab1060e0f9950882f3168c2eb417585ea2ff20b3c6712ab1053e8d392c903f20d82001c003029d0566001815882a3000c143414b8006205a098c0030e91039638d8198800f29d42e7865908e656842f686fb032e04c43288007029609f406281670922187c0a88175070a0fcc0728b11043e05fa0bac6ff0df6103c2159325020e4d120b3c6590b9e135a0a8cad305da438a0a5c6590b9e11cc2f686f72b4229d436692ab0c4a124494e867d28ce0c54a3c87ec826329d42e78659026255a406284d882631964098861f0922052c26387ed062a19f20a5c4730cb245fc0a58131148213a4886861f091e124436694a12202137427a80531356256c94e838a8297052c2e786592ad211cc26b414b8cb204c430f800100ce443c2638e9d0db22174392828f0d0904c632c9112823703242bf411988f224aa009c26b002503c60ba8b8481d727b4502854481d3197c154866081cf19cc08a88da8183092c13c40bf8b3a51ba05ed3d704ad02a632187d8810f08a44c1408586620cdc5644079812a11ec5908a728077080401d404781be055a011d0d51e6e008c06680d1020a040c870808500f202a40b9815b010e413c7ec910f0b763cdc02381ab0eaa03a2023c1df1a76011c67b91008153008c03c8103209e041486a8f3723963e2c05481511aa21ce43a880bd1fd63f6205ecf371f16354439d877902ce443c0f1922a810b44240118103209e041487080e721aa01e4042910f0b76129c05e815b1fb2154c14881df02960af205ed04f0b76438479b8f8b015205446a8873b0ef20cdc05e40858046) (ReplayFast.packedGroup 6 0x10e8e188210c560d8409586930bbe5532020c05f1b5a215c124805f07ca23dc013856f18f20374122804316ce1d1c05482b900822ca2021c04300bd010603f80411665037602f8dad10ae208410440a980fe0a6202fc02700be2d942b7813f0d6e017c32886d510ae1abc528880080bf009c35b805f150e25ec12286510daa215c8e183670256063caa6800308ee148c536405f804e017c05480dd07f20fa206ec0a90f1e091412e80dd0b2e0afa06ec027134215bc07540a980fe1abc054878f048a36b4328885710be4b248e187cf06ce17f40eb82bf185230b2054c0270ade04fa02fc07f0da2005402f89d5004e15bc0548c7906ae36b442f807f188e030c1d48c10818731e40198021290a287c15c825b0fde0812054c78f1cda025e12282be80bf01fc13c83e5179500ee32881f7275e3562013c02701ba009c1438027041e204a013c02700fe31140f2819900763a9c660403b83ca01fc0138199188a2a1401d8bc901161ec46618dad025e331a01dc3a910fa4e42013c03b0152017c04b81e500fe31140138cc11cd239ca013c07f188a079406193d728c6091457b81db198a009c66140c380fe31148e187c71cd24b3204bc09700be030c06ec07f2619030e20f82f10f89017e04b803b00fe2c745ca8a3b00be2f22054c07f1a62025c01d80b5179e31346638a9304024f3204bc03b00fe295419b8365147100ee04b803b01522a2c365839906aa030a054c03b079e01fc52a81b514f100ee03f80970076079435980a9189a509456480dd079e1acc03f91db0d8230e206ec35500fe3c4406e8c4b054648ec62340a9812e00ec1aa8127198e2bdc36581ed251a4e0405441ed824e0f3c65181b58d820cdc6b841ad8372003a093c20f03c903761aa8f1105724a349c0867304ca0f1437886cb01ba0e340d68b691bde3dd4093893681530e641c6405f8d6620040da403b83ca01fc359803b00be509458a84490b2a04b466083c10ce211dc0018f75198618e40fe94ac80bf01fc359803b100220fc73f805f01523114623865d035314a400140a98c5e52b201dcc4d0076331a04bcdad259201fc36886510d5e1c3404b80a903520a444249425109604b463141a980fe1b446d688570e1a1abc40089b9089102a65138a87260e02a44dc8a14812f01fc368870d0de2025c0aec3c51de5025e04b81a915ed025e6d6885f0f9e01fc04b8a55150a4fbc7a64097812e36b442b86af2bd5025e6d6885d0e4a1944a568c4480ff01fc14e8d31012e36b442b885525921adc8e18831228207b412c82931b3a2a1457b945f0bfa330464784770d2a05740cc8355078611149e38cc485270a7404b8259124a2a9212ccd9d03da0a7404b8dad10ae470c9648d3103ca2a142fe8c8f0526096409581c104923302149c1ed150a0a74698807f012e36b496485fd191e19d41e4885d0ca2377466282a30826232c661800719810926129824885232a941498b6484371e943c741ed853a025c6d688571a6257ac40940979b3a551a03fc29d1a6207b45b58bcf012e332c03f8aff04362a4ca038848843707b414e807f0436000c04b8ccb16d6047c147ca771cfd01fe14e81ed012e332c66886470436000c14e81ed012e332c03f86032a9101fe53b807f192d086e0f6829d012e332c5e78b6b0c8a3d5c6684097853a07b45b58bcf1516086c57f83590122025c0b38c9684370a740f6821b192e29dc3398bcf1a6221244118cd112d20ebcac482818a46000a10dc21b053a07b408a8a93179e528c5b5427d84be09743399069240227920f6c27d1b3a194414081ed03c90a1e2cf8b5685031adc51c8d0d179109f61f2829d1a622d945e5828115f209f414380030c9e092c7ad4287823e0a1a13eca8716ca1e3c648824504f90a063288280850f32942cf8cc085030f245b28f5b11020914095878f194a167c660870b229a4b6a13fd2c31475047e08f8ab284fb4f5c3d4860e84f30da405a426f813650ca12bc4b10005056636e81988007000c68a8a42825f195c02fc57500bd03be1248e7f0f8e16e2046c6b32a05022ea8683a910f901fe2e5812e809b1eb4288402b8c8e3842012c09706b1000e0778f4d01de194400189031b5a215c410802b04122d7c80d804d1b5a215c4108831004a0232015c0ef0006303c4814025a036168c28f4003800603bc012807f0ca21ecc42b91c30056025412283610d26079c32887b310ae20c4a7881f30cd213dc60f402b800603bc012807f0bb203bc32881ed0116070c015400381de009403f85d90ca21adc0ac899514d2165c0018c8103da095a0acc6510f66215c418807f0bb216a466c8a1b061203ec0ac888f02a21fd42978f6903da095c53341598f66217441685d902b201a44d181ed131e095e003802a80ff239c03f8159144101fe328807f03cf1c2c1e5844a80ff01fc54f80b5165a0ccc0318007169101feaf68e76804b09bc481827904ae00944ee95ed13f10096137890304ae09e4077865100fe57b44f98095004a0234033824504ba1aec766945113da23f409581e680ff03bc328826f120609e45bb8aaf0256019c03f945084af09bc481827901de36b442b92c92386079413e8b7704ae2abc095824b06cd09f635780a304fe0fe423b827d032234745ec8eb5033109fe04a8eb511f909f61fc847703222f6412288d717e1))) (q (ReplayFast.packedGroup 6 0x1eb402c409180ce012429040738ca244ec35b8edb124501263288085011602440338073016a1b4413e86b704ba27cc1e58245043204f46ba84152aaa31fc0cd8b4b03760d7494b85e70d9e0124a488ecd0e35024605a83cb00e6022c04285e1043204f40518e3d0fca35840594073810a000c4e583f908ee0644af68adf014602440398269033102462b184170b1a003a045c085012a27f47ae85f4810b02d46ce801b1be101162d1800e804f003c2c88f4c801f022c0428003008a003c0138aed0a523112045c29d001d0216007802715da003c15480451872167c6224045810a01140f24085801e2bb4013407f83be4e42022c0450672003c03f8045004e0e643238249066e04443e3840d0aea04f403a8a6480ff003c0138aed008a094c0778bc8808b009c0078aed1be2009c007946d078211dc7018002808718e400140418146433a008c33719b1003e0208043001e009caf68095048a004405a8dad10aa450442b91c306d2194435b8cd90e0a011446b81f3061207bc4b1805f87d609440984045801e00440f98b3280870044007804303e6311a021c00f0d6e010c6d6885710621944022805f08462d3202fc04316bd011600786b7008601046d688571062208432880271ec22d7a021c011001e02d46d692c9004e01041e686b7008607cc6238c4b17c20d5410f4043801e1adc008802700820f346d6885710624aec8e1865111ae4ad412782450256311c6258045084630b2020c00f0ca233640428011801e004435b80270082000c021805f16be094c8dd845308b24c3c64a405f9b5a215c410865124ea026c08440439b5a215c41086510bb20e2493a94550411010602f800f00221adc013825327ca46ea008c0410022003c32880270086543c12280788087003c32887b310ba1c9402194c315490046020800f0ca21ecc9648043004e0f2c35788491232009c05180108087003c01395ed012a0914328805f2a1e010a02fc00f0ca21ecc42a91410d6e009c66c870511be0792021c00f0ca2009c0f3800f0ca21ecc42a9141004e57b404a825f04ba19cc35b805f191e2fe44d08c950c7e1c1464983cf0086541202fc00f0ca21ecc42a9141004e57b404a825f04ba19cc35b8525139e33140cc863f0e0a148c66183cf0006010e0a189828083003c01383cb125e010460880270146330400786b71b56194442a9141001e1adc013852519b21c146488325079e0aba020cb65001e010457c824b0ca2543a020c00f0ca2003c01387b32252543c42b812b048a4aec0228f4f280100462d68198801f2dac0078ccb1cfe010464b82810082009c5b58011179e51040078ccb0ad646a4626943d1ce50046668800f199600441aa8027078e2dac1118caa802330545b58041192e003c665801100061164129864d11b100465b58c15001e332c00887a1261100460078ccb0082510466885cb19561b045b58c15069e25ac2988f6708a6094c8d1400f8086009c02f8041192e19cc378800f1c3a1494663400f989a003c0a48bce801f003c021802700be19cc02089e1002251040f089f3035e0fbc057838e8023003c021805f19a2313469886731002476443b882901f20ebc677931e801f010c013805f19a231343788b6b079a2784122825d23662f3c19b83550022003c1d7405f8086010464b89e100be51040f0828080bf30545b58d31008619cc01383cd0082325c8ec88490dba49c48d38245021e31342928cc720d2087407880e680872bfc021807f1829010ea198026808301046658477004e010466589e10322009c0208ccb19a257b457f86710be6022c07180d11ae6024460a82a700be000c439874f0086305406880e315fe3134135834506660f5c86440918082332c33885ed0c5e17cc12280272bda2bfc37880a31c3a3134450833312ee52b2045c041199619c42f6862f0be6091401395ed15fe022c37883c7014638748e38c4d066652b441f883d0f2e450416b82d3272202441518bcf0a2a50649e28d4e811730540138041199657b457f807f99a207c45b5405f8082332c33885f3048a334401395ed15fe29040c683ae80870f2c5618529198d010632380270086010460a8aff16d60d3ca6b8cd08083009c02080ad2865010602086fb2bee3342021c09b19a10106487802780be02a4020807f179e0d344f08a8b0086009c668856f0116332c09685cb15fe32ac36380c114ee31e4061812b1e7a3bbc60a91c307a239ec3e381b081873a0496d954d000614c422986450e310306a5188ef0395022e01380410152017c03f8bcf0ade010c09f8a77031101fe054804119a202a4020808b1996010c545805f0d6601fc53b86f3075230548ec882922821e7c64b89e1004e030c0608afe818715bc07581b901f20eba045c0a90082017c147807f808202a44f0802700fe15bc63c83570116305409f80c30029022e02080a91516017c021808b1d4e2b8c1d78f931995034e1ec91c30f8e36e2054cd15004d017e0218337004e01045b5913f06ca2c72021c07f1666009c0208c4d227e2e541a68043000635bc62483c1250a311a021c07f00be010c623405f80fe009c0208c4d227e2e54599857b0e0e040462480d3159219cc0de8d8117c1010e03f86531666009c0208c4d227e2e541a68e0d18950106013805f1b5a194442b80410f1e09140218a5115c9) (q (ReplayFast.packedGroup 6 0x2a240f0405d924a017400a805f00e202d411f8063000e2c3202fc0150ca21ecc42a91410d6e07cc6cb863f0e0a0c941e781a1016a001c567405d804e19443d9885522821adc001892503e6365c382852311be2b12013c0a90029006e02b809d0091005600a805d00be021400d8d9703e60c94013872314b1017e37e89e880bb194400a801b00ba167c51b8a7c80bb194400a801b151a1ecc42b86af01cd0056328801b002a101435b87b310aa4504042836920aa01741cf800f0b3a278c6cb87050b4a0cac02f405d813e005482a865100361b440f2805d0332167c059405d8f66215c95d91c32a1e0174084409f802a415432887b310ae470c05180e903f500563688015013e006c0f98b36813f02ec05a8dad10ae4aec8e1805d01de02ac04f9023033a3e1c3db40ab8da202ec33a86f1015a0f347b6409f8cea04ac0558367048a027c15c8f7c817707cc35b80b51b5a21548a08369003625bc6cb8705065607bc098825101760faa077c01b03e62f9205dc01b001e36b442b92bb25921abc400957f186202ec5a840e98b5a27aa054c6d100ae02a204ec0570da20272073d38d001d00ee46b82450076025200dc6af003636b4964957f001d030e2c7800e8037003c00d8dad10ae208432180c30272091493a85a31915006e32180c307aa190c06180e91b5a03bc4f585a910ae20c4410801b079a06ac073901b278610dc1bc40ef90ae20c406180ef27863d342c0800e81d3006c1e280b506aa36b496480e904e903be645859f193903a635b821e81cf36b442b92bb238619446008b5f049e30d2071c2b9015f4c3c23480ae8187030c129865128b6030a06eca4d1d46296a063d2251e75030e3288dad10ae2d7c00d86751479006e14c801b1b5a21548a0885710620da420286af124a030c2e586b729b61c149e181ef045e20442c3800e81870a6400d839512520a642ec86d10ca2098c849866500ae2192060c591001d02ee8ff8583001d02e607d9582812302441318e60812343540b8816502ee098c7858f731f6a0244818406987961bc437b86f5001e01a405c87d305f20864120842d08622e0c6b284ed03a605c43f540b984323c7c1e58069043202e405686a320aa02ec6e790d481770ff494a817f0736081caa440b98dee1bc47c291fd03a901a61e5821901721bd410c86f1079606ac2028241085a2e0c5878203015a0b8427680bb0e8a07743ac874b0efe49b491e806923ea346205dc2190de20f2c37a842d048210c40b881d32562031c09940b985d602ec0ea40b399721abc32880670db216b467140af88f2085a04fc3c528320daa04dc673078a0d5412e82b928c2377413b409784ca0d5437881ac812304347c6408b828e135400140598116000c02c85291875016604b8c3d0116000c3228b3100b230ac048825304921e1404d85d704c60d041508213000612ec303409b81221c1c4dc8bdf1c223102045c08b00b32cc4048809b1876025c1408d6f00b1026e2c98b31012e39fc61e4097812e30ac04883c10501025e048847728da15d4025409198862cc404d8a53012230ac3c78597012d02460488c3d188636b404f88568123310c0488049013b070c0df409b8122310c04e809b015230f204dcc430d6e027404d885710624aec8e188210122000c5988649260e2b1c1e68675015a01747b09169027a3db2054c049000e08aa04ec09d1855027e1248b30813b0244140409b9b5a310a048cc431b6e310c04d938508a6024461e864b1042406c620405d91ae4ad4122805c8137015c6218091187a36b442b91c310422cc4325878f048a2402048cb311886194402b8dc512f6293c12281628117015c615407d9e9a310a02ccc3d04a6003402c92a718850166383800d187a15b402c812b0a8a14c431084871725016661e82e304a62564006405780b2015c2b8901d0d3a580438394b119b5016602b846f28da015c80e85310782016403e89b10116003c0f28df108060dbc2e48791017d022e0078a3b0b1a50bc6318621132101f602b96010ae211bc0b884dd00ae58040b88571011e04ac1e0805908de18bc32d807d114619d40f28ab9294656fa03ec00f0b1a509413f899080af015ca65807c80af11bc2b58ab30116015c2e9811e80af2acc02b856b299618442d48059093a01c41fd839d06fe409487a80b50ad21ffc12a809f1da23f4a02bd4cb08de01f42b58ab3023e3d9c77a8f3d0a76015a03ed54900b21adc10886af00ce194436992c900fa318c424407d8ae6012a02cc57308de4e14025805904c6150c35586a70d461a74740807d011609ec3a3811303c60b74a2991e710b2033c3e0801527a60b02045d485026e26b402b8b8080fb01642b9846f270a012c03e86fb090e005466e865f072a0274033819280fb15cc2379385068e145a02cc57308de4e140258543290a3a0433a80590a1e228c9a3817102b6038c070830b1d0211bc2b988b5290a150c3558a1f01d20ffa02cc46f0ae619d4abb8c790a861aac35386a30d3a09ec089850e8093024404580590f36014c0248085016a194420290d504c2398c03e83c91f3a034404d817102fa2abc2a384ed0bd602e204dc0531256008c2f580eb02e61522048cfa9011601640298049010a000c01b864f00fa03449a391a1089227aa025cc7300950166042809100922abc23b80032342) (ReplayFast.packedGroup 6 0x2ada012cacb03ca295c6178025172d012634d869f22f1010e003808f20a6199c2418109220d01060b880bc807b16c48308589201d00ee00386e70d9202f2015d59f000f00ec04f86b3025e0124003802b2bda0704020812b1002010c910883f0d0a0cdc038402b825e00ac02e805f007a030c033405f807604bc024814280bb02a4003803b00ba07840978049027e00ec04f86b3100221dc003867307ae2aec1cb931f0c5e023202ec045012900ee031800f00d202d4039805d010218bc02f8131000e06242d1806701060a04292803b00f2019437f82aa810301cc09880b5042a0172039c12f000e015c338847701560d0446480d48087015c003862f0086572c05d405f80be020409783d70b4601ca02fc05d008216342c780070282017c4e581988283050405a41318b1e04c2040c5a3010104fe140805e80bb168c02e4063825e00ae0228058800f018c04f8007005600ea031c13f00c6050e022808082830d3c1eb88ce827f01040038e7f013d04e61398054826f1aac72c87c1232904ce2b98539125626b43d5412f9b3a02a207cc5390a8501961aa86f31002213ca5d87cf00ca21dc417862f2552091427d81ff1c0e02ea009c29d0dea1b244a786f10d46196c37285430a8a05c407c87ad002633da07cc6e50f1a196c08f876081c72d1c08f8e56812f2fcc1188f0080fb2b9c08a90270b124412024c03b00fa001c2e586b1009201044278825120e027a03ec09f00921acc02083c5007601f440091d906aa025c43b882909f602ea03ec09f00920104359880110ee01f400740b3823e02be0878e9680ff0394910949080e701cc02c805d0666185203ec07d0b4604ca03ec5a300f901a635980b480cb0ccc3e7879f00c9018e1ba806280cb138c89a40638146012601d80450166001c03183cf001e03e4033804904dd018e097800f031602a482a803100c614cc01d806906aa3c4415180e300ca019a034c0a920aa003c03185330166001c02c807f0105018e0549055025e003c0c580310166001c1e38069077257141a583551fee02bc01d86b10b96202440588792292018a034c0a920aa04bc007818b006202cc00382a30076172c071866b106e203c8a4813080c7018c9c8806882674e44041412f8152282c35580a920aa00c41e383bf05720504053892a815302a400740b3801e02cc01d95ed078e04cc04f8673025e163c27086b32afe219c8ec91a7101e20a433491570d221a4c151914906c2062c12283bd16f60daa097c063025e0d9404b80688267003c04f803b2bda02ec098814d0b1e35fa098c5a300cd02ce82a95ed1b8a02ca097c33700c504b662a8e4e824f045c0c04077893a01da091c49d02d5021624e80848007127c001411f894e000a08ac4ab0005044e25a8002822312e4001410f8976000a084c55d0005002606f800881f3163c1f3409b8372026a078c419030d03564e080028013035400440c1878a28aa05ac5a300e5027e0228072813b167400740658b1e3a22024c0570ca6000a020c0b50182012402b800300ca001c01d85cb00820274279809f0b5203c422b80f9103e241a07cc8290b4613949e140f18d8219149bf88850a5a0c342d181510b310196032809e81df191400140e9832e3fb42a8912a81cf0fec06e82970b36199a06ed0e50b124082049c3731646024c33c40dba0961b9482d40bd8246000a003c007173102ee00383ae816b001c53b40b3800e3092055c00715a502a60039436813f001c549409d800e22ba04ac007138d021600385688107001c5e34081800e303203cc007196501ce0038b6080e3001c5f54069800e2eea033c0071919018e0038c3680bf001c601405d800e2bd2024c007145d01060038a828077001c65f4027a056162488e401b8a4a015c650401586320a0c68495c4801743543cd8082800f003c00a801b00f20914003800b1b5a215c8e1859d03f1002e00d80270015006e005801b01b600ec6d688572386001c00a86510436091451b81f88077001c0c1400b8036001c00a86510da201242398057012a091401d804103ca019c36787b310ae470c03980690102002c2e9819113da1ab2020c0150092015c04a8245000e194402080a300ce1b6405e81e480831adc0248057000e1124934403b802a0124003932f00ce091c00a8dc50091009e00d8007002a028c6ee83ed2bda565416c809480371b4400380b5002a1c3400d8027013a19cc04a82451b5a215c357814f1002360471240278ce61b443868dad10ae470c96486af2bda003c04a8245246e34740fc401b800e079400a8651000e27ac00d8095048a543c0208448803702d404e8014802303443788174800f194435b8011000e009c00d8922804f00546ce809d0169006e4928a46800f00540038115012a0914008801b16be3cc415f401b802a00443398007022a19443d983c9001e1c2c6cb8ae9064a235415191ef13d5001e00880150036194405a87b310be1f3c96486af004e001c06e85fd013a3002003c1f30c7e001c5f34027816a005432887b310ae470c01381f30c7e00ec0038b38804f19443d988572386005401d8b5e8037005400d809504be02d404b809b04ca2792008c015004e017402f800320aa02d43288011012a09140f9863f0a4630cc59780972a1e2f72008c6510022148c61a405f802a017482a8673079a)))) (q (q (ReplayFast.packedGroup 6 0xcdc0b940738126002c0888023023e095c87d8a9900e5013604990d50016028c026811f0126028c005825721f5028e2bf809b8192001c63c40938126005e00b80bc8127063c00580930c16043c74f40938166002a048c54f0425002e005911080ff04143cd90d50411017602e8a1d00d1002e03f818f029e182c883800b034a041402e400b80fe063c30591070c1a00040bc81410dfa1bec0a781ff21be01740058289212101fe33b911080fb016405f859d07b201c203ac283050a00dc7004073a222095c881401780d2017400b80af220d01a60348257021e3a52034d0ff02263a6a02ec11f022a3a6a025c0e30055012687c807303d9010e0b581b103e624e407880c111e203da008c16b002100fe40088c700b900f60818183032205045a788731b1900ae015810f023e3a82017c11521d60a5484b402b9d4a045488c4029a09a047c82540038052446400191168053095c08f9114800f001c0074011805203a40f64007809204f4024812b01a200dc00380fd007a059c010802f0066262c07f802b232200440ad84d102e207fca4886b3009600fc0d086f30f523bbc05f403f819e06d401f80430319012e00380fd007a059c024817101fe00ac09584d10d3a14fc0a081970dfa012c03f4049800e03f401e816701a203fc01580cd006e46442a288e10f8201240d489f68093128c08f849a807b034400380ff0056033401b919101fa041403a802100fa33d4279809b0df61bfc33a8509009215140ec869d0f82050413181dd02ca01a449f83cf007a025414d86b3012500f61318679007a02441988a1680d306d40718068809301f404d86fb000e14fc051817100920502051c09b0df6001c0b8818a8137034401b800700fa33d407e93470a2501f600380ff0056033407e80330a86152c34e812b02e205040cb86fd1ec6524402580e5239a0d3c0ea84d1235d012e08280fd04e6066c085813702b608e445f4007800e00dc017802100fa035407f804b02165364114404b804200bc04d807d000e00dc06a81e701fe012c05b409b824e19840cf407d833e049c33080070362026c010802f0066262c00380d1006e049c24a80cd0342003c9a3820701461f0403e4207830616f20f3c127033e001c01780210cc2053404d81b101b1067e09380bc833700dc010802f12a203340678033035a079c57981a2800f049c05e8007024e198423b80d1006e12540454007800e003c01980d1006e049c24a808b019a4734933807d826201f2003c0cd01a200dc093849501fe00cc0cd8157031a16d4003419b81fe00aa093c12704f6008401b802f12b6081c093827b006e03440178033004226640cf80d12539049e06880372322066c07f80cd011614fc09340e38b4607b2003c62f01c6043c08a8006833700bc0198021133205e406880cf006e06c4aa7823d0cfa067a07fc03701a2464407f810301a2033c33e8033005e008405e8999033503fe081808b01fe17ac74182210bc506761408c8481ff1984081808b01fe004406880cf006600bc01081791332085c6c992530cfa067210bc53f003906360b581f106e201c207cc18d269d020e1598cdf01f10206041808080d3020c03440db810652a2033c08300cd01960418064804b020c012400781b6001a10ac08306d5038e071800681cf020c07340138026001a049c083012500460418010818f020c063410b8216001a07bc08301ed084e04185d68423020c91841018202001a0a9c08302a5083e04192be8413020c581401d800e020c00e4207845a001a0b7c16f000d081604182ec8407020c52e420181060ac2060c083018107fe138800683fb28a400341fb9446001a01fc03f000d07e60418f3a83ef020c54441f3810637420f8c083052d07b6041866683cf020c72d41e381062e420f0c0831b0d077e04183f080db01b400341dd890e001a0edc0830f79075e04189a483a70e9400341cb810622ea0e1c083116507060418eb6834b020c0d241bd81062c8a0ddc08325d506e6041916c836b020c17a41b181064fd20d7d359000d06b60418dc883435024003419f9b42001a0ced3bd000d066e9b4800683334e4c003419791f6001a0cac08325e1064e42c80068323465c003418fa2fe001a0c6c577000d062e377800683131b9c00341878dc2001a0c1c707000d05fe36d800682fb1b2c00341798d92001a0bac571000d05ce0418c2e82d7020c1fd4163810608920aac0830801054632b8006829f196c003414d81060d020a4c65d000d051e372800682871bb400341418dd6001a09fc6e3000d04ce041815482630e64003412f9a6a034467b41238782001a02cc08300b104860418b13164900c603b916f0245002e0058262802b020c003866100620054a70946d08fa24f42f58e65021504260418007078a1bc48a585450a961aac29c853b19ea11fc02a805b003a07640c081371bce279c15b84ac81b300dc06ac95105723c4205dc575000d02d62b68006815751b400340a9a3be067a04fc13315c102560f2808f9a2a001a041c29d000d02069608d7b189d01e6142828301be00cc0ab40739fb615448884071801a03645df406986820dc42eb80dc80cf18d445d4065868205e4845406380c613a40454063800e023c13183410c5e018c8438e61032a420a031c007011e048448681e480bf0a0464c405d8312) (q (ReplayFast.packedGroup 6 0x96000816d002a05e40c486fd0df607dc0b08025038e029c09480ad28d2007c0c186250c52089c274851d04763c041de800f048a00b60168027006b166c0f6402d83e200b406e858f0145009e06e8683004d00b60ac81e4804b05e40c486fd002a1bec0fb801f05fa0c642ea8226803f04c4000401b80b6007200ac001017600b400a854b02e2022a00ac08f001e000401a801b0bd204c401681d3003e027405d8025002a05ac0c6816500950096000809d03ca1acc00d8a2d006a1e94098862f004a134401f40358002007c00d8187013a02ec0988661006a56fc0de837306ea034c04a8eef02564b6c2e28221083a085a01ac01b145a027401a808f01b500d6016801f01760534844811f210900b600f801b013a02ec0a680a90c160544131808f01b60dcc846401f8036027405d812300ae00a400f84c1001e02ac047837309a2018a014c0010176133c105401f813a007c06d814d0176048c13183732112021440190851cc2153c941401f8002006c0c389e88037000400d801f01f201b200fc0010036048c131809d06e6053406d801f004604c484688ab01d9008e00080bb0986082a00fc001003602ec04e80db02460dcc0a68263211202143f4877700ae136ca41817702e2059478590311ee63ed40db8eea8037003c00080bb00364d3c036401b813a006c0df85a30339006e131837300ca03bc9fb401780ae02ec04d400181760002006c3c50359002e37e86fb0632025c189871504290006000800b02f2063c0a78141029a02fa005c00b000200340a68022801b060c0a0869d0a8606440c1800b002e2d3c93c400b840e007c091800d0106147403a8001029a002c0a4818b02861bec34d85ed023a1fb2005c00b0002098c00d401f800205f40fd8143001605241318677003716c41b99094801b0004131800b029a16c41b9908f012241fa000c00d003e013433b800d003e015c006801b040607ec035800d02fa006c101801f028601e400084c91831006e00d800d003e05f40a18079005222fc8fb4029801a007c0be8143099e02da00dc01b005200340be8143003e052402681410dfa1bd437d807919c22e2ca33828c805301e466a801b801a05f40a1801f029201340a086f500f2000410081b90036567415994c7006a225c1aa800f239a42541458ae6803700340fd817d0282007c02681b90286052437d86fd03ee002c03c800100363a7c2d880a10516225c030895b07160f3c040401b801a05f40a1801f029201340fd80290036334a014c00d003e01340fd817d028618bc014807300ae030c64d4029864a1ac4421401f82fa05040fd805d0045000e015857f0005003603c803d005200b400680e10406055c95987ed0292408a006c02900f201a402381b9001a08d4000400d80d200b401e80470402055c01a82b3003e00cc0dc807904ce05240064047805a00a401e807900d24acc3f6814919aa408c023867e805b00a40348079005a07cc670813319a900b601680690ced00b6034802d010600b4014803d01ae0344070848d011e01247838185038a04d409d825b03fa00f4034959d09824c3c0e6808c805b00a403c8001005a3062024c1631e0d00b603c803d019a00040148201040601244998f110d3e3a7c0a1828b02924254175802c809308040838f06805b080c10089331e221aac34f835b028209341044029807a01a40148201040606e4082820f12660124016804f019a3c4434f835b0282050c10481491da9013e014803d040601a466f84c9011100b60248029020a080c100820f00d206e40ad8de702be055c0e88501005a076c87c4049805200f4101820100d206e41088079009e01240ad8157006600d4159800d099e151a006c0a5008a0032024c03d00ae00f4014805302860414027820104060bbc1078069037224ccaf88051077a0122029c02900d206e4100820f04060414499869f1e220122014c207005101466f38d2d0392221a014c00b007a01ec26784c900a607e403480790a86152c014815b00a239940b58677015d01ee029803d03161bec37e830101fa013c02b81fd0161014e01e805700a6062c37e8f9d007a01ec0498233013d024e0c586fd0df607f46c44089a9ce050a029c053007a0524267826701121bec37e827301fa015c05580b0811b22940b581e321f1022601e84cf29ce050201ec0690126022401181910cc219cc01e89f0811301fc3cd85850282062c34d81450cc101a60bc818f029e0504060805d840601fc02e806919ee02ca03cc0c5011a0c64064807902f207fc0a081eb1e0101e6062808d01120a0c68480752b3601e401080d9019b442c88880afa1f202bc7ed408d818a0234064c20104063662046c0c5019205f40a086fd0df6050c0fd808d012d03260be814303f648640b4814f00450316064817d03f605040a1800b0df61bf40629219029e184c01181bb0165031617f82fd018a0c4c90b927f029e02ca064c31903d205e40ff81410df61bf4092809680ff080c03f40c182f2063c0a78141017f060c01140b782b6152a057c55303d902360a4802280e716dc005406b805201ac011804d0016153c00680590b62079464285270c764b041ed81ef011a163c0a5404d829e063a014d0dd00461a0c884910b029e19da011c00b01260134088811f004601cc5a7812f005243742dd82810147) (ReplayFast.packedGroup 5 0x242a286a30a76007c0178047002a031c01c802704660ad415c823903be009400c800501da1e0c260806f03da010a002c0090a8a005423a853b08ca11cc0638039004e08e411986a300ae001400cc1df005e34cc17383e3003a03b2002c0090a8a005423a853b08ca11cc0638039004e010415c81df047208cc1638047005e000c00282b3098206bc03686fd02a60782002c0fb005a001403b872d24c2190400c8f4b00de00c200cc0fb013206ac0d380cb19fe0062016c0fb1c46383c01681ab0366069c728402d9286043471f402788ca015c00485450d3a005423a853b08e6031c01c84ef08a6009c37d8189098200b401e404380923a1a01ec01f02d60054023802f001e015c001808f031a16340218231050a40b40f483031a5a039c01e81cb1cfe048201ec371007a0a54079900d2b063eda021c5450d3a007c0018047011e06340b586fb031218bc00a80c7005e1aac35386a3001e015c77e820505e6010c01e8b1906e2012607a8005006100b62a286ff001e007c001813729ea168c03e402788ca015c004800f0a8a1a7400a847508e6031c0208047005e007c35586a70d46114c0018049004e00b437e83c5079a06240b58d330c5e130407a80050086447c1b880308087070c0e581e30d624c4c2c79186805b13bc06381990e020be417e804311aa021c00e82451a5a00b2024d02d04063bf460382e9003a1c02013c46500ae00240078545002a11d429d8473018e13bc017801f0d46000c0248d2d1a66073c12d820d22c2075c00e812d004e019c0e1404988ca00242a2869d002a11d429d8473018e00e40208047005e007c13986fd078a0f340c4816b2b1613046a48049009e38fc75e816b009a154c07d81ed1d0d01362a9804c809f387c70581b31c9901360b581ed2b06392a024c16b1a92076c88f8e4b1d4238cc743855301710106001867680030104000404782c2000201fc171000100be0bb8000803b061c000401b82fe000200bc1470001004e09f8000801305b40004003800205b40008009029e0544001801319ea397c0a38545003631fa009c0010012051c0b6854a8007000409880010012004c0a3814f02a2061c317816d002a005c2a2854b1372452c063801d0232114c17782f305ca4a6c136861302d6000c09081cb04a653b43c2829f021e00ba00cc019052a090a004c00102f60022012c1f502a900260bc8189002a1bf437d81f70012559c0754009803e05e40c4801500160004004816d0a96151472a801d00ae34ca004c01502f2062437e86fb03ee009410181950baa0022012c17903121bf400a86fb03ee007c012800b072203aa01ec5b11d49))) (q (ReplayFast.packedGroup 4 0xd4829400b8016023c0f8400b82d6004400c8013000602d4005401993e2004e0228059177e0794000801900e10046022812300ae00444f88cad177e321435886c30186476a008c1750021002e054802f0055000600a80010026002c008c0050012152a005c0010df61bf40fb809f006e0084091801f0016006c00e8013004604cc10080d5022e136c0e083170c4e0042011c0010df61bf40fb809f0042048c00f800b0036015c00e8183002609ccaec80b11e3e136c6f3800f0e7a19dc0088229079e008c0c185b50b4601c2011c677003a286200dc00100ae007c37e801d0df6004c00d808301ae034407081f3040612343bd8015013e008c019827301aa00946ad91cd000a3c7a00dc6fd0df6006c0fb80148037005400084910006015c091801f003a006c009809f0046175400580210c4a009c33e80cf01be02c408b873e804f0094010800100ae007c37e86f500361bec00982730402045c44481810a7e08da012c001003a004c26e4001803e1bf400e801b0df6004c00a81f7000200942ea8027001631845de40018df61bf400a81f7003a004c05e800100fe435409c40278df61bf400f801503ee007400d8013004a17540058628804b007437d8123263e55cc0b740198326000c05d81010b8a06a491691b2800b11cc232847500ae) (q (ReplayFast.packedGroup 3 0x240018001017600ea004c0070006002400081750312150c5d4854502fa119460380d701c207cc0438755000605d4000818902fa038434f8009001a0052003c00300021a74002c0bb0311000e00b8003005200fc003811b0a95000e00b800b003e00240018015018e027c0108033006e0d6c06c82b904b61fbc4f381a3027a02ac00281808007002c330800313e206a400b800b003e198400a80c700120004084813d025626e431781e5152a017ca51834d1c1a2a42005c0090de200040ae8014800f02ec01f80550a96001c2bf4009803e002c001816b017600bc004800f0a960014054804a801702ec005816b001e) (ReplayFast.packedGroup 0 0x2000c00381790009001e0478007001202ec01f85448013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40667 : (runProg 6 (evenMask 217) (s40667,get4 s40667 0) p40667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h47 h54 h55 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u39 := (R u47 (R u40 (R u7 Z1986 7) 40) 47)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3727,Z7303,(R u1 Z3 1)⟩,⟨Z774,Z4688,Z774,Z774⟩,⟨(R Z1604 u127 127),(R Z5538 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2635 u55 55),Z6717,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3939 u107 107),Z7513,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5025 u107 107) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1765,(R Z5698 u117 117),Z1765,Z1765⟩,⟨(R (R Z2877 u117 117) u127 127),Z6822,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4292 u90 90),(R Z7746 u28 28),(R u71 Z363 71)⟩,⟨Z1128,Z5292,Z1128,Z1128⟩,⟨(R u40 Z1935 40),Z5988,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6936 u28 28),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4477 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1378,(R Z5422 u107 107),Z1378,Z1378⟩,⟨(R u47 Z2297 47),Z6304,(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3503,(R Z7117 u55 55),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3776,Z7344,(R u65 Z22 65)⟩,⟨(R u76 Z802 76),(R Z4940 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1649,(R Z5589 u107 107),Z1649,Z1649⟩,⟨Z2659,Z6744,Z2659,Z2659⟩⟩,⟨⟨Z287,Z4094,Z7572,Z287⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5197 u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1820,Z5738,Z1820,Z1820⟩,⟨(R u121 Z2958 121),Z6849,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4336 u107 107),(R Z7796 u55 55),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z5321 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 Z2041 40),Z6052,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3331,Z6976,Z3331,Z3331⟩⟩,⟨⟨Z646,(R Z4524 u109 109),Z646,Z646⟩,⟨Z1458,Z5443,Z1458,Z1458⟩,⟨(R u47 Z2408 47),(R Z6400 u55 55),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3563,(R Z7178 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R Z7433 u55 55),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z4966,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R (R Z5621 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2676 20),Z6765,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z309 7),Z4206,Z7601,(R u7 Z309 7)⟩,⟨(R Z1073 u117 117),Z5229,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1847,(R Z5817 u109 109),Z1847,Z1847⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6884,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u106 Z484 106),Z4376,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5354 u90 90) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u106 Z2177 106),Z6136,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3382,Z7016,Z3382,Z3382⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4608 u107 107) u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1499,(R Z5475 u107 107),Z1499,Z1499⟩,⟨(R (R Z2503 u110 110) u111 111),Z6480,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3611,Z7227,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,Z7475,(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4994 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1738 u42 42),(R Z5659 u117 117),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6795,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4260 u90 90),(R Z7695 u28 28),(R u71 Z331 71)⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨Z1879,Z5890,Z1879,Z1879⟩,⟨Z3115,Z6905,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z578 76),(R Z4435 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5388 u90 90) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2250,(R Z6232 u55 55),Z2250,Z2250⟩,⟨Z3441,Z7068,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),(R Z4644 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1566 63),(R Z5513 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2585 u54 54),Z6580,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3645,Z7261,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3733,Z7309,(R u1 Z7 1)⟩,⟨(R Z783 u12 12),(R Z4715 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5554 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2644,Z6722,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4060 u90 90),Z7518,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z971 20),(R (R Z5032 u109 109) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1790 u39 39),(R Z5720 u107 107),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 Z2935 57),Z6831,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4306 u90 90),(R Z7752 u28 28),(R Z386 u104 104)⟩,⟨(R u7 Z1137 7),(R Z5299 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,Z6001,Z1956,Z1956⟩,⟨(R u126 Z3303 126),(R Z6945 u55 55),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4484 u109 109),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1388,Z5426,Z1388,Z1388⟩,⟨(R u47 Z2310 47),Z6324,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3512,(R Z7130 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,(R Z7360 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z4945 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1654,Z5596,Z1654,Z1654⟩,⟨Z2663,Z6750,Z2663,Z2663⟩⟩,⟨⟨Z291,Z4102,Z7584,Z291⟩,⟨Z1038,(R Z5202 u90 90),Z1038,Z1038⟩,⟨(R u40 Z1824 40),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u121 Z2962 121),Z6856,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4344,Z7828,Z436⟩,⟨(R u20 Z1187 20),(R (R Z5332 u90 90) u109 109),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6068,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3341,Z6988,Z3341,Z3341⟩⟩,⟨⟨(R Z651 u109 109),(R Z4540 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5448,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨Z3570,Z7195,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R Z7445 u28 28),(R u1 Z43 1)⟩,⟨(R u20 Z868 20),Z4972,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u65 Z1700 65),(R Z5627 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,(R Z6769 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z318 71),(R Z4224 u109 109),Z7634,(R u71 Z318 71)⟩,⟨Z1077,(R Z5239 u109 109),Z1077,Z1077⟩,⟨Z1854,(R (R Z5824 u109 109) u117 117),Z1854,Z1854⟩,⟨(R u121 Z3046 121),Z6888,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4391 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5358 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6168 u55 55),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3388,Z7032,Z3388,Z3388⟩⟩,⟨⟨Z683,(R Z4621 u109 109),Z683,Z683⟩,⟨(R u126 Z1541 126),(R Z5481 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),Z6500,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z7239,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,Z7489,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z915 u90 90),(R Z4998 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u106 Z1743 106),(R Z5674 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6802,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4266 u90 90),Z7705,(R u7 Z335 7)⟩,⟨Z1113,Z5266,Z1113,Z1113⟩,⟨(R Z1919 u109 109),Z5926,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z3119 u122 122),Z6918,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4440 u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1341,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1341,Z1341⟩,⟨(R (R Z2268 u12 12) u42 42),Z6245,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3449,Z7074,Z3449,Z3449⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z4654,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u63 Z1572 63),(R Z5517 u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2598,Z6604,Z2598,Z2598⟩,⟨Z3661,Z7274,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3742,Z7320,(R u1 Z14 1)⟩,⟨(R u76 Z790 76),Z4925,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1634,(R Z5560 u109 109),Z1634,Z1634⟩,⟨Z2648,Z6731,Z2648,Z2648⟩⟩,⟨⟨Z247,Z4074,(R Z7527 u28 28),Z247⟩,⟨(R u20 Z977 20),(R Z5038 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1797,(R Z5726 u109 109),Z1797,Z1797⟩,⟨(R u57 Z2945 57),(R Z6838 u55 55),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4319,(R (R Z7765 u28 28) u55 55),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R Z5308 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6024,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3318,Z6959,Z3318,Z3318⟩⟩,⟨⟨Z609,Z4494,Z609,Z609⟩,⟨Z1392,Z5432,Z1392,Z1392⟩,⟨(R u62 Z2358 62),(R Z6348 u55 55),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3522,(R Z7151 u55 55),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,Z7400,(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z4952,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,Z5602,Z1658,Z1658⟩,⟨(R u56 Z2667 56),(R Z6754 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z295,Z4115,(R Z7589 u28 28),Z295⟩,⟨Z1047,Z5210,Z1047,Z1047⟩,⟨(R u40 Z1829 40),(R (R Z5798 u107 107) u117 117),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6865,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4353 u117 117),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5343 u90 90) u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2083,(R Z6100 u55 55),Z2083,Z2083⟩,⟨Z3355,(R Z6994 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z656,(R Z4594 u107 107),Z656,Z656⟩,⟨Z1481,(R Z5455 u107 107),Z1481,Z1481⟩,⟨(R u47 (R u40 Z2459 40) 47),Z6436,(R u47 (R u40 Z2459 40) 47),(R u47 (R u40 Z2459 40) 47)⟩,⟨Z3579,Z7202,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3841,Z7454,(R u65 Z63 65)⟩,⟨(R u20 Z878 20),Z4980,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1706,(R Z5634 u117 117),Z1706,Z1706⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6778 u55 55),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4231,(R Z7646 u28 28),(R u71 Z322 71)⟩,⟨(R Z1097 u30 30),(R Z5243 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1864,(R (R Z5833 u109 109) u117 117),Z1864,Z1864⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨Z519,Z4398,Z519,Z519⟩,⟨(R u57 Z1245 57),(R Z5367 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u47 Z2196 47),Z6184,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3415,Z7044,Z3415,Z3415⟩⟩,⟨⟨(R Z700 u110 110),(R Z4625 u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1554,Z5488,Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z6528,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7247 u55 55),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,Z7494,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z924 20),Z5006,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1750,(R Z5680 u109 109),Z1750,Z1750⟩,⟨(R u126 Z2815 126),(R Z6808 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4278 u90 90) u107 107),(R Z7732 u55 55),(R u7 Z339 7)⟩,⟨Z1118,(R Z5280 u107 107),Z1118,Z1118⟩,⟨(R (R Z1923 u109 109) u117 117),Z5961,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6922 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4448,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1363 u28 28),(R (R Z5399 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u106 Z2282 106),Z6260,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3458,Z7082,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z733 71),(R Z4660 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1582,(R Z5524 u109 109),Z1582,Z1582⟩,⟨(R Z2610 u122 122),Z6648,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3670,(R Z7289 u55 55),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7326,(R u1 Z18 1)⟩,⟨(R u76 Z796 76),Z4931,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1640,(R Z5568 u117 117),Z1640,Z1640⟩,⟨Z2655,Z6737,Z2655,Z2655⟩⟩,⟨⟨Z268,(R Z4087 u107 107),(R Z7566 u55 55),Z268⟩,⟨(R u20 Z986 20),(R Z5193 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1816 u107 107),Z5732,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2954 121),(R Z6842 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4323,Z7778,(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z5316 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z6036,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3322,Z6971,Z3322,Z3322⟩⟩,⟨⟨Z623,Z4506,Z623,Z623⟩,⟨(R u76 Z1430 76),Z5437,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2370 u42 42),(R Z6364 u28 28),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3530,Z7168,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,Z7416,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z4958 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R (R Z5617 u107 107) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2672 56),Z6758,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z302 7),Z4195,(R Z7595 u28 28),(R u7 Z302 7)⟩,⟨Z1054,Z5216,Z1054,Z1054⟩,⟨(R u40 Z1835 40),(R Z5805 u107 107),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u57 Z3020 57),Z6872,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u106 Z473 106),Z4362,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5347 u90 90),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6116,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3375,Z7003,Z3375,Z3375⟩⟩,⟨⟨Z665,(R Z4600 u107 107),Z665,Z665⟩,⟨Z1495,(R Z5460 u117 117),Z1495,Z1495⟩,⟨(R u40 Z2469 40),(R Z6456 u28 28),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3594,Z7216,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R Z7467 u55 55),(R u65 Z67 65)⟩,⟨Z882,Z4985,Z882,Z882⟩,⟨Z1724,(R Z5648 u117 117),Z1724,Z1724⟩,⟨Z2695,Z6789,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z327 71),Z4248,(R Z7684 u55 55),(R u71 Z327 71)⟩,⟨Z1103,(R Z5250 u109 109),Z1103,Z1103⟩,⟨Z1868,Z5845,Z1868,Z1868⟩,⟨(R (R Z3097 u28 28) u64 64),Z6897,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4408 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1277 121),(R (R Z5383 u90 90) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u47 Z2207 47),Z6200,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3425,(R Z7058 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z704 u110 110),(R Z4632 u109 109),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u63 Z1560 63),(R Z5504 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2560,(R Z6548 u28 28),Z2560,Z2560⟩,⟨Z3637,(R Z7255 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3883,Z7501,(R u76 Z178 76)⟩,⟨Z956,(R (R Z5021 u107 107) u109 109),Z956,Z956⟩,⟨(R u106 Z1756 106),Z5687,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6816,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4286 u90 90),(R (R Z7740 u28 28) u55 55),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1124,(R Z5286 u109 109),Z1124,Z1124⟩,⟨(R u40 Z1928 40),Z5976,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z3199 126),Z6928,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z590 76),Z4464,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1372,(R Z5406 u90 90),Z1372,Z1372⟩,⟨(R u76 Z2286 76),Z6288,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3472,Z7096,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),Z4674,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1600,(R Z5534 u109 109),Z1600,Z1600⟩,⟨Z2623,(R Z6700 u55 55),Z2623,Z2623⟩,⟨Z3691,Z7295,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R Z7306 u55 55),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),(R Z4696 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1605 u127 127),Z5540,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2640,Z6719,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3947,Z7514,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z967 u84 84),(R Z5027 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1773,(R (R Z5717 u107 107) u109 109),Z1773,Z1773⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6828 u55 55),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4294 u90 90),(R (R Z7747 u28 28) u55 55),(R u71 Z365 71)⟩,⟨Z1129,(R Z5294 u117 117),Z1129,Z1129⟩,⟨(R u40 Z1937 40),(R Z5992 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 (R u47 Z3230 47) 63),Z6937,(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4478 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1381,(R Z5423 u109 109),Z1381,Z1381⟩,⟨(R u47 Z2299 47),Z6308,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3505,Z7126,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3778,Z7346,(R u65 Z23 65)⟩,⟨(R u76 Z803 76),(R Z4941 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1650,Z5591,Z1650,Z1650⟩,⟨Z2660,(R Z6747 u55 55),Z2660,Z2660⟩⟩,⟨⟨Z288,Z4096,(R Z7578 u28 28),Z288⟩,⟨Z1023,(R (R Z5199 u90 90) u107 107),Z1023,Z1023⟩,⟨Z1821,(R (R Z5789 u107 107) u109 109),Z1821,Z1821⟩,⟨(R u121 Z2959 121),Z6850,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4340 u109 109),Z7799,(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R (R Z5323 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6056,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3333,Z6978,Z3333,Z3333⟩⟩,⟨⟨(R Z647 u109 109),Z4528,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1461,(R Z5445 u107 107),Z1461,Z1461⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6404,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3564,Z7179,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R Z7434 u28 28),(R u1 Z40 1)⟩,⟨Z859,Z4967,Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z5623 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2677 56),Z6766,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z312 7),Z4208,(R Z7604 u55 55),(R u7 Z312 7)⟩,⟨(R Z1074 u117 117),(R Z5231 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1848,(R Z5818 u109 109),Z1848,Z1848⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6885,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z493,Z4380,Z493,Z493⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5355 u90 90) u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6144,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3384,Z7018,Z3384,Z3384⟩⟩,⟨⟨(R Z677 u30 30),(R Z4614 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u126 Z1530 126),(R Z5476 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),Z6488,(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,⟨Z3613,(R Z7228 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z7484,Z88⟩,⟨(R (R Z912 u84 84) u90 90),Z4995,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1739,Z5661,Z1739,Z1739⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6796 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4263 u90 90),(R (R Z7696 u28 28) u55 55),(R u71 Z332 71)⟩,⟨Z1109,(R Z5260 u109 109),Z1109,Z1109⟩,⟨Z1888,Z5894,Z1888,Z1888⟩,⟨Z3116,Z6909,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z579 76),(R Z4437 u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5390 u90 90) u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2259,Z6236,Z2259,Z2259⟩,⟨Z3443,Z7070,Z3443,Z3443⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z4649,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u63 Z1568 63),Z5514,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2586 u54 54),Z6588,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3647,(R Z7264 u55 55),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R Z7310 u28 28),(R u1 Z9 1)⟩,⟨(R Z784 u12 12),(R Z4716 u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5555 u107 107) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z6724,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4064,Z7520,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z973 20),(R Z5034 u109 109),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1791 u39 39),(R (R Z5721 u107 107) u117 117),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u57 Z2936 57),Z6832,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z387,(R Z4308 u90 90),(R (R Z7753 u28 28) u55 55),Z387⟩,⟨(R u7 Z1141 7),Z5301,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,Z6004,Z1957,Z1957⟩,⟨(R u126 Z3306 126),Z6948,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,Z4486,Z599,Z599⟩,⟨Z1389,(R Z5427 u117 117),Z1389,Z1389⟩,⟨(R Z2320 u61 61),Z6328,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3515,(R Z7135 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,Z7368,(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z4946 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1655,(R Z5599 u107 107),Z1655,Z1655⟩,⟨Z2664,Z6751,Z2664,Z2664⟩⟩,⟨⟨Z292,Z4104,Z7586,Z292⟩,⟨Z1041,(R (R Z5204 u90 90) u117 117),Z1041,Z1041⟩,⟨(R u40 Z1825 40),(R (R Z5794 u107 107) u109 109),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2963 121),Z6859,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,Z4346,(R Z7829 u55 55),Z440⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5336 u90 90) u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u40 Z2048 40),Z6072,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3351,Z6990,Z3351,Z3351⟩⟩,⟨⟨Z652,Z4548,Z652,Z652⟩,⟨(R (R Z1471 u30 30) u61 61),Z5449,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u47 Z2455 47),Z6420,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3572,Z7198,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R Z7446 u28 28),(R u1 Z44 1)⟩,⟨(R u20 Z875 20),Z4973,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u65 Z1701 65),(R (R Z5628 u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2681 20),Z6770,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z319 71),Z4226,Z7636,(R u71 Z319 71)⟩,⟨Z1079,Z5240,Z1079,Z1079⟩,⟨Z1858,(R Z5826 u109 109),Z1858,Z1858⟩,⟨(R u121 Z3048 121),Z6889,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4392 u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1235,(R (R Z5359 u90 90) u117 117),Z1235,Z1235⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6172,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3390,(R Z7033 u55 55),Z3390,Z3390⟩⟩,⟨⟨Z686,(R Z4622 u109 109),Z686,Z686⟩,⟨(R u126 Z1542 126),(R Z5482 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),Z6508,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,Z7240,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,Z7490,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5003 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1744,(R Z5675 u107 107),Z1744,Z1744⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6804,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4267 u90 90),Z7714,(R u7 Z336 7)⟩,⟨Z1114,(R (R Z5277 u107 107) u109 109),Z1114,Z1114⟩,⟨(R Z1920 u117 117),(R Z5950 u55 55),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z3120 u122 122),Z6919,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z583 76),Z4442,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1355,(R (R Z5395 u90 90) u109 109),Z1355,Z1355⟩,⟨(R u106 Z2279 106),Z6248,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3451,Z7075,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z722 7),Z4656,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,Z5519,Z1574,Z1574⟩,⟨Z2602,(R Z6628 u55 55),Z2602,Z2602⟩,⟨Z3663,Z7276,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3746,(R Z7322 u28 28),(R u1 Z15 1)⟩,⟨(R u76 Z791 76),Z4926,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1637,(R (R Z5562 u109 109) u117 117),Z1637,Z1637⟩,⟨Z2649,Z6733,Z2649,Z2649⟩⟩,⟨⟨Z261,Z4076,(R Z7529 u28 28),Z261⟩,⟨(R u20 Z980 20),Z5040,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1813 u107 107),(R Z5727 u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2946 57),(R Z6839 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4320,(R (R Z7768 u28 28) u55 55),(R u1 Z404 1)⟩,⟨(R u71 Z1161 71),(R Z5313 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6028 u55 55),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3319,(R Z6961 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z618,Z4496,Z618,Z618⟩,⟨Z1393,(R Z5434 u107 107),Z1393,Z1393⟩,⟨(R u62 Z2362 62),Z6352,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3524,Z7154,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,Z7404,(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4953,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5603,Z1659,Z1659⟩,⟨Z2668,Z6755,Z2668,Z2668⟩⟩,⟨⟨Z296,Z4116,(R Z7590 u28 28),Z296⟩,⟨Z1049,Z5211,Z1049,Z1049⟩,⟨(R u40 Z1830 40),(R Z5800 u107 107),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6867,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4354 u117 117),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u56 Z1197 56),(R (R Z5344 u90 90) u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2095 57),Z6104,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3359,(R Z6995 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z657,(R Z4595 u107 107),Z657,Z657⟩,⟨Z1484,(R Z5456 u109 109),Z1484,Z1484⟩,⟨(R u47 Z2461 47),Z6444,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3589,Z7203,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z7457,(R u65 Z64 65)⟩,⟨(R u20 Z879 20),(R Z4982 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6782,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4232,(R Z7650 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5245,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1865 u104 104),Z5838,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z3092 u64 64),Z6893,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4400,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1248 57),(R Z5368 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6188,Z2198,Z2198⟩,⟨Z3420,Z7054,Z3420,Z3420⟩⟩,⟨⟨(R Z701 u110 110),(R Z4627 u109 109),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1555,(R Z5490 u117 117),Z1555,Z1555⟩,⟨(R u121 Z2542 121),(R Z6532 u55 55),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z7248 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,Z7497,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z926 20),Z5007,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u106 Z1752 106),(R Z5681 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2816 126),Z6809,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4279 u90 90) u107 107),(R Z7734 u28 28),(R u7 Z340 7)⟩,⟨Z1119,(R (R Z5281 u107 107) u117 117),Z1119,Z1119⟩,⟨Z1924,Z5964,Z1924,Z1924⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),Z6923,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z4452,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1364 u28 28),(R Z5401 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6268,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3469,Z7084,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),Z4666,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,Z5525,Z1585,Z1585⟩,⟨(R Z2611 u122 122),(R Z6652 u55 55),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3677,(R Z7292 u55 55),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,Z7332,(R u65 Z19 65)⟩,⟨(R u76 Z797 76),(R Z4933 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1641,Z5575,Z1641,Z1641⟩,⟨Z2656,(R Z6738 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z269,(R Z4088 u107 107),Z7567,Z269⟩,⟨(R u20 Z989 20),(R Z5194 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1817 u107 107),Z5733,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2955 121),(R Z6844 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4324,(R Z7781 u55 55),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R (R Z5318 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),Z6040,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3324,(R Z6972 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z625,Z4508,Z625,Z625⟩,⟨(R u76 Z1439 76),Z5438,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u47 Z2402 47),Z6368,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3531,Z7173,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z7417,(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z4959,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1675 1),(R Z5618 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6760,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z303 7),Z4196,(R (R Z7596 u28 28) u55 55),(R u7 Z303 7)⟩,⟨Z1060,(R Z5218 u117 117),Z1060,Z1060⟩,⟨(R u40 Z1836 40),(R (R Z5807 u107 107) u117 117),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u57 Z3021 57),Z6879,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4364,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1210,(R (R Z5348 u90 90) u117 117),Z1210,Z1210⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6120,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3376,(R Z7008 u55 55),Z3376,Z3376⟩⟩,⟨⟨Z667,(R Z4603 u107 107),Z667,Z667⟩,⟨Z1496,Z5462,Z1496,Z1496⟩,⟨(R u40 Z2472 40),Z6460,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3596,(R Z7217 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,Z7470,(R u65 Z68 65)⟩,⟨Z884,(R Z4987 u117 117),Z884,Z884⟩,⟨(R Z1734 u42 42),(R Z5654 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2700,Z6791,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z328 71),(R Z4254 u90 90),(R Z7689 u28 28),(R u71 Z328 71)⟩,⟨Z1105,Z5251,Z1105,Z1105⟩,⟨(R Z1869 u104 104),(R Z5848 u117 117),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z3104,Z6899,Z3104,Z3104⟩⟩,⟨⟨(R u76 Z574 76),Z4414,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1279 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6208,Z2242,Z2242⟩,⟨Z3427,Z7059,Z3427,Z3427⟩⟩,⟨⟨Z705,(R (R Z4635 u109 109) u117 117),Z705,Z705⟩,⟨(R u63 Z1562 63),Z5509,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2581 u54 54),(R Z6556 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3641,(R (R Z7256 u28 28) u55 55),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3884,Z7503,(R u76 Z185 76)⟩,⟨Z958,(R Z5022 u107 107),Z958,Z958⟩,⟨Z1757,(R Z5689 u117 117),Z1757,Z1757⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6817 u55 55),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4287 u90 90),(R Z7741 u28 28),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1125,(R Z5287 u109 109),Z1125,Z1125⟩,⟨Z1929,Z5977,Z1929,Z1929⟩,⟨(R u126 Z3201 126),(R Z6931 u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4469,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1373,(R (R Z5413 u90 90) u117 117),Z1373,Z1373⟩,⟨(R u76 Z2287 76),(R Z6292 u55 55),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3473,(R Z7097 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z748 71),Z4676,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1601 u127 127),Z5535,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2629,(R Z6712 u55 55),Z2629,Z2629⟩,⟨Z3692,(R Z7297 u28 28),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3730,Z7307,(R u1 Z5 1)⟩,⟨(R Z780 u12 12),Z4702,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1606,(R (R Z5551 u107 107) u109 109),Z1606,Z1606⟩,⟨Z2642,Z6720,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3966,Z7515,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z968 u84 84),(R Z5029 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1787 u39 39),(R Z5718 u107 107),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R Z6829 u28 28),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4296 u90 90),(R Z7748 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),Z5296,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z1939 40),Z5996,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6939,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4479 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1384,Z5424,Z1384,Z1384⟩,⟨Z2304,(R Z6312 u28 28),Z2304,Z2304⟩,⟨Z3509,(R Z7127 u55 55),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3780,(R Z7353 u28 28),(R u65 Z24 65)⟩,⟨Z808,(R (R Z4943 u90 90) u107 107),Z808,Z808⟩,⟨Z1651,Z5592,Z1651,Z1651⟩,⟨Z2661,Z6748,Z2661,Z2661⟩⟩,⟨⟨Z289,Z4098,Z7579,Z289⟩,⟨Z1027,(R (R Z5200 u90 90) u109 109),Z1027,Z1027⟩,⟨Z1822,(R (R Z5790 u107 107) u109 109),Z1822,Z1822⟩,⟨(R u121 Z2960 121),Z6852,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4342,(R Z7802 u55 55),(R u65 Z430 65)⟩,⟨Z1182,(R Z5327 u90 90),Z1182,Z1182⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6060,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3335,(R Z6981 u55 55),Z3335,Z3335⟩⟩,⟨⟨(R Z649 u109 109),Z4530,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1464,(R Z5446 u109 109),Z1464,Z1464⟩,⟨(R u63 (R u47 Z2417 47) 63),Z6408,(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3566,(R Z7192 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z7437,(R u1 Z41 1)⟩,⟨Z864,Z4968,Z864,Z864⟩,⟨(R u65 Z1695 65),(R Z5625 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2678 56),Z6767,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4219 u107 107),Z7614,(R u7 Z314 7)⟩,⟨(R Z1075 u117 117),Z5236,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1852,(R (R Z5819 u109 109) u117 117),Z1852,Z1852⟩,⟨(R u57 Z3033 57),Z6886,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z509,(R Z4387 u107 107),Z509,Z509⟩,⟨(R Z1232 u120 120),(R Z5356 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6148,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3385,(R Z7021 u55 55),Z3385,Z3385⟩⟩,⟨⟨Z679,(R Z4615 u107 107),Z679,Z679⟩,⟨(R u126 Z1535 126),(R (R Z5477 u107 107) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6492 u55 55),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3614,(R Z7237 u55 55),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R Z7485 u55 55),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),Z4996,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 Z1740 106),(R (R Z5672 u107 107) u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6797,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4264 u90 90),Z7699,(R u71 Z333 71)⟩,⟨Z1110,Z5261,Z1110,Z1110⟩,⟨(R Z1893 u39 39),Z5898,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z3117,Z6911,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z580 76),(R Z4438 u109 109),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1312 u28 28),(R (R Z5391 u90 90) u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6240,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3445,(R Z7072 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),Z4650,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1569 63),Z5515,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2589,Z6596,Z2589,Z2589⟩,⟨Z3649,Z7266,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,Z7311,(R u1 Z12 1)⟩,⟨(R u76 Z785 76),(R Z4921 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5557 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z6727,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4068,(R Z7521 u55 55),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z974 20),Z5036,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1792,(R Z5723 u107 107),Z1792,Z1792⟩,⟨(R u57 Z2939 57),Z6835,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4316,(R Z7757 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R Z5303 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,Z6008,Z1969,Z1969⟩,⟨(R (R Z3315 u120 120) u127 127),Z6950,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z602,Z4490,Z602,Z602⟩,⟨Z1390,Z5429,Z1390,Z1390⟩,⟨(R u62 Z2351 62),Z6336,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3519,Z7145,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z7370,(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R (R Z4948 u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1656,(R Z5600 u109 109),Z1656,Z1656⟩,⟨Z2665,Z6752,Z2665,Z2665⟩⟩,⟨⟨Z293,(R Z4108 u117 117),(R Z7587 u55 55),Z293⟩,⟨Z1044,(R Z5206 u90 90),Z1044,Z1044⟩,⟨Z1827,(R Z5796 u107 107),Z1827,Z1827⟩,⟨(R (R u121 Z2964 121) u122 122),Z6861,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z461 u12 12),Z4348,(R Z7832 u55 55),(R Z461 u12 12)⟩,⟨(R u56 Z1191 56),(R Z5340 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6076,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3352,(R Z6991 u55 55),Z3352,Z3352⟩⟩,⟨⟨Z653,(R (R Z4590 u107 107) u109 109),Z653,Z653⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5450 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u47 (R u40 Z2456 40) 47),Z6424,(R u47 (R u40 Z2456 40) 47),(R u47 (R u40 Z2456 40) 47)⟩,⟨Z3574,Z7200,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R Z7449 u28 28),(R u1 Z45 1)⟩,⟨(R u20 Z876 20),(R Z4975 u117 117),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u65 Z1703 65),(R Z5630 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2682 20),Z6772,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z320 71),Z4227,Z7637,(R u71 Z320 71)⟩,⟨Z1082,Z5241,Z1082,Z1082⟩,⟨Z1859,(R (R Z5828 u109 109) u117 117),Z1859,Z1859⟩,⟨(R u121 Z3059 121),Z6890,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4393,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u57 Z1239 57),(R (R Z5365 u90 90) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2193,Z6176,Z2193,Z2193⟩,⟨Z3412,Z7037,Z3412,Z3412⟩⟩,⟨⟨Z689,(R Z4623 u109 109),Z689,Z689⟩,⟨(R u126 Z1546 126),(R (R Z5484 u109 109) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),Z6512,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,Z7241,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3877,(R Z7491 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z5004 u109 109),Z917,Z917⟩,⟨(R u106 Z1746 106),(R (R Z5676 u107 107) u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z6805 u55 55),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4271 u90 90),(R Z7717 u55 55),(R u7 Z337 7)⟩,⟨Z1115,(R Z5278 u107 107),Z1115,Z1115⟩,⟨(R (R Z1921 u109 109) u117 117),Z5956,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z3121 u122 122),Z6920,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z584 76),Z4443,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1358,(R Z5397 u90 90),Z1358,Z1358⟩,⟨(R u106 Z2280 106),Z6252,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3454,Z7078,Z3454,Z3454⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z4658 u117 117),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1580,Z5521,Z1580,Z1580⟩,⟨(R Z2607 u122 122),Z6632,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3665,(R Z7277 u55 55),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,Z7323,(R u1 Z16 1)⟩,⟨Z794,(R Z4929 u109 109),Z794,Z794⟩,⟨Z1638,(R Z5564 u109 109),Z1638,Z1638⟩,⟨Z2651,Z6734,Z2651,Z2651⟩⟩,⟨⟨Z265,Z4080,(R (R Z7530 u28 28) u55 55),Z265⟩,⟨(R u20 Z982 20),(R Z5043 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1814,(R (R Z5728 u109 109) u117 117),Z1814,Z1814⟩,⟨(R u57 Z2947 57),(R Z6840 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4321,Z7769,(R u1 Z405 1)⟩,⟨(R u71 Z1163 71),(R Z5314 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1975 u110 110),Z6029,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3320,Z6964,Z3320,Z3320⟩⟩,⟨⟨Z620,(R Z4497 u117 117),Z620,Z620⟩,⟨(R u76 Z1426 76),(R Z5435 u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2364 62),Z6356,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3527,Z7156,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,Z7411,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4954,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5604 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2670 20),Z6756,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z297,(R Z4189 u90 90),(R Z7591 u28 28),Z297⟩,⟨Z1050,(R Z5213 u107 107),Z1050,Z1050⟩,⟨(R u40 Z1831 40),(R Z5802 u107 107),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z3018,(R Z6868 u55 55),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z467 76),(R Z4355 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u20 Z1199 20),(R Z5345 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2100 57),Z6108,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3372,(R Z6997 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z659,(R Z4596 u107 107),Z659,Z659⟩,⟨Z1487,Z5457,Z1487,Z1487⟩,⟨(R u47 (R u40 Z2463 40) 47),(R Z6448 u55 55),(R u47 (R u40 Z2463 40) 47),(R u47 (R u40 Z2463 40) 47)⟩,⟨Z3591,Z7204,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,Z7461,(R u65 Z65 65)⟩,⟨(R u20 Z880 20),(R Z4983 u109 109),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1713,(R Z5639 u117 117),Z1713,Z1713⟩,⟨(R u20 Z2686 20),(R Z6783 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z325 71),Z4236,(R Z7659 u55 55),(R u71 Z325 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5247,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1866 u104 104),(R Z5839 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6894,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4404,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1274 121),(R Z5371 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u47 Z2200 47),Z6192,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3422,Z7055,Z3422,Z3422⟩⟩,⟨⟨(R Z702 u110 110),(R Z4628 u109 109),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1556,Z5492,Z1556,Z1556⟩,⟨(R u121 Z2547 121),(R Z6536 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,(R Z7250 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z7499,Z141⟩,⟨Z943,(R Z5008 u117 117),Z943,Z943⟩,⟨(R u106 Z1753 106),(R (R Z5683 u109 109) u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z2818 126),Z6811,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4283 u90 90) u109 109),(R Z7737 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1121,(R Z5283 u107 107),Z1121,Z1121⟩,⟨(R u40 Z1925 40),Z5968,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z3195 126),Z6925,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4455 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1368,(R Z5403 u90 90),Z1368,Z1368⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6272,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3470,Z7088,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z739 71),Z4667,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,Z5526,Z1590,Z1590⟩,⟨(R Z2612 u122 122),Z6660,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3689,Z7293,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7333 u28 28),(R u65 Z20 65)⟩,⟨Z800,(R Z4937 u90 90),Z800,Z800⟩,⟨Z1643,(R Z5582 u117 117),Z1643,Z1643⟩,⟨Z2657,Z6740,Z2657,Z2657⟩⟩,⟨⟨Z270,(R Z4091 u109 109),(R Z7568 u28 28),Z270⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5195 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1818,(R Z5734 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2956 121),(R Z6846 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4328,Z7785,(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R (R Z5319 u90 90) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z6044,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z6973,Z3326,Z3326⟩⟩,⟨⟨Z631,(R Z4518 u107 107),Z631,Z631⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5439 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6376,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3533,Z7174,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,Z7423,(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z4960,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1677 1),(R Z5619 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2674,Z6762,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z304 7),Z4203,Z7598,(R u7 Z304 7)⟩,⟨Z1070,Z5222,Z1070,Z1070⟩,⟨(R u40 Z1837 40),(R Z5809 u107 107),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u57 Z3022 57),(R Z6880 u55 55),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4372,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1222,(R Z5350 u90 90),Z1222,Z1222⟩,⟨(R u106 Z2164 106),Z6124,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3378,Z7012,Z3378,Z3378⟩⟩,⟨⟨Z670,(R Z4604 u107 107),Z670,Z670⟩,⟨Z1497,(R (R Z5473 u107 107) u109 109),Z1497,Z1497⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),Z6468,(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,⟨Z3609,Z7218,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,Z7472,(R u65 Z69 65)⟩,⟨Z897,Z4991,Z897,Z897⟩,⟨Z1735,(R Z5655 u109 109),Z1735,Z1735⟩,⟨Z2706,Z6793,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z329 71),(R Z4255 u90 90),(R Z7690 u28 28),(R u71 Z329 71)⟩,⟨Z1106,Z5252,Z1106,Z1106⟩,⟨(R Z1870 u104 104),Z5855,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z3105,(R Z6900 u55 55),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z575 76),Z4416,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1280 121),(R (R Z5385 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,Z6212,Z2247,Z2247⟩,⟨Z3428,Z7061,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4636 u109 109) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1564,Z5510,Z1564,Z1564⟩,⟨(R Z2582 u54 54),(R (R Z6568 u28 28) u55 55),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3642,Z7257,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3886,Z7508,(R Z190 u84 84)⟩,⟨Z961,(R Z5023 u107 107),Z961,Z961⟩,⟨(R u106 Z1758 106),Z5691,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6818,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4290 u90 90),(R Z7742 u28 28),(R u71 Z361 71)⟩,⟨Z1126,(R (R Z5288 u109 109) u117 117),Z1126,Z1126⟩,⟨Z1931,Z5980,Z1931,Z1931⟩,⟨(R u126 Z3203 126),Z6932,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4470,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1375,Z5419,Z1375,Z1375⟩,⟨(R u76 Z2288 76),Z6296,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3498,Z7100,Z3498,Z3498⟩⟩,⟨⟨(R Z754 u111 111),(R Z4680 u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1602 u127 127),Z5536,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2633,Z6713,Z2633,Z2633⟩,⟨Z3696,Z7298,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,Z7308,(R u1 Z6 1)⟩,⟨(R Z781 u12 12),Z4704,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1614,(R Z5552 u107 107),Z1614,Z1614⟩,⟨Z2643,(R Z6721 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4056,Z7516,(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,(R Z5030 u109 109),Z969,Z969⟩,⟨(R Z1788 u39 39),(R Z5719 u107 107),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 Z2933 57),Z6830,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4299 u90 90) u117 117),(R Z7750 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),Z5298,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1949 u54 54),Z6000,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u126 Z3302 126),Z6942,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4480 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1387,Z5425,Z1387,Z1387⟩,⟨(R u47 Z2306 47),Z6316,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3510,(R Z7129 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,(R Z7355 u28 28),(R u65 Z25 65)⟩,⟨Z811,(R (R Z4944 u90 90) u109 109),Z811,Z811⟩,⟨Z1653,(R Z5594 u117 117),Z1653,Z1653⟩,⟨Z2662,Z6749,Z2662,Z2662⟩⟩,⟨⟨Z290,Z4100,Z7581,Z290⟩,⟨Z1032,(R Z5201 u90 90),Z1032,Z1032⟩,⟨(R u40 Z1823 40),(R (R Z5791 u107 107) u109 109),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u121 Z2961 121),(R Z6855 u55 55),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4343,Z7813,(R u65 Z431 65)⟩,⟨(R u20 Z1183 20),(R Z5328 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u56 (R u40 Z2046 40) 56),(R Z6064 u28 28),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨Z3339,(R Z6982 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z650 u109 109),Z4534,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5447,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u47 (R Z2423 u39 39) 47),(R Z6412 u28 28),(R u47 (R Z2423 u39 39) 47),(R u47 (R Z2423 u39 39) 47)⟩,⟨Z3568,Z7193,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,(R Z7443 u55 55),(R u1 Z42 1)⟩,⟨(R u20 Z866 20),(R Z4971 u109 109),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u65 Z1698 65),(R Z5626 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6768,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z4221 u109 109),(R Z7632 u55 55),(R (R u7 Z317 7) u39 39)⟩,⟨Z1076,(R Z5238 u107 107),Z1076,Z1076⟩,⟨Z1853,(R Z5821 u109 109),Z1853,Z1853⟩,⟨(R u57 Z3034 57),Z6887,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z512,(R Z4388 u107 107),Z512,Z512⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5357 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6156,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3386,(R Z7026 u55 55),Z3386,Z3386⟩⟩,⟨⟨Z680,(R Z4616 u107 107),Z680,Z680⟩,⟨(R u126 Z1536 126),(R Z5479 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2507,(R Z6496 u28 28),Z2507,Z2507⟩,⟨Z3615,(R Z7238 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R Z7488 u55 55),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),Z4997,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1741,(R Z5673 u107 107),Z1741,Z1741⟩,⟨Z2738,Z6799,Z2738,Z2738⟩⟩,⟨⟨Z334,(R Z4265 u90 90),Z7701,Z334⟩,⟨Z1112,Z5262,Z1112,Z1112⟩,⟨(R Z1894 u39 39),Z5918,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z3118 u122 122),(R Z6916 u55 55),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4439 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5392 u90 90) u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2267 u12 12),Z6244,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3446,Z7073,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),Z4652,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1571 63),Z5516,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2596,(R Z6600 u55 55),Z2596,Z2596⟩,⟨Z3651,(R Z7271 u55 55),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,Z7316,(R u1 Z13 1)⟩,⟨Z788,Z4922,Z788,Z788⟩,⟨Z1633,(R Z5559 u109 109),Z1633,Z1633⟩,⟨Z2647,(R Z6730 u55 55),Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4073,(R Z7524 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z976 20),Z5037,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1794,(R Z5725 u109 109),Z1794,Z1794⟩,⟨(R u57 Z2941 57),Z6837,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4318,(R Z7764 u28 28),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),Z5305,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6016,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3317,Z6955,Z3317,Z3317⟩⟩,⟨⟨Z605,Z4493,Z605,Z605⟩,⟨Z1391,Z5431,Z1391,Z1391⟩,⟨(R u62 Z2356 62),Z6344,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3521,Z7148,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R Z7382 u55 55),(R u65 Z29 65)⟩,⟨(R u1 Z828 1),(R Z4950 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1657,Z5601,Z1657,Z1657⟩,⟨Z2666,Z6753,Z2666,Z2666⟩⟩,⟨⟨Z294,Z4113,(R Z7588 u28 28),Z294⟩,⟨Z1046,Z5208,Z1046,Z1046⟩,⟨Z1828,(R Z5797 u107 107),Z1828,Z1828⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6863,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4352,Z7838,(R (R Z462 u12 12) u42 42)⟩,⟨(R u20 Z1193 20),(R Z5341 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u40 (R Z2052 u39 39) 40),Z6080,(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨Z3353,(R Z6993 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z654,(R (R Z4592 u107 107) u109 109),Z654,Z654⟩,⟨Z1475,Z5452,Z1475,Z1475⟩,⟨(R u47 Z2458 47),Z6428,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3575,(R Z7201 u55 55),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3839,(R Z7451 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z877 20),Z4979,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u65 Z1704 65),Z5632,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2683 56),Z6777,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4228,Z7639,(R u71 Z321 71)⟩,⟨Z1088,Z5242,Z1088,Z1088⟩,⟨Z1860,(R Z5830 u109 109),Z1860,Z1860⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6891 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4396,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5366 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2194 47),Z6180,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3413,Z7042,Z3413,Z3413⟩⟩,⟨⟨Z692,(R Z4624 u109 109),Z692,Z692⟩,⟨Z1553,(R Z5486 u109 109),Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6520,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7246,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,Z7492,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z921 20),Z5005,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u106 Z1749 106),(R Z5678 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6807,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4272 u90 90),(R Z7729 u55 55),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1116,(R Z5279 u107 107),Z1116,Z1116⟩,⟨(R (R Z1922 u109 109) u117 117),Z5960,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z3123 u122 122),Z6921,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z585 76),Z4445,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1361,(R Z5398 u90 90),Z1361,Z1361⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6256 u28 28),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3456,(R Z7081 u55 55),Z3456,Z3456⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z4659 u117 117),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1581,(R Z5523 u107 107),Z1581,Z1581⟩,⟨(R Z2608 u122 122),Z6640,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3666,(R Z7282 u55 55),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,Z7325,(R u1 Z17 1)⟩,⟨(R u76 Z795 76),Z4930,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1639,Z5566,Z1639,Z1639⟩,⟨Z2652,Z6735,Z2652,Z2652⟩⟩,⟨⟨Z267,(R Z4086 u107 107),Z7548,Z267⟩,⟨(R u20 Z983 20),Z5045,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1815 u107 107),(R Z5730 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6841 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4322,Z7772,(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R Z5315 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6032,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3321,Z6965,Z3321,Z3321⟩⟩,⟨⟨Z621,(R Z4500 u117 117),Z621,Z621⟩,⟨Z1427,Z5436,Z1427,Z1427⟩,⟨(R u62 Z2368 62),Z6360,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3528,(R Z7157 u55 55),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R Z7413 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4955,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z5606,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2671 56),Z6757,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z298,(R Z4191 u90 90),(R Z7593 u28 28),Z298⟩,⟨Z1051,Z5215,Z1051,Z1051⟩,⟨Z1833,(R (R Z5803 u107 107) u117 117),Z1833,Z1833⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6870,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4356 u117 117),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5346 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u57 Z2102 57),Z6112,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3373,(R Z6999 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z663,(R Z4598 u107 107),Z663,Z663⟩,⟨Z1490,Z5458,Z1490,Z1490⟩,⟨(R u40 Z2465 40),Z6452,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3593,Z7206,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,Z7464,(R u65 Z66 65)⟩,⟨Z881,Z4984,Z881,Z881⟩,⟨Z1715,Z5641,Z1715,Z1715⟩,⟨Z2694,Z6786,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z326 71),Z4246,(R Z7672 u55 55),(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5249 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1867 u104 104),Z5841,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6895,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4407 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1276 121),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u47 Z2206 47),(R Z6196 u28 28),(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3424,Z7056,Z3424,Z3424⟩⟩,⟨⟨(R Z703 u110 110),(R Z4631 u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u63 Z1557 63),(R Z5495 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2548 121),(R Z6544 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R Z7253 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3882,(R Z7500 u55 55),(R Z163 u12 12)⟩,⟨Z954,Z5010,Z954,Z954⟩,⟨(R u106 Z1755 106),(R Z5685 u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6814,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4284 u90 90) u109 109),(R Z7739 u28 28),(R u7 Z342 7)⟩,⟨Z1123,(R Z5285 u109 109),Z1123,Z1123⟩,⟨(R u40 Z1926 40),Z5972,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u126 Z3197 126),Z6926,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4456 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1369,(R (R Z5404 u90 90) u117 117),Z1369,Z1369⟩,⟨Z2285,Z6280,Z2285,Z2285⟩,⟨Z3471,Z7095,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),Z4668,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1591,(R Z5528 u117 117),Z1591,Z1591⟩,⟨Z2613,(R Z6672 u55 55),Z2613,Z2613⟩,⟨Z3690,Z7294,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R Z7342 u55 55),(R u65 Z21 65)⟩,⟨(R u76 Z801 76),(R Z4939 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1644,Z5587,Z1644,Z1644⟩,⟨Z2658,Z6741,Z2658,Z2658⟩⟩,⟨⟨Z271,(R Z4092 u109 109),Z7569,Z271⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5196 u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u40 Z1819 40),Z5736,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2957 121),(R (R Z6847 u28 28) u55 55),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4334 u107 107),(R Z7793 u55 55),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R Z5320 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6048,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3328,Z6975,Z3328,Z3328⟩⟩,⟨⟨Z637,(R Z4523 u109 109),Z637,Z637⟩,⟨Z1447,Z5441,Z1447,Z1447⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6380,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3534,Z7175,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,Z7427,(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z4962 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R Z5620 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2675 20),(R Z6763 u55 55),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z308 7),Z4204,Z7599,(R u7 Z308 7)⟩,⟨(R Z1072 u117 117),(R Z5227 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1846,(R (R Z5812 u107 107) u117 117),Z1846,Z1846⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6883 u55 55),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4374,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1229 u84 84),(R Z5352 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u106 Z2171 106),Z6128,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3380,(R Z7015 u55 55),Z3380,Z3380⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4607 u107 107) u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1498,(R Z5474 u107 107),Z1498,Z1498⟩,⟨(R (R (R Z2502 u104 104) u110 110) u111 111),Z6472,(R (R (R Z2502 u104 104) u110 110) u111 111),(R (R (R Z2502 u104 104) u110 110) u111 111)⟩,⟨Z3610,Z7220,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R Z7473 u55 55),(R u65 Z70 65)⟩,⟨Z909,(R Z4993 u107 107),Z909,Z909⟩,⟨(R Z1736 u42 42),Z5656,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6794,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4256 u90 90),(R Z7693 u28 28),(R u71 Z330 71)⟩,⟨Z1107,(R Z5254 u117 117),Z1107,Z1107⟩,⟨Z1871,Z5874,Z1871,Z1871⟩,⟨Z3114,Z6901,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z577 76),(R Z4434 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1296,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1296,Z1296⟩,⟨Z2248,Z6220,Z2248,Z2248⟩,⟨Z3430,Z7064,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),(R Z4643 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1565,(R Z5512 u107 107),Z1565,Z1565⟩,⟨Z2584,Z6576,Z2584,Z2584⟩,⟨Z3644,Z7258,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,Z3915,(R Z7512 u28 28),Z194⟩,⟨(R Z964 u84 84),(R Z5024 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1761,Z5696,Z1761,Z1761⟩,⟨(R (R Z2876 u120 120) u127 127),Z6820,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4291 u90 90),(R Z7744 u28 28),(R u71 Z362 71)⟩,⟨Z1127,(R Z5290 u109 109),Z1127,Z1127⟩,⟨Z1933,Z5984,Z1933,Z1933⟩,⟨(R u126 Z3208 126),Z6934,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4472,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1376,Z5420,Z1376,Z1376⟩,⟨(R u47 Z2296 47),Z6300,(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨Z3501,Z7101,Z3501,Z3501⟩⟩,⟨⟨Z758,Z4686,Z758,Z758⟩,⟨(R Z1603 u127 127),Z5537,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2634 u55 55),Z6714,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3725,Z7300,Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40667 ok40667)
