import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s40165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457387) (lf 828759099868315690) (lf 57349)) (node (lf 22542605918217) (lf 105561572507688) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 112158642618444) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 1103496271203270726) (lf 7315742821) (lf 7315742821))) (node (node (lf 1663115) (lf 1008900880973791243) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 900814490588217388) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 1103475376321282056) (lf 14027432081) (lf 14027432081)) (node (lf 7986798647) (lf 6494019600652427411464) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677893651) (lf 123153758814219) (lf 1677893651) (lf 1677893651)) (node (lf 8523358271) (lf 8486457137089800208438) (lf 8523358271) (lf 8523358271)) (node (lf 52232909840411) (lf 1103496267847827476) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 7305649320498383061004) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 900803496814116888) (lf 14966841503) (lf 14966841503)) (node (lf 125907840344261) (lf 1035933475868033088) (lf 125907840344261) (lf 125907840344261)) (node (lf 140752589668560) (lf 1130500274902138922) (lf 140752589668560) (lf 140752589668560)) (node (lf 3547567) (lf 738675007189975066) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3473785) (lf 8191246178216592326704) (lf 1335443)) (node (lf 1417261) (lf 112158642372648) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 1035944469642133588) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438324303) (lf 1130525566220091472) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385035) (lf 954868679756480519) (lf 385035) (lf 385035)) (node (lf 12953460911) (lf 954857687458938924) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 134699301928968) (lf 14295916691) (lf 14295916691)) (node (lf 2056429) (lf 101164197281800) (lf 2056429) (lf 2056429))) (node (node (lf 1253523) (lf 136348771008632) (lf 1253523) (lf 1253523)) (node (lf 105015575691422) (lf 1026920777712959542) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321755) (lf 1130514567479771162) (lf 6510321755) (lf 6510321755)) (node (lf 3244321) (lf 891789697939456012) (lf 3244321) (lf 3244321))) (node (node (lf 11208532131) (lf 981868288764755992) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 954873079279550536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1603336999258325028) (lf 1103486374122078256) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342667) (lf 891797394520850458) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 936859785516154954) (lf 11074084997)) (node (lf 95119232770189) (lf 123152416636968) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 9150621008329054142554) (lf 6376005711) (lf 6376005711)) (node (lf 2105521) (lf 7674476113383164837896) (lf 2105521) (lf 2105521))) (node (node (lf 927837191354318986) (lf 1035937872303685639) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1396180759832092710) (lf 1035922480751755308) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 12544200348022960848916) (lf 1130500272888872972) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1720444884563640414) (lf 8781541966586139164680) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12416393353) (lf 7527046284777389129752) (lf 12416393353) (lf 12416393353)) (node (lf 1153027620096901296) (lf 9150485886046581620800) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1008927827197329612) (lf 1103490771363348516) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3391789) (lf 7453223277486374420500) (lf 3391789) (lf 3391789))) (node (node (lf 6778331173) (lf 1116976278928293912) (lf 6778331173) (lf 6778331173)) (node (lf 48933166964745) (lf 9150611991234194735176) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007335) (lf 134703329247300) (lf 15504007335) (lf 15504007335)) (node (lf 3539285) (lf 1071957877390688292) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760533807327459983364) (lf 116553870016519) (lf 936856480538820676) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 8412535047308448284716) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1117018059967381604) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 7305604282303086018568) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 116556688949259) (lf 14026940553) (lf 14026940553)) (node (lf 136901614297241) (lf 8265042165009354391606) (lf 136901614297241) (lf 136901614297241)) (node (lf 135254830104774) (lf 1130488178797658132) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260675) (lf 8191020978444014092300) (lf 3260675) (lf 3260675))) (node (node (lf 6241345549) (lf 7527136356769936703512) (lf 6241345549) (lf 6241345549)) (node (lf 15235375299) (lf 8265123235300205346880) (lf 15235375299) (lf 15235375299)) (node (lf 14967070879) (lf 138001058676774) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 101165002588180) (lf 3408183) (lf 3408183))) (node (node (lf 56628540153895) (lf 954863182198259752) (lf 56628540153895) (lf 56628540153895)) (node (lf 936859236700815496) (lf 8412697194487219961932) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1876169) (lf 1130517868430622782) (lf 1876169) (lf 1876169)) (node (lf 3440993) (lf 882806693175001126) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286727) (lf 3285391) (lf 101166478983210) (lf 286727)) (node (lf 1333088032240467976) (lf 1008916274136809512) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535388921869) (lf 981901274113589332) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 1103503967784779846) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 1116987274916986924) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622121) (lf 8265060173910305767468) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101206673) (lf 134702523547656) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 8781415865796572561416) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704458261) (lf 1117018059967332363) (lf 5704458261) (lf 5704458261)) (node (lf 4228309023) (lf 8265123229802647207990) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955624935450) (lf 1103503964429336596) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211535) (lf 828753600296828940) (lf 3211535) (lf 3211535))) (node (node (lf 532505) (lf 8412634115505134338072) (lf 532505) (lf 532505)) (node (lf 117111747289221) (lf 7822338331533634011208) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 1103489672254357546) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 765696604954247194) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 3219847) (lf 909831590682116158) (lf 1089541)) (node (lf 59926403964965) (lf 1035944469373550632) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 116556689129556) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584176538449985582) (lf 138003608223832) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 647215) (lf 1008911876090232843) (lf 647215) (lf 647215)) (node (lf 12953460881) (lf 981879283881033772) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 1130534357481406472) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 7674701293364533772296) (lf 2105581) (lf 2105581))) (node (node (lf 12282224787) (lf 900803493189976088) (lf 12282224787) (lf 12282224787)) (node (lf 106115691421881) (lf 9150620988537844842550) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510321749) (lf 1130534358689366042) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 6493947549655459119124) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 8486511163792654336024) (lf 11476983971) (lf 11476983971)) (node (lf 13490512067) (lf 8412697192288196706376) (lf 13490512067) (lf 13490512067)) (node (lf 15369789605) (lf 1130512369932877872) (lf 15369789605) (lf 15369789605)) (node (lf 3178833) (lf 7453232293481722200100) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 774702701744422923) (lf 7674728344649111994430) (lf 13221601413)) (node (lf 103915728511117) (lf 1117018059967332392) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 1117012562812010586) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 6272559592575707807752) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 981896878281670732) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 7379562420672666271798) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 1103489670241091596) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105593) (lf 5682263784414951669772) (lf 2105593) (lf 2105593))) (node (node (lf 253979) (lf 774702705905336344) (lf 253979) (lf 253979)) (node (lf 5570601027) (lf 8265060184905422045248) (lf 5570601027) (lf 5570601027)) (node (lf 69825364451407) (lf 1103496268921569316) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178801) (lf 828753600833699860) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565667) (lf 918828887084204072) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 1035937873914544200) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 138002266783818) (lf 16577781959) (lf 16577781959)) (node (lf 3277145) (lf 7453376408669798318116) (lf 3277145) (lf 3277145)))) (node (node (node (lf 83572548509828) (lf 125351036780555) (lf 8781560015069509140550) (lf 83572548509828)) (node (lf 4228243495) (lf 7379562415175108132908) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 126452293779558) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 828752500516749320) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1035947767908483083) (lf 1812111379) (lf 1812111379)) (node (lf 136351858475160) (lf 9150485880549023481910) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526426865737) (lf 1130494775867523092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 6272586616372495335436) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 8412580072309605793816) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 9150566950839874437184) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018385) (lf 1130512369261789222) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 8191210134026410508308) (lf 3359035) (lf 3359035))) (node (node (lf 88859811084653856798556166) (lf 1035927976698888232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 981896877409255500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084363) (lf 1130525565012131902) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391845) (lf 101166210547750) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 909828291610361904) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 1117002666804314152) (lf 7181033515) (lf 7181033515)) (node (lf 59928551661581) (lf 8486511196778003169364) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941677) (lf 1130517869235929162) (lf 1941677) (lf 1941677))) (node (node (lf 918813498284261508) (lf 954863185889493046) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91880723694654925561987088) (lf 9150503889449974857772) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933443) (lf 1103489669972656136) (lf 5704933443) (lf 5704933443)) (node (lf 25233924214) (lf 7453277314084833198088) (lf 25233924214) (lf 25233924214))) (node (node (lf 117108257235077) (lf 1117019159478976523) (lf 117108257235077) (lf 117108257235077)) (node (lf 96114251527134608588390430) (lf 9150566945342316298294) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245066907) (lf 1130493676758532122) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 855785093665898508) (lf 3326223) (lf 3326223))) (node (node (lf 794689) (lf 8265096191712208519192) (lf 794689) (lf 794689)) (node (lf 7822338331541218279556) (lf 8486421118188385828936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789635) (lf 1103496269324222506) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 855785094605422618) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 909834889216999492) (lf 4630585349)) (node (lf 59926403915789) (lf 1008926169741606952) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 1008926170412744794) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407076245678) (lf 5460866824533992112136) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 1116998270033264704) (lf 1433745) (lf 1433745)) (node (lf 100067571941522) (lf 8486511174787770613804) (lf 100067571941522) (lf 100067571941522)) (node (lf 51132995624981) (lf 1130488178260787212) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007261) (lf 7674728314962298044424) (lf 2007261) (lf 2007261))) (node (node (lf 1253401) (lf 1008889885857480728) (lf 1253401) (lf 1253401)) (node (lf 141300197744817) (lf 1116992771602710582) (lf 141300197744817) (lf 141300197744817)) (node (lf 761941) (lf 1130496975964553252) (lf 761941) (lf 761941)) (node (lf 3309863) (lf 7305604288900155785236) (lf 3309863) (lf 3309863))) (node (node (lf 15235113123) (lf 8486529178191163850776) (lf 15235113123) (lf 15235113123)) (node (lf 15503843527) (lf 981894678385999944) (lf 15503843527) (lf 15503843527)) (node (lf 9003074083391570215076) (lf 1130517867491098672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293521) (lf 8781415881189735350308) (lf 3293521) (lf 3293521)))) (node (node (node (lf 7231862348606289805445) (lf 1008889888743620632) (lf 891817185730150462) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 136347495776296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448523) (lf 1026943868799320160) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 7231790284410349322248) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 1117004865827602439) (lf 5435957257) (lf 5435957257)) (node (lf 12416639143) (lf 8265006136212335362102) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269653250196) (lf 1103492968776024076) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105537) (lf 6493920523659648335884) (lf 2105537) (lf 2105537))) (node (node (lf 86871821664394) (lf 7822239225953552613400) (lf 86871821664394) (lf 86871821664394)) (node (lf 13356277955) (lf 9150503900445091135552) (lf 13356277955) (lf 13356277955)) (node (lf 12913288357932668928030) (lf 1130525563267301412) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309873) (lf 765693306419363860) (lf 3309873) (lf 3309873))) (node (node (lf 1026915284114751620) (lf 1026915279751708712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 8043735291414593568844) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 16845832280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 8781541981979301953572) (lf 3473755) (lf 3473755)))) (node (node (node (lf 109961364504713) (lf 7113867275) (lf 1071965570348023878) (lf 109961364504713)) (node (lf 11879702695) (lf 8412580083304722071596) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 1130480481410842632) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 7674584199774221926408) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 1117012562409111563) (lf 12013707411) (lf 12013707411)) (node (lf 21072691242) (lf 8265060179407863906358) (lf 21072691242) (lf 21072691242)) (node (lf 53332287234073) (lf 138001058529300) (lf 53332287234073) (lf 53332287234073)) (node (lf 3383707) (lf 7305604284502109274124) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 864774699795087384) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 1008911876761583680) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510288977) (lf 1130517866820010022) (lf 6510288977) (lf 6510288977)) (node (lf 3506491) (lf 882786896731209748) (lf 3506491) (lf 3506491))) (node (node (lf 127005875298467) (lf 918839882200645672) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 9150593979034708475980) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930564976683) (lf 1103496271069052996) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539301) (lf 7674728331454972461094) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 7674728336952530599984) (lf 1597573)) (node (lf 783720904639398026) (lf 1008918473160097832) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114897932) (lf 8486529211176512684116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 1103512764146368586) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 1008906381418037302) (lf 139275) (lf 139275)) (node (lf 11215908654132681310224) (lf 8412670155297269645356) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12470404363979179180050) (lf 1103492968507588616) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056411) (lf 882806691161735176) (lf 2056411) (lf 2056411))) (node (node (lf 954846693886673028) (lf 136348770959466) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565935550638) (lf 1008906379203444790) (lf 105565935550638) (lf 105565935550638)) (node (lf 9224371956933029609626) (lf 138001058578458) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473693) (lf 936849886958714892) (lf 3473693) (lf 3473693))) (node (node (lf 1335331) (lf 9150539907251877609496) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 8043735289215570313288) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1035953273856082082) (lf 1103512761998884906) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162443) (lf 936849887898239002) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 936857586492899398) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 1117012562409111592) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854109071898083468) (lf 1026940568922259546) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941713) (lf 6493884492663606050824) (lf 1941713) (lf 1941713))) (node (node (lf 1695883) (lf 918844284475113544) (lf 1695883) (lf 1695883)) (node (lf 20669825044) (lf 1026915280154820652) (lf 20669825044) (lf 20669825044)) (node (lf 51132995510293) (lf 1130494775330652172) (lf 51132995510293) (lf 51132995510293)) (node (lf 1810621) (lf 7453376393276635529224) (lf 1810621) (lf 1810621))) (node (node (lf 5972893705) (lf 1116976278524985368) (lf 5972893705) (lf 5972893705)) (node (lf 9445602264933595545776) (lf 8265042170506912530496) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832853197) (lf 138001058660388) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 6125057704176870785044) (lf 3162411) (lf 3162411))) (node (node (lf 6778298403) (lf 9150620972045170425880) (lf 6778298403) (lf 6778298403)) (node (lf 48933166964805) (lf 9150593976835685220424) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219110) (lf 1103512762401538096) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375445) (lf 792723700276658212) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 100059182333963) (lf 7674737355146901635140) (lf 1122313)) (node (lf 1433647) (lf 7527091331768779194412) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 123153758896224) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 666607517547266056) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 1035944469373550603) (lf 9731940489) (lf 9731940489)) (node (lf 12819292327) (lf 9150449851752004452406) (lf 12819292327) (lf 12819292327)) (node (lf 16577716423) (lf 1103503963892465676) (lf 16577716423) (lf 16577716423)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139))) (node (node (lf 221205) (lf 8486322012608304431128) (lf 221205) (lf 221205)) (node (lf 13624729795) (lf 8486457142587358347328) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195679) (lf 1130496976098770982) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473717) (lf 792714904183635988) (lf 3473717) (lf 3473717))) (node (node (lf 1368103) (lf 94566456066088) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 954875278302806092) (lf 14027399365) (lf 14027399365)) (node (lf 2040039) (lf 138004682702958) (lf 2040039) (lf 2040039)) (node (lf 3244383) (lf 828759099599880230) (lf 3244383) (lf 3244383)))) (node (node (node (lf 614411) (lf 8456044555) (lf 1071967769371279434) (lf 614411)) (node (lf 12819226795) (lf 7527172396562072010796) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556937) (lf 1103472077786349576) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 7231871349203642138632) (lf 8121147495) (lf 8121147495))) (node (node (lf 1728659) (lf 1035951066443415563) (lf 1728659) (lf 1728659)) (node (lf 12953559213) (lf 918834387998048310) (lf 12953559213) (lf 12953559213)) (node (lf 12691900407449987481624) (lf 1130511268542185492) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3260681) (lf 8781343810401557757964) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 8265042148516679974936) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 1026926275271098432) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564942032) (lf 1130525563401519142) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375425) (lf 909808494495481876) (lf 3375425) (lf 3375425))) (node (node (lf 126456052375714) (lf 1026926274868150312) (lf 126456052375714) (lf 126456052375714)) (node (lf 927853687049044106) (lf 1026932873683042380) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355938164705535279146) (lf 1103503967650562116) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539303) (lf 891803991590617126) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 90117) (lf 3506539) (lf 7305703380186586021930) (lf 90117)) (node (lf 26940786663433) (lf 918844280247222312) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 1117004866230616140) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 1130517868967493702) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155085) (lf 1026915279751708679) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 9150485875051465343020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206729) (lf 1130496974085505032) (lf 15101206729) (lf 15101206729)) (node (lf 2040055) (lf 828755799051681800) (lf 2040055) (lf 2040055))) (node (node (lf 172051) (lf 123154631475296) (lf 172051) (lf 172051)) (node (lf 69823350956087) (lf 954863183674900534) (lf 69823350956087) (lf 69823350956087)) (node (lf 50033349713947) (lf 1130517865612050452) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 7453223273088327909388) (lf 3244301) (lf 3244301))) (node (node (lf 253977) (lf 7822338305145354944536) (lf 253977) (lf 253977)) (node (lf 125908377215173) (lf 1116998268758081600) (lf 125908377215173) (lf 125908377215173)) (node (lf 140752589652176) (lf 134702523826218) (lf 140752589652176) (lf 140752589652176)) (node (lf 3178821) (lf 828753601236353050) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3506553) (lf 8781541988576371720240) (lf 1597587)) (node (lf 26941055131685) (lf 981901273039798312) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 9150621005030519259220) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 1103512764549021776) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647179) (lf 954868679756480523) (lf 647179) (lf 647179)) (node (lf 106114751766673) (lf 8265123224305089069100) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 1103503963624030216) (lf 1794259) (lf 1794259)) (node (lf 2056413) (lf 1071957875511640072) (lf 2056413) (lf 2056413))) (node (node (lf 12282224793) (lf 774702701744554008) (lf 12282224793) (lf 12282224793)) (node (lf 1581121) (lf 9150611981338590085174) (lf 1581121) (lf 1581121)) (node (lf 6241869909) (lf 1130517866014703642) (lf 6241869909) (lf 6241869909)) (node (lf 3277089) (lf 6051225691885624573972) (lf 3277089) (lf 3277089))) (node (node (lf 11476967587) (lf 9150566928849641881624) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347334) (lf 9150539933640156676168) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134568224772871192612) (lf 1130507971886301232) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3391821) (lf 909811793030365210) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 111063023157322) (lf 13221568645)) (node (lf 103915460059277) (lf 1117015860944044072) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 1035947769519194202) (lf 7449747535) (lf 7449747535)) (node (lf 1712305) (lf 5682263782215928414216) (lf 1712305) (lf 1712305))) (node (node (lf 1187857) (lf 1035937872303685643) (lf 1187857) (lf 1187857)) (node (lf 170432221659191) (lf 1116987273641803820) (lf 170432221659191) (lf 170432221659191)) (node (lf 12544200349672429617172) (lf 134702523580428) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1720444884563640382) (lf 7674755336560062316552) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 101715094446217) (lf 7822194189957278826520) (lf 101715094446217) (lf 101715094446217)) (node (lf 1597507) (lf 900825487046672448) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1130512369127571492) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 738671708655091732) (lf 3440941) (lf 3440941))) (node (node (lf 6778363941) (lf 819749693805658152) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852101) (lf 1026930674659786824) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 134703463465030) (lf 16577847527) (lf 16577847527)) (node (lf 3178841) (lf 7305793448880598712356) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79791760605864921497911300) (lf 116553870016523) (lf 7674755370644922777670) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 819749697295401004) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 125352782151780) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 693629115311538184) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 116557561708628) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184537) (lf 8412616117599299239990) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332287332425) (lf 1103472078591655956) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 8781316788803793485836) (lf 3293443) (lf 3293443))) (node (node (lf 172045) (lf 7822284261949826400280) (lf 172045) (lf 172045)) (node (lf 8338874188302428700867) (lf 8412697187890150195264) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926708908190) (lf 1103486373450989606) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 7231979442191768993812) (lf 3424567) (lf 3424567))) (node (node (lf 56628540137507) (lf 981884780365135912) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663051) (lf 8486484170782192386124) (lf 1663051) (lf 1663051)) (node (lf 16711983305) (lf 134702925807678) (lf 16711983305) (lf 16711983305)) (node (lf 3490145) (lf 891813892429758502) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3309935) (lf 7453376411968333201450) (lf 286731)) (node (lf 1333091880732491784) (lf 1026930672914726952) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 42336231399437) (lf 9150566961834990714964) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 1130525565549002822) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 94567329153068) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605737) (lf 8412634126500250615852) (lf 35737416605737) (lf 35737416605737)) (node (lf 8265082710607389065360) (lf 138001058430984) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023607) (lf 828759097586614280) (lf 2023607) (lf 2023607))) (node (node (lf 172037) (lf 1117018061242564708) (lf 172037) (lf 172037)) (node (lf 8523341879) (lf 8412697182392592056374) (lf 8523341879) (lf 8523341879)) (node (lf 12765561280206010400794) (lf 1130525562193559572) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244303) (lf 7305658327697637818380) (lf 3244303) (lf 3244303))) (node (node (lf 794649) (lf 918817893981454360) (lf 794649) (lf 794649)) (node (lf 125907840311429) (lf 8043699260418551283784) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181492323) (lf 1130511270018580522) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 8191120065332397817882) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 3375485) (lf 936853188446388286) (lf 872488965)) (node (lf 59926403964941) (lf 116555346772008) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301325) (lf 1117009264277127252) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503584176538181550126) (lf 134706147213400) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81605370723245044590002182) (lf 1026926274868150283) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 9150566939844758159404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 1103463281961631756) (lf 1744981) (lf 1744981)) (node (lf 2105565) (lf 855758701897170952) (lf 2105565) (lf 2105565))) (node (node (lf 1499283) (lf 918817891967893528) (lf 1499283) (lf 1499283)) (node (lf 106115691421873) (lf 1035927978309894198) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510321741) (lf 1103473179177041956) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 828747003763834900) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 1008889886529028120) (lf 12013854883) (lf 12013854883)) (node (lf 13893181639) (lf 8486484168583169130568) (lf 13893181639) (lf 13893181639)) (node (lf 125909316706469) (lf 1103492971191943216) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211601) (lf 747687704002871332) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 900803493189845003) (lf 882809986475393086) (lf 11074183301)) (node (lf 103915460010125) (lf 125352782102568) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 8486529217773582450784) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 6493920521460625080328) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 1008918476045942860) (lf 5435957261) (lf 5435957261)) (node (lf 12416639155) (lf 7527136373262611120182) (lf 12416639155) (lf 12416639155)) (node (lf 1098999269653364884) (lf 1130511268005314572) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249018081) (lf 6051198665889813790732) (lf 17249018081) (lf 17249018081))) (node (node (lf 221203) (lf 9150359763266782461976) (lf 221203) (lf 221203)) (node (lf 5033746499) (lf 8412634137495366893632) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451359) (lf 1130517866685792292) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211569) (lf 7010528441314304147476) (lf 3211569) (lf 3211569))) (node (node (lf 125905692565637) (lf 954857684640038952) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101460473106039078920) (lf 1117002666804592712) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16577781927) (lf 134704134553680) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 7674737337554715590692) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900803498022609028) (lf 125353654517800) (lf 936857580050448454) (lf 900803498022609028)) (node (lf 7449468967) (lf 7527136367765052981292) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1117019159881777254) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 7231862342004387381256) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 1035947770391609434) (lf 5570207763) (lf 5570207763)) (node (lf 1116998273120780440) (lf 900819989488533558) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 48933972287513) (lf 1130496974890811412) (lf 48933972287513) (lf 48933972287513)) (node (lf 3449251) (lf 828747003226963980) (lf 3449251) (lf 3449251))) (node (node (lf 253979) (lf 8486367048604578218008) (lf 253979) (lf 253979)) (node (lf 55531042054213) (lf 981890280339488832) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338137) (lf 1103492970520854566) (lf 6510338137) (lf 6510338137)) (node (lf 3391803) (lf 7305793440084505690132) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120685952419553286) (lf 100062672109608) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 8412724216084984234060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084331) (lf 1130534361105285182) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424613) (lf 999900283486847014) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 101166881636400) (lf 1138821)) (node (lf 7181000739) (lf 109959619084328) (lf 7181000739) (lf 7181000739)) (node (lf 100344827939109294114947140) (lf 1008922871877861460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 134703731114058) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 981884780365135879) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681343016) (lf 918828890439909420) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5704933395) (lf 1130511267736879112) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161176) (lf 7674638242969750470664) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 83572884127876) (lf 1117019160754192486) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115691372719) (lf 981884782781349942) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245001371) (lf 1130494776270176282) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 882806691430170636) (lf 3490073) (lf 3490073))) (node (node (lf 4362280977) (lf 8412670144302153367576) (lf 4362280977) (lf 4362280977)) (node (lf 8412634141899923931268) (lf 918844282260521032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789603) (lf 1130517867088445482) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 882806692369694746) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 936856486981271620) (lf 2483134469)) (node (lf 11068262641749675245580) (lf 1026940568519524392) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707800064226900869260) (lf 9150593986731289870426) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958097) (lf 5682227753418909384712) (lf 1958097) (lf 1958097))) (node (node (lf 1695889) (lf 105561572507655) (lf 1695889) (lf 1695889)) (node (lf 2523172) (lf 1008900881645305900) (lf 2523172) (lf 2523172)) (node (lf 51133264076869) (lf 1103472078054785036) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007229) (lf 882780299661443080) (lf 2007229) (lf 2007229))) (node (node (lf 1677893641) (lf 1026904284635398168) (lf 1677893641) (lf 1677893641)) (node (lf 106115557171377) (lf 7527172407557188288576) (lf 106115557171377) (lf 106115557171377)) (node (lf 761933) (lf 1103478676735262756) (lf 761933) (lf 761933)) (node (lf 3326247) (lf 7453178241490100633620) (lf 3326247) (lf 3326247))) (node (node (lf 8338730055520019054755) (lf 1026904285038542872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177416278210) (lf 8412724213885960978504) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1892455) (lf 134701986283568) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 828759099465662500) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73735) (lf 94560953106439) (lf 8191246185913173721150) (lf 73735)) (node (lf 8707709976289488486540) (lf 8456585256) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448519) (lf 9150621011627589025888) (lf 14027448519) (lf 14027448519)) (node (lf 2056437) (lf 7305577260705321746440) (lf 2056437) (lf 2056437))) (node (node (lf 401425) (lf 1117004865827602443) (lf 401425) (lf 401425)) (node (lf 135802102669479) (lf 8412580088802280210486) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005383) (lf 1130514566540247052) (lf 14967005383) (lf 14967005383)) (node (lf 17248821441) (lf 828743704692031500) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590588432522) (lf 8043600154838469885976) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713411) (lf 8043735284817523802176) (lf 13624713411) (lf 13624713411)) (node (lf 12913288357382577569822) (lf 1103512761596231716) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3375413) (lf 828759098391920660) (lf 3375413) (lf 3375413))) (node (node (lf 125355399856260) (lf 1035922479140667432) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399367) (lf 8265096220299510841420) (lf 14027399367) (lf 14027399367)) (node (lf 1892581) (lf 134705074077790) (lf 1892581) (lf 1892581)) (node (lf 3490139) (lf 936838888352776228) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106507) (lf 9329000488) (lf 8781650087062056714310) (lf 106507)) (node (lf 12819243183) (lf 864785693569187884) (lf 12819243183) (lf 12819243183)) (node (lf 14027448525) (lf 1103463281693196296) (lf 14027448525) (lf 14027448525)) (node (lf 2007269) (lf 738665111585325064) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1117012563684425818) (lf 14161191059) (lf 14161191059)) (node (lf 21072691226) (lf 8412634131997808754742) (lf 21072691226) (lf 21072691226)) (node (lf 66526963769369) (lf 1103486372243030036) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 7453178237092054122508) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 7527172385566955733016) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 9150593972437638709312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 134701315194918) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 7674737328758622568468) (lf 3522875) (lf 3522875))) (node (node (lf 127005875364007) (lf 954868679756480552) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 1008918475173527628) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 1130517868833275972) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 882796792335859750) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 882802289893998640) (lf 1204363)) (node (lf 95669055742090) (lf 1026932871938015272) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724082885) (lf 1026937270387376212) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324327) (lf 1130534361910591562) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 139271) (lf 100064887128118) (lf 139271) (lf 139271)) (node (lf 11215908654132547092496) (lf 8486457131592242069548) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1745107) (lf 1130514566271811592) (lf 1745107) (lf 1745107)) (node (lf 893021) (lf 891813890416492552) (lf 893021) (lf 893021))) (node (node (lf 116558232961156) (lf 8456585227) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565935550622) (lf 9150593966940080570422) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224362949183415074970) (lf 1130507970409906202) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490077) (lf 101164465717260) (lf 3490077) (lf 3490077))) (node (node (lf 2617548835) (lf 954846692342661144) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 8265096218100487585864) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1130534359763107882) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 101165405241370) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 108863999901766) (lf 4630814725)) (node (lf 97318390292645) (lf 119855223881768) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 9150612001129799385178) (lf 1695823) (lf 1695823)) (node (lf 1941681) (lf 7231754255613330292744) (lf 1941681) (lf 1941681))) (node (node (lf 1433759) (lf 1008916274136809479) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 9150611975841031946284) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429731908) (lf 1103475376589717516) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9445858999802391134396) (lf 7674737322161552801800) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1261056275853246472) (lf 83571339755544) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1153027620231151800) (lf 8412616123096857378880) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101305045) (lf 1103486373316771876) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 6493992585651732906004) (lf 3195179) (lf 3195179))) (node (node (lf 3020234789) (lf 1035911485635477528) (lf 3020234789) (lf 3020234789)) (node (lf 40136939708425) (lf 1008916276150272072) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400238163494748198) (lf 1130534360165761072) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391829) (lf 855785095276511268) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40134926016521) (lf 105557411561483) (lf 891820484265033796) (lf 40134926016521)) (node (lf 3288719403) (lf 7822239236948668891180) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1117015861346893920) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 6051225685288554807304) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 116555346771979) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 7527172402059630149686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827015) (lf 1130525561656688652) (lf 1827015) (lf 1827015)) (node (lf 3219847) (lf 7453151215494289850380) (lf 3219847) (lf 3219847))) (node (node (lf 221197) (lf 819738702179123224) (lf 221197) (lf 221197)) (node (lf 14161600707) (lf 954868681233039424) (lf 14161600707) (lf 14161600707)) (node (lf 15101321423) (lf 1103478676869480486) (lf 15101321423) (lf 15101321423)) (node (lf 3506485) (lf 855785094202769428) (lf 3506485) (lf 3506485))) (node (node (lf 30239321546787) (lf 864791188308672552) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912455598217) (lf 9150539935839179931724) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892553) (lf 1130511271360757822) (lf 1892553) (lf 1892553)) (node (lf 3277151) (lf 7305703377987562766374) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1155211) (lf 819749693805658123) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 7822320301741961707564) (lf 16040452267) (lf 16040452267)) (node (lf 14027432137) (lf 1130493675550572552) (lf 14027432137) (lf 14027432137)) (node (lf 8121147447) (lf 7305658325498614562824) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 123152416636939) (lf 12013756563) (lf 12013756563)) (node (lf 12886450348) (lf 8043735279319965663286) (lf 12886450348) (lf 12886450348)) (node (lf 12691900407449987383320) (lf 1103490770289606676) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293449) (lf 6125057699778824273932) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 8412616101106624823320) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 9150611986836148224064) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709958095056) (lf 1103512761730449446) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408193) (lf 6125057707475405668378) (lf 3408193) (lf 3408193))) (node (node (lf 126456052433063) (lf 1035933474257109032) (lf 126456052433063) (lf 126456052433063)) (node (lf 981897982156300426) (lf 9150621000632472748108) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13355929156955920744490) (lf 1103512763743715396) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3359083) (lf 8191246172719034187814) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286725) (lf 3539307) (lf 792726998811541546) (lf 286725)) (node (lf 26940786647049) (lf 954873077803057192) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140427) (lf 8265123246295321624660) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742765) (lf 134703462678598) (lf 7315742765) (lf 7315742765))) (node (node (lf 3020005381) (lf 1026915279751708683) (lf 3020005381) (lf 3020005381)) (node (lf 1450033) (lf 900814491930394668) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 1103478674856214536) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130743) (lf 7305676339897124077576) (lf 16712130743) (lf 16712130743))) (node (node (lf 204821) (lf 1035953265466703883) (lf 204821) (lf 204821)) (node (lf 69823350956063) (lf 9150539923744552026166) (lf 69823350956063) (lf 69823350956063)) (node (lf 12765570287955625001034) (lf 134700107235348) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326221) (lf 738667310608580620) (lf 3326221) (lf 3326221))) (node (node (lf 532511) (lf 8043699234030272217112) (lf 532511) (lf 532511)) (node (lf 117111478853765) (lf 105561572851776) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 138001058709546) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 747682206444732442) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 3539321) (lf 936845485422542896) (lf 1597603)) (node (lf 26941055131661) (lf 1008922871206674472) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 1035944470984310868) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438291503) (lf 1130534362313244752) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 385055) (lf 981890277923356679) (lf 385055) (lf 385055)) (node (lf 12953460909) (lf 8412697176895033917484) (lf 12953460909) (lf 12953460909)) (node (lf 1728707) (lf 1130525561388253192) (lf 1728707) (lf 1728707)) (node (lf 2056381) (lf 7231979435594699227144) (lf 2056381) (lf 2056381))) (node (node (lf 1302681) (lf 819738698689347608) (lf 1302681) (lf 1302681)) (node (lf 4362592305) (lf 1026920779055136822) (lf 4362592305) (lf 4362592305)) (node (lf 6241869901) (lf 137999044771866) (lf 6241869901) (lf 6241869901)) (node (lf 3195173) (lf 6125012668180596998164) (lf 3195173) (lf 3195173))) (node (node (lf 12013838499) (lf 981868290106933272) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 954873080621727816) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603340847750348836) (lf 1103489672657010736) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3457357) (lf 828753601907441700) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 114361558040656) (lf 10000375941)) (node (lf 103915728511141) (lf 123153758814248) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 1117012562409242714) (lf 5302214727) (lf 5302214727)) (node (lf 17248690353) (lf 6051198663690790535176) (lf 17248690353) (lf 17248690353))) (node (node (lf 1140957193) (lf 109958276907015) (lf 1140957193) (lf 1140957193)) (node (lf 170432221601830) (lf 94566456573996) (lf 170432221601830) (lf 170432221601830)) (node (lf 117112149942421) (lf 138001058463756) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563509310) (lf 936823495189987336) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 101165338624136) (lf 8264916047727113371672) (lf 101165338624136) (lf 101165338624136)) (node (lf 4765294659) (lf 7822338327135587500096) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701915) (lf 1103492970386636836) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 8781388850795878055956) (lf 3457325) (lf 3457325))) (node (node (lf 6778298373) (lf 864785690750451752) (lf 6778298373) (lf 6778298373)) (node (lf 44535120437257) (lf 1035937872572366920) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 138001998348358) (lf 16040911047) (lf 16040911047)) (node (lf 3211609) (lf 7674728330355460833316) (lf 3211609) (lf 3211609)))) (node (node (node (lf 79791760605869320014209030) (lf 119852807553035) (lf 909835982286176326) (lf 79791760605869320014209030)) (node (lf 4228243499) (lf 9150404810258172526636) (lf 4228243499) (lf 4228243499)) (node (lf 8781650092566125297862) (lf 1117018060370149476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056403) (lf 6272631650169745866760) (lf 2056403) (lf 2056403))) (node (node (lf 936845489248239752) (lf 1008926169741606923) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105565532897432) (lf 8486403093894271664182) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526963769429) (lf 1130493676355878932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 6051225687487578062860) (lf 3318163) (lf 3318163))) (node (node (lf 761877) (lf 8043645190834743672856) (lf 761877) (lf 761877)) (node (lf 1613893) (lf 8486484164185122619456) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1130507971215212582) (lf 1843297) (lf 1843297)) (node (lf 3473719) (lf 7453340371076686266388) (lf 3473719) (lf 3473719))) (node (node (lf 56628540203047) (lf 1008906378532012072) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 981896876067078220) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040009) (lf 138001460691006) (lf 2040009) (lf 2040009)) (node (lf 3514795) (lf 909828290939273254) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3342703) (lf 8781541985277836836906) (lf 548875)) (node (lf 1400875) (lf 1035937872303685672) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 981901275455766612) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941733) (lf 1130534361642156102) (lf 1941733) (lf 1941733))) (node (node (lf 112711552835717) (lf 864791193341919286) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055115281) (lf 8486421102795223040044) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728595) (lf 1103486371437723656) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 7231916385199915925512) (lf 2039929) (lf 2039929))) (node (node (lf 696341) (lf 125352782102539) (lf 696341) (lf 696341)) (node (lf 8523341871) (lf 8486484158687564480566) (lf 8523341871) (lf 8523341871)) (node (lf 122610379350219) (lf 1130534358286712852) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 765688908372852748) (lf 3260687) (lf 3260687))) (node (node (lf 532497) (lf 9150503878454858579992) (lf 532497) (lf 532497)) (node (lf 125908377182341) (lf 8265060189303468556360) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181459491) (lf 1130512369530224682) (lf 7181459491) (lf 7181459491)) (node (lf 3211591) (lf 7305703371390492999706) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 104465953390654) (lf 1409359877)) (node (lf 26941055082509) (lf 1117009263874179112) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 8412724223781565628506) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 138004682096728) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187979) (lf 105560230330379) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 981879285223211052) (lf 12282388643) (lf 12282388643)) (node (lf 48933972369429) (lf 1130484879725854732) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105533) (lf 7305793433487435923464) (lf 2105533) (lf 2105533))) (node (node (lf 1499295) (lf 954846689523728408) (lf 1499295) (lf 1499295)) (node (lf 106115691389105) (lf 1116992771199942710) (lf 106115691389105) (lf 106115691389105)) (node (lf 794717) (lf 1130494776941264932) (lf 794717) (lf 794717)) (node (lf 3227943) (lf 7010456383720266088468) (lf 3227943) (lf 3227943))) (node (node (lf 15235080355) (lf 9150593950447406153752) (lf 15235080355) (lf 15235080355)) (node (lf 15503794375) (lf 981894677043822664) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 1130514568956166192) (lf 15906676901) (lf 15906676901)) (node (lf 3244369) (lf 7453250307880231714852) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 900803497686532120) (lf 7453376422963449479230) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 1117019159478976552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 1026943867457142880) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 828743704423596040) (lf 811091) (lf 811091))) (node (node (lf 139273) (lf 1026932871938015243) (lf 139273) (lf 139273)) (node (lf 105015777091751) (lf 7822284278442500816950) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 1103490769752735756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018049) (lf 6124985642184786214924) (lf 17249018049) (lf 17249018049))) (node (node (lf 745499) (lf 7379517368183718068248) (lf 745499) (lf 745499)) (node (lf 5570650179) (lf 8486421113790339317824) (lf 5570650179) (lf 5570650179)) (node (lf 12913153249393756454942) (lf 134701180977188) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244337) (lf 7305676346494193844244) (lf 3244337) (lf 3244337))) (node (node (lf 94569074278532) (lf 981879282806915112) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 109959619362888) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 138002669437008) (lf 15503777959) (lf 15503777959)) (node (lf 3391835) (lf 891802892078989348) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109960827576452) (lf 126450682626059) (lf 8191291226307494019142) (lf 109960827576452)) (node (lf 7449600047) (lf 7822284272944942678060) (lf 7449600047) (lf 7449600047)) (node (lf 12396576851988690042896) (lf 136347898544234) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 7305649318299359805448) (lf 1728691) (lf 1728691))) (node (node (lf 1220755) (lf 119853881704459) (lf 1220755) (lf 1220755)) (node (lf 136352328261784) (lf 7822338321638029361206) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526426865689) (lf 1103478675661520916) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 7010456379322219577356) (lf 3514795) (lf 3514795))) (node (node (lf 516127) (lf 864774698452910104) (lf 516127) (lf 516127)) (node (lf 55530236715013) (lf 8412724209487914467392) (lf 55530236715013) (lf 55530236715013)) (node (lf 6510338129) (lf 1130514568285077542) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 7453367392674450538516) (lf 3440955) (lf 3440955))) (node (node (lf 88859811120685952352403462) (lf 1116992771199516712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 8486511192379956658252) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930565173323) (lf 1103490773510832196) (lf 59930565173323) (lf 59930565173323)) (node (lf 3457381) (lf 1071957877524906022) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1071957878195994672) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 954875276826345512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 9150593983432754987092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 138002265997386) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401546) (lf 981884783653765174) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11215841098488869093392) (lf 8043735273822407524396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586627) (lf 1103490769484300296) (lf 6107586627) (lf 6107586627)) (node (lf 25233924184) (lf 792708307113869320) (lf 25233924184) (lf 25233924184))) (node (node (lf 954846693886673028) (lf 126452293746699) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691372703) (lf 8412724203990356328502) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956933029675210) (lf 1130496975293464602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375389) (lf 891813890684928012) (lf 3375389) (lf 3375389))) (node (node (lf 6510092313) (lf 8486457120597125791768) (lf 6510092313) (lf 6510092313)) (node (lf 8412670170696942895236) (lf 9150503904843137646664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 138000118513706) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 891813891624452122) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 107764488273988) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 1035947767908483112) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898132620) (lf 1008926171754922074) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958065) (lf 6051162634893771505672) (lf 1958065) (lf 1958065))) (node (node (lf 1302667) (lf 105561572507659) (lf 1302667) (lf 1302667)) (node (lf 2523156) (lf 9150593961442522431532) (lf 2523156) (lf 2523156)) (node (lf 51133264076821) (lf 1130493675819008012) (lf 51133264076821) (lf 51133264076821)) (node (lf 1941725) (lf 8191237149027105013768) (lf 1941725) (lf 1941725))) (node (node (lf 5972893717) (lf 1035911484024356888) (lf 5972893717) (lf 5972893717)) (node (lf 141300197695665) (lf 7822320312737077985344) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305051) (lf 1130500274499485732) (lf 15101305051) (lf 15101305051)) (node (lf 3408169) (lf 7674539170375017906196) (lf 3408169) (lf 3408169))) (node (node (lf 1351717) (lf 9150611964845915668504) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 8486511190180933402696) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 1103503966308384816) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277139) (lf 7305703376888051138596) (lf 3277139) (lf 3277139)))) (node (node (node (lf 319495) (lf 94560953106443) (lf 8781541996272953114686) (lf 319495)) (node (lf 8707709974640019669132) (lf 136347898544168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966989007) (lf 1035951068054077536) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 7453151213295266594824) (lf 2007267) (lf 2007267))) (node (node (lf 663569) (lf 1117004867103031372) (lf 663569) (lf 663569)) (node (lf 12819292339) (lf 8486367065097252634678) (lf 12819292339) (lf 12819292339)) (node (lf 1827027) (lf 1103496267310956556) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 7010429357724455305228) (lf 3162371) (lf 3162371))) (node (node (lf 119857170497674) (lf 8264961083723387158552) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161584323) (lf 8265096213702441074752) (lf 14161584323) (lf 14161584323)) (node (lf 15101321435) (lf 1130534359360454692) (lf 15101321435) (lf 15101321435)) (node (lf 3391797) (lf 7453277320681902964756) (lf 3391797) (lf 3391797))) (node (node (lf 1026915284114751620) (lf 94565113888808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614601) (lf 8412670172889455689804) (lf 114912455614601) (lf 114912455614601)) (node (lf 16711999717) (lf 138003608961118) (lf 16711999717) (lf 16711999717)) (node (lf 3539291) (lf 828755801064947750) (lf 3539291) (lf 3539291)))) (node (node (node (lf 221195) (lf 136347495235595) (lf 8191291228506517274698) (lf 221195)) (node (lf 16040468655) (lf 9150449846254446313516) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 1130484879457419272) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007253) (lf 828753600028393480) (lf 2007253) (lf 2007253))) (node (node (lf 1269907) (lf 119855223881739) (lf 1269907) (lf 1269907)) (node (lf 172627486654490) (lf 918834386655871030) (lf 172627486654490) (lf 172627486654490)) (node (lf 66526426767385) (lf 1130507970007253012) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211529) (lf 7674539165976971395084) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 7822320290746845429784) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342723) (lf 1008911878103760960) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025212113) (lf 137999850078246) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244351) (lf 891794095985967124) (lf 3244351) (lf 3244351))) (node (node (lf 100067236438178) (lf 981890277923356712) (lf 100067236438178) (lf 100067236438178)) (node (lf 120410282221763) (lf 1026932872340865100) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164705535475786) (lf 134703328460868) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3424615) (lf 7453376409769309945894) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 7453376415266868084784) (lf 1335435)) (node (lf 94569476931722) (lf 112157300195368) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301387) (lf 9150611997831264501844) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030076833871) (lf 134704133767248) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253969) (lf 1116992772475125814) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 954857686116761644) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 1103496267042521096) (lf 14698586323) (lf 14698586323)) (node (lf 25502253148) (lf 909828288926007304) (lf 25502253148) (lf 25502253148))) (node (node (lf 116558434312324) (lf 9329164394) (lf 116558434312324) (lf 116558434312324)) (node (lf 105565935485086) (lf 1008906380545622070) (lf 105565935485086) (lf 105565935485086)) (node (lf 9224371956382669815962) (lf 1130511268944838682) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522845) (lf 7305793435686459179020) (lf 3522845) (lf 3522845))) (node (node (lf 2885984291) (lf 8265123213309972791320) (lf 2885984291) (lf 2885984291)) (node (lf 12027628456416746422278) (lf 8412670170690432434248) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1603340847750594628) (lf 134702523875376) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3244363) (lf 855768597501820954) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 999907981276201030) (lf 9463472261)) (node (lf 103915728511147) (lf 1026943867054456872) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 1026940570264436826) (lf 5436465227) (lf 5436465227)) (node (lf 15906513073) (lf 7305541231908302716936) (lf 15906513073) (lf 15906513073))) (node (node (lf 1695903) (lf 1008916274136809483) (lf 1695903) (lf 1695903)) (node (lf 65425170161703) (lf 1026915281496997932) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544200349672429731860) (lf 1130496974353940492) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69826975227999) (lf 891787498916200456) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10268876937) (lf 7084324427007554584600) (lf 10268876937) (lf 10268876937)) (node (lf 1153027620231151792) (lf 8486403099391829803072) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101305037) (lf 1130507971080994852) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 7010501419716539875348) (lf 3244331) (lf 3244331))) (node (node (lf 55528357437477) (lf 1116976278525526040) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852103) (lf 8486529204579442917448) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400242012120989734) (lf 134702926594110) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424597) (lf 891813892295540772) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40134926082057) (lf 109955994943495) (lf 8191246189211708604484) (lf 40134926082057)) (node (lf 3288719399) (lf 8043600165833586163756) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 9150621013826612281444) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 828747002958528520) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 1117009263874179083) (lf 14026940557) (lf 14026940557)) (node (lf 106115288719513) (lf 7822320307239519846454) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023647) (lf 1103512759985618956) (lf 2023647) (lf 2023647)) (node (lf 3227907) (lf 7674512144379207122956) (lf 3227907) (lf 3227907))) (node (node (lf 761883) (lf 819738703521300504) (lf 761883) (lf 761883)) (node (lf 15235342531) (lf 9150539929242110165056) (lf 15235342531) (lf 15235342531)) (node (lf 15101321375) (lf 1130500274633703462) (lf 15101321375) (lf 15101321375)) (node (lf 3522869) (lf 882806691967041556) (lf 3522869) (lf 3522869))) (node (node (lf 30239724216359) (lf 900819985864507432) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490495625) (lf 954875279644983372) (lf 13490495625) (lf 13490495625)) (node (lf 16711999689) (lf 1130512370872401982) (lf 16711999689) (lf 16711999689)) (node (lf 3318163) (lf 792724799788285990) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1269899) (lf 819749699509993516) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 8265042159511796252716) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 1103473177297993736) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800679) (lf 7674593206973476683784) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 1117015860944044043) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 8265096208204882935862) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1103492969312894996) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 6272631652368769122316) (lf 3326217) (lf 3326217))) (node (node (lf 1564831) (lf 900803495471939608) (lf 1564831) (lf 1564831)) (node (lf 125908377182403) (lf 1026926276613275712) (lf 125908377182403) (lf 125908377182403)) (node (lf 140752589668572) (lf 1130534359494672422) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440961) (lf 6493992588950267789338) (lf 3440961) (lf 3440961))) (node (node (lf 1035927981531652258) (lf 105560230330408) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 981896882577490058) (lf 1035940072937799756) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13355938164155175485482) (lf 1130534361507938372) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391851) (lf 8781541983078813581350) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 891813892698193962) (lf 548869)) (node (lf 1333091880732508196) (lf 981894675969933352) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 59928820162635) (lf 8412697198885266473044) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315693645) (lf 138001997561926) (lf 7315693645) (lf 7315693645))) (node (node (lf 5167751181) (lf 1116987273641295883) (lf 5167751181) (lf 5167751181)) (node (lf 26941189365801) (lf 7822338316140471222316) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027399313) (lf 1130500272620437512) (lf 14027399313) (lf 14027399313)) (node (lf 2023655) (lf 7674611221371986198536) (lf 2023655) (lf 2023655))) (node (node (lf 5704458261) (lf 125351439925259) (lf 5704458261) (lf 5704458261)) (node (lf 4228309039) (lf 954863185017077814) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955625000986) (lf 137998642118676) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162383) (lf 8781388846397831544844) (lf 3162383) (lf 3162383))) (node (node (lf 794655) (lf 8265060162915189489688) (lf 794655) (lf 794655)) (node (lf 125908377247941) (lf 1116998269160849472) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 1130507971483648042) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 828755800259641370) (lf 3227973) (lf 3227973)))) (node (node (node (lf 873787397950750852) (lf 3187075) (lf 882809992917844030) (lf 873787397950750852)) (node (lf 24741897609229) (lf 1026937269984591912) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 1117009263874359380) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503516619794991923246) (lf 134705073340504) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647199) (lf 981890277923356683) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 8486484153190006341676) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 1103512759717183496) (lf 1728659) (lf 1728659)) (node (lf 2105589) (lf 7305766411889671651336) (lf 2105589) (lf 2105589))) (node (node (lf 1499289) (lf 864774695634141208) (lf 1499289) (lf 1499289)) (node (lf 175926223028272) (lf 1035927976967716918) (lf 175926223028272) (lf 175926223028272)) (node (lf 761947) (lf 1130525562596212762) (lf 761947) (lf 761947)) (node (lf 3227941) (lf 6272586620770541846548) (lf 3227941) (lf 3227941))) (node (node (lf 15235063971) (lf 8412724187497681911832) (lf 15235063971) (lf 15235063971)) (node (lf 113812943986883) (lf 8265123239698251857992) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369789637) (lf 1103490772168654896) (lf 15369789637) (lf 15369789637)) (node (lf 3490125) (lf 7305658340891777351716) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 83565568262155) (lf 7305793463174249873470) (lf 11074117765)) (node (lf 97318390243469) (lf 125351439925288) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 119855224012890) (lf 6375989323) (lf 6375989323)) (node (lf 1153052362329948336) (lf 6124985639985762959368) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 139277) (lf 109960491941960) (lf 139277) (lf 139277)) (node (lf 105015777091763) (lf 1116987274044571692) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510330671253) (lf 1130507969470382092) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884026638398) (lf 8781587002582412951560) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1269787) (lf 8412490000317058220056) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 8043699256020504772672) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701903) (lf 1130514568150859812) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522861) (lf 6494001592850987663380) (lf 3522861) (lf 3522861))) (node (node (lf 88255274378863047984037892) (lf 900814488306286632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 9150620998433449492552) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 134703731900490) (lf 16040911015) (lf 16040911015)) (node (lf 3227993) (lf 882795692824231972) (lf 3227993) (lf 3227993)))) (node (node (node (lf 110511187435657) (lf 123151745089547) (lf 8191264204709729747014) (lf 110511187435657)) (node (lf 7449468971) (lf 819749698637578284) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 1117019159479009382) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 6493992579054663139336) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 1008926172627337306) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 900819988146356278) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332377) (lf 1103473178103300116) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326211) (lf 6125012663782550487052) (lf 3326211) (lf 3326211))) (node (node (lf 1279072873453092876) (lf 8265006119719660945432) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 46734412161093) (lf 981890278997311552) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338141) (lf 1103489671985922086) (lf 6510338141) (lf 6510338141)) (node (lf 3522871) (lf 855765298966937620) (lf 3522871) (lf 3522871))) (node (node (lf 88858040197222780681601030) (lf 1026920777309929512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 9150566957436944203852) (lf 58829979639883) (lf 58829979639883)) (node (lf 136354878750920) (lf 1103503967247908926) (lf 136354878750920) (lf 136354878750920)) (node (lf 3375461) (lf 936849888703545382) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 891813893100847152) (lf 548899)) (node (lf 7181017131) (lf 109958276907048) (lf 7181017131) (lf 7181017131)) (node (lf 44535388872717) (lf 8412724220483030745172) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 1103496271471706186) (lf 1941709) (lf 1941709))) (node (node (lf 774698310208405636) (lf 900819990360948790) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416572945) (lf 918828889097732140) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107603027) (lf 1130507969201946632) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161176) (lf 7305703361494888349704) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108257235091) (lf 1117019159478976519) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216672799) (lf 981884781439172662) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610379350171) (lf 1103472078994309146) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293455) (lf 792710506137124876) (lf 3293455) (lf 3293455))) (node (node (lf 794641) (lf 8043735262827291246616) (lf 794641) (lf 794641)) (node (lf 8412670172896167502018) (lf 8412634141893413404744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023779) (lf 1130514568553513002) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 792718202718519322) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 891820490707484740) (lf 2483101701)) (node (lf 59926672416805) (lf 116556688949288) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 8486511200076538052698) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 1130534363252768862) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302673) (lf 1116998268757737483) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 8412724198492798189612) (lf 12282388627) (lf 12282388627)) (node (lf 51132995625029) (lf 1103466580496564236) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007277) (lf 7453367386077380771848) (lf 2007277) (lf 2007277))) (node (node (lf 100066162573458) (lf 981868287690604568) (lf 100066162573458) (lf 100066162573458)) (node (lf 141300197744825) (lf 100064014712886) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241820749) (lf 1103475378200330276) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 7231817312605183361044) (lf 3260711) (lf 3260711))) (node (node (lf 12013887651) (lf 1008889887871205400) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 9150566955237920948296) (lf 15503777987) (lf 15503777987)) (node (lf 15369543845) (lf 1103496269726875696) (lf 15369543845) (lf 15369543845)) (node (lf 3260753) (lf 765702102512386084) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221798021) (lf 954846693215076376) (lf 7674737351848366751806) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 126452293746728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 9150612004428334268512) (lf 7449862223) (lf 7449862223)) (node (lf 203417570787410) (lf 7010429355525432049672) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 3288473609) (lf 1035940071326973963) (lf 3288473609) (lf 3288473609)) (node (lf 12819308727) (lf 8043645207327418089526) (lf 12819308727) (lf 12819308727)) (node (lf 9003002017000365523092) (lf 1130512367516958732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105569) (lf 6272559594774731063308) (lf 2105569) (lf 2105569))) (node (node (lf 6107160603) (lf 7527091320773662916632) (lf 6107160603) (lf 6107160603)) (node (lf 6644392003) (lf 918839884214009920) (lf 6644392003) (lf 6644392003)) (node (lf 105785658228184424664121374) (lf 1103503965503078436) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260721) (lf 7453250299084138692628) (lf 3260721) (lf 3260721))) (node (node (lf 125355869642914) (lf 1008900880973791272) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512069) (lf 1117002667207360584) (lf 13490512069) (lf 13490512069)) (node (lf 131407143297191) (lf 16443179096) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 8191246171619522560036) (lf 3440987) (lf 3440987)))) (node (node (node (lf 109961364447364) (lf 126453166161960) (lf 999907975236354118) (lf 109961364447364)) (node (lf 11879702699) (lf 8043645201829859950636) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 1103458883646619656) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9224480056518695862450) (lf 7453223270889304653832) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 119856096428122) (lf 10403094675) (lf 10403094675)) (node (lf 4228210715) (lf 8043699250522946633782) (lf 4228210715) (lf 4228210715)) (node (lf 66526963769417) (lf 134702523645972) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 7231817308207136849932) (lf 3547567) (lf 3547567))) (node (node (lf 778271) (lf 9150449835259330035736) (lf 778271) (lf 778271)) (node (lf 55531042086981) (lf 8486511185782886891584) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321753) (lf 1103496269055787046) (lf 6510321753) (lf 6510321753)) (node (lf 3473723) (lf 7674728321559367811092) (lf 3473723) (lf 3473723))) (node (node (lf 127005338427555) (lf 900825483422728232) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291233317385788735498) (lf 1008918473831350348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 59930565173291) (lf 1103492972534120516) (lf 59930565173291) (lf 59930565173291)) (node (lf 3506533) (lf 7305793449980110340134) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 7305793455477668479024) (lf 1335429)) (node (lf 96218878664867) (lf 981896874993221672) (lf 96218878664867) (lf 96218878664867)) (node (lf 100344827939107644646129676) (lf 1008922873220038740) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 1130525565817438282) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891447050372) (lf 1008906378532012043) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681342992) (lf 8265096202707324796972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586579) (lf 1130512367248523272) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410315284664) (lf 855785093397463048) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116558434312338) (lf 136347495776267) (lf 116558434312338) (lf 116558434312338)) (node (lf 864796144030826654) (lf 8486511180285328752694) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029675162) (lf 1130500273828397082) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440925) (lf 909828289194442764) (lf 3440925) (lf 3440925))) (node (node (lf 10625756967207314849808) (lf 954846691000483864) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 8412670172895966150788) (lf 918844283602698312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 1130525563669954602) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 909828290133966874) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 909835988728627270) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 119853881704488) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854107422429315212) (lf 8486529214475047567450) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040730801) (lf 6272523563778688778248) (lf 16040730801) (lf 16040730801))) (node (node (lf 1433739) (lf 105562445430848) (lf 1433739) (lf 1433739)) (node (lf 20669825044) (lf 1008900882987483180) (lf 20669825044) (lf 20669825044)) (node (lf 48933972254741) (lf 1103473177566429196) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941693) (lf 8781532959386884407304) (lf 1941693) (lf 1941693))) (node (node (lf 48929945329673) (lf 83569997578264) (lf 48929945329673) (lf 48929945329673)) (node (lf 869299194305118384) (lf 8043681241621995257920) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832853205) (lf 134702523777060) (lf 14832853205) (lf 14832853205)) (node (lf 3457321) (lf 693635712381304852) (lf 3457321) (lf 3457321))) (node (node (lf 2751766563) (lf 1026904286380720152) (lf 2751766563) (lf 2751766563)) (node (lf 44535120453701) (lf 1008916274808094792) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219142) (lf 1130525564072607792) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342675) (lf 7453277329477995986980) (lf 3342675) (lf 3342675)))) (node (node (node (lf 581639) (lf 94567328481320) (lf 7453376426261984362564) (lf 581639)) (node (lf 8707709976289488437388) (lf 7379517379178834346028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730831) (lf 1117015860944126048) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 7674512142180183867400) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 1008922874092453972) (lf 5436219409) (lf 5436219409)) (node (lf 12282388647) (lf 864791191127326774) (lf 12282388647) (lf 12282388647)) (node (lf 1728711) (lf 134699570364428) (lf 1728711) (lf 1728711)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 981871590588432522) (lf 8412535036313332006936) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 8412670166292385923136) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195727) (lf 1103475378334548006) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 7674638249566820237332) (lf 3424565) (lf 3424565))) (node (node (lf 125355869642884) (lf 1116987273641295912) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512009) (lf 8486457149184428113996) (lf 13490512009) (lf 13490512009)) (node (lf 15504023753) (lf 134706147819630) (lf 15504023753) (lf 15504023753)) (node (lf 3162463) (lf 8781415882289246978086) (lf 3162463) (lf 3162463)))) (node (node (node (lf 352267) (lf 136348770959400) (lf 999910174259609674) (lf 352267)) (node (lf 11745452199) (lf 864785694911365164) (lf 11745452199) (lf 11745452199)) (node (lf 15101206735) (lf 1130488177992351752) (lf 15101206735) (lf 15101206735)) (node (lf 8523817079) (lf 7010510420318724866056) (lf 8523817079) (lf 8523817079))) (node (node (lf 1466515) (lf 119856096591962) (lf 1466515) (lf 1466515)) (node (lf 21072527386) (lf 9150503894947532996662) (lf 21072527386) (lf 21072527386)) (node (lf 12691792317210304249880) (lf 1103489670777962516) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227913) (lf 693631314334793740) (lf 3227913) (lf 3227913))) (node (node (lf 1302683) (lf 8043681219631762702360) (lf 1302683) (lf 1302683)) (node (lf 117111478853827) (lf 8486529200181396406336) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345490641) (lf 1103503965637296166) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 7674755343157132083220) (lf 3350935) (lf 3350935))) (node (node (lf 126455515504802) (lf 1008911876090232872) (lf 126455515504802) (lf 126455515504802)) (node (lf 8043708269824413548682) (lf 9150611993433217990732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355938164705535475754) (lf 138001863344196) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3457383) (lf 7674737338654227218470) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 891809489148756016) (lf 1597579)) (node (lf 95668988559498) (lf 1117004865827602472) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724082829) (lf 1026937271729553492) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076833839) (lf 1103503968455868496) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 253963) (lf 100064887291958) (lf 253963) (lf 253963)) (node (lf 11879702701) (lf 9150539918246993887276) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 1130517864806744072) (lf 14295916739) (lf 14295916739)) (node (lf 2105595) (lf 936849886690279432) (lf 2105595) (lf 2105595))) (node (node (lf 12282175635) (lf 136347898544139) (lf 12282175635) (lf 12282175635)) (node (lf 864796144030826654) (lf 8486529194683838267446) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810525) (lf 1130512368456482842) (lf 1810525) (lf 1810525)) (node (lf 3178785) (lf 7453376395475658784780) (lf 3178785) (lf 3178785))) (node (node (lf 2886000675) (lf 8412697165899917639704) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 8486457146985404858440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603340847750594596) (lf 138001058758704) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3293515) (lf 7305793443383040573466) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 1071965575314260038) (lf 10000343173)) (node (lf 97318390292621) (lf 1035951066443415592) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1035947768177016922) (lf 5436465223) (lf 5436465223)) (node (lf 2105553) (lf 7453115184498247565320) (lf 2105553) (lf 2105553))) (node (node (lf 1695919) (lf 1008916277022687304) (lf 1695919) (lf 1695919)) (node (lf 170428463505446) (lf 9150620983040286703660) (lf 170428463505446) (lf 170428463505446)) (node (lf 12544182333624451366932) (lf 1103478675124649996) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826438225983) (lf 8191246156226359771144) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416393365) (lf 7379472332187444281368) (lf 12416393365) (lf 12416393365)) (node (lf 1153027620231119024) (lf 900825485704495168) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832804045) (lf 1103489671851704356) (lf 14832804045) (lf 14832804045)) (node (lf 3326251) (lf 7305649324896429572116) (lf 3326251) (lf 3326251))) (node (node (lf 2751766533) (lf 83571340296216) (lf 2751766533) (lf 2751766533)) (node (lf 44535120453641) (lf 1026930673317609544) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007367) (lf 138001461477438) (lf 15504007367) (lf 15504007367)) (node (lf 3490133) (lf 936849888569327652) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79790579942186610048679940) (lf 109955994943499) (lf 8781541999571487998020) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 8264961094718503436332) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 1035953267077333092) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 7010456377123196321800) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 1117009265149542484) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 8043681236124437119030) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023623) (lf 1130534357749841932) (lf 2023623) (lf 2023623)) (node (lf 3252619) (lf 666609716570521612) (lf 3252619) (lf 3252619))) (node (node (lf 1812111373) (lf 7379562404179991855128) (lf 1812111373) (lf 1812111373)) (node (lf 14161633475) (lf 954868682575216704) (lf 14161633475) (lf 14161633475)) (node (lf 14967070927) (lf 134702523793446) (lf 14967070927) (lf 14967070927)) (node (lf 3359031) (lf 936849887495585812) (lf 3359031) (lf 3359031))) (node (node (lf 56628003282983) (lf 918834384642424872) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399305) (lf 8265123241897275113548) (lf 14027399305) (lf 14027399305)) (node (lf 2040037) (lf 1130514569895690302) (lf 2040037) (lf 2040037)) (node (lf 3342687) (lf 855785095410728998) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1400971) (lf 864785690750451723) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 8412616112101741101100) (lf 16040452263) (lf 16040452263)) (node (lf 15101206733) (lf 1130494775062216712) (lf 15101206733) (lf 15101206733)) (node (lf 8523800631) (lf 747672310840082440) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 1117015862219309152) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 8412670160794827784246) (lf 4362592311) (lf 4362592311)) (node (lf 51133398278171) (lf 1130514567077117972) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178765) (lf 828752500785184780) (lf 3178765) (lf 3178765))) (node (node (lf 1826975) (lf 9150485864056349065240) (lf 1826975) (lf 1826975)) (node (lf 117111747322053) (lf 9150620994035402981440) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 1103478677137915946) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522881) (lf 7305649328194964455450) (lf 3522881) (lf 3522881))) (node (node (lf 26940786663461) (lf 1116998268757737512) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982089117834) (lf 1117004865827848268) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 1130514570432561222) (lf 1941613) (lf 1941613)) (node (lf 3441003) (lf 936839987864404006) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p40165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45e61e68392a2d316cc1d2515f865a0b3418c51119a1a35548b891691afa44441008ca91bb200f48a6c14100d144468a69110a2af0aec1919174a227432c14851119a1a35546be819b00aa45c403d9169222a44446dd8273047e366c03b82632226455c19082bb03ce1cb440b870b018210ec0555157a22a45c411f8d9b04c601dc02a81811c5e44ec055870b0dbe1cb48a482bb22ad444e88a9171222236ec11f8d0d0cc6199c0d9807b22d2033406a8ca91c4a00f40be9112a2af455c18c511384e6199433183210182114422983db00d20d8c08f90c2a22334346aa8d7d033645c403d911504421a943508285049e09e410f802122be34a403a911101a637f2888c27922e201ec8b4843b227603040c08e2e9bfb097402a80ab228a1c2c19186df06321cb415d81e69a1b05f48b89115048e1a9434f8d0d04fa0c8418e82cd068134368b89115048e36ec6868ca9019e09046cd8d7d033e0154889914f1a52011c8b4807b0122096c03b8221229a444418c8323052244fc3a48e250dae10a420f86d51bfa386c0188347029600428bbd1270e5134368b8914f1a52011c8b48d0ca227453c6949171222a091c6dd804722d2444c6be8203195234366ec806902863432889c27d0342444c0fa51758522432c0f35173904e1ca28b8ccdf22e605e48b85173a22a45bc1399157063945c60ad8d28a2df1a94350916d84a6095c03f827922d545a688a86a50d4202b405780b1063a0a8c8b4825304ae45ae0d1821ea2d3445405780b1063a0a8c6dd8323226e02cc05682210d4a1a7c34c808b01ba03641fd8e25068232a470d914d059a014c03c8d7d04ba080c89f5167904e1e2a8b2c0ab0e161b7c3c7839ca2c720a43845115a22a3762895c6a50d3e44aa8aed1410e3d44568ae91151b760cb418e9161815e0aaa88ac1d71b3644541118d55044a337c023807b011e0b3c89b515f82f244628aed11503ae366c05880b704e636ec11182251aaa337c8adc047011d449e41386f2a22b45746ec832d1b7605f488a9127039e35540ff8d7d22b60b34190515d82fa0c748add115224e09f41398d7d1b7607fc0e78d54a2b320ec4085157865a37620ebc07f03ad455620f83faa173020485c51538dca1cc28a3c83d0ffb20bc3fe511590ae1a644e6817d228e44528a8c73101561b9438751478d32451a0ebc2790435073e0e7801703ad453e34c914aa29b05a434c816b1a52452e03e9146a293067c0f3514781ea055a8a2c291228702ac3a49141904e1c1a89fc69901ae0a443a486d70e0e02ac21e843f226144f6022808ea2771a642258447226338348698e1aa24f44c4888913705fa44ec13e82731afa36ec89389d7210a2762893c2031952449c2f0806ca277444489cc17d064134360ac8d0ca26f02bc0588320a26b09f4899c1a103e944c688883190baa44c400b912703f232a46be8dd905c60cb47168dbb0272080c49151318bc6444418c91331bb20b8c1968e2d039a36ec0d0913100de35f41018ca8a2670c646aa8dd905c60cb47168dbb226208140378ca8a263248c0378139195144be13e912d834207da895c0b101be44a61a0831ca24f1a8433186530082010c2d851018cee44043615125803200940e6512380860f6a890c0d900d9447e33e911d8d86446e41c86f1105720ac34e51198d32445e03e8156a22b053469450858cee4212889c2cd1bb144461678dd8863719dc3484319863602ec18c510f8a4643b23b3c67506fe14fc26446ef8dde1d9a886c2f30ed21bc440c8690a1e743cc3b4510b8cea1a5a884c1ab035a19ba376c7bf0d261bb44115101a20220e2883c6770d89438e8718768a20b206c881c82f0ea91bae40e86eb0efa0c9a880c6f110321a4a87fc6850ce21b3416f8696a1fb19dc34950fb834a009a3bcc6f10ef143e633f86c48ebf20ec3af50f78cf61a4287ac83921e720ec3a950bd856a1d5e34e90bd0ead43c625186750a6e132c877c0ff056943b624784bca1d7183c35d50e983c20b0240ac8150c9d439e24086468f7b207c3de47138dda1c4a872c7d30fca1dc23dcc7b90f9720ec3e550e390762062870c6eb0ec60b0a86fc81f0ead437619e90db85520a8406050d98042008c2cc47e18ae6207440f87e0a1af19fc18182c0a1ab00540118390a1530d6485450d3810211641ac83fea1a303b408950cf822600840e950cd852a432e39488270e91432605780b30ac5431e17c86baa18b1a1c1d945c9876616fc2e4866ea18702e401350c18b4a42fe34e87eb217b207c41841a5834a069c33750bb8102329485cc45b07fd42de23180c0a16b14f421a47d7904e1f5a859c53d087142c61ef806ca15f037c03650ad87ba01b2855c8270f5142a6040845907ed15de2bb85750d75429e64d85011949427604083532139429622983cd21470d441d943db81c20f6c03650a188aa158a84fc0e107b601aa84ec41b08a20fda84dc69d064e20b4417877a8a0b14941f286030a0a426634e87cb212f20ec415509584f6086a849c60307ca17e2848c6910b3e423e40d87e9905e1fa2846c69d0e8a203c419508b8cca195c30b90898a7a1aea843c52507ca142a242c5210a0d11d623a84850181421634886c321072064840c83b1071054e07e8152a0ff13bc34a507d8cf61a4a250c49f0942009a83dc2ff05e107f60d4827703f9) (ReplayFast.packedGroup 6 0x489c17e8301061627f44f5833b05be0b7452889370cee48a415a875d0f02209434984f309ea2904507922b8906160a914c105126d489e90e921f059e294c4f592258cfe488e1618761244320bc3b582f2a43f475468c47bb905e1eea90ed1d51a35486e10f8d86a4332b141808a72a42f0cb468c5215a42a0bfc1858b84a42b2cbc1808ad68ef31de43b4521388fe191a908cddf089237aa8ffc179064147560bb914ea25303bc0aa485386160bca41cc83b1072441a073c2fd0d3244a4686826101ce27644e689d510aa214c8ea862113ae19dc886814f23fd483e68a85f31a41039e1429129231e039c6b081ff040634e4645920f225702bc895520f850a1a7c35091970c8d44a607382850d4a1a7c140817d225148268538c76a40f096c12e8d5881cf0a140738ce8a40700fc90151e38896111c8f1461d82fa18728c6c0d922f933ae6758cad02b232c2675c16302b63382073c6a30ca619940739207231a48240a184cb2416034c30c82fd0d3233ac0ff920f241a2aaa675c1d710aa272c6fe810d19d5483e34c81ff210a2ab4906c14d23c1482e17182e1063148268c680e70502480c00a91c2a40701a403780b30bb618c28c6d18d002a470c0738281240546360738281231a480e0be832105ba0c728c6d18d238705f490150cd8c6210ec8c34dfd8502097402a819f1bfa10ec31885b3219a46aa8c6c0e70502034c903825d03b201540eb86990042006c0119209015e02f431883ff0b6605e40479183039a342c8c68699139a27548a183e723854826011801b0042039c14080d3240e09740ec805503ae1a6418e8323039a342c4e689d510aa451421d83e70c620ffc2d991c31b1d481e073828102d21876167832081cf18746ec80e6a40b11443234dd982d2376400a814124070b3c0974dd982820b3c89b806881cf187404f816904ba01540eb86991bb22aa44ea8ac50406342c0a7854b190631dc0cf9119042a008400a802301ce03bc39e81d1217631d440b85af19361b746498347007200426eccd0d03ae187490185f302d2453c0b581d90d32198c32d8c771a42080c86985d11bb1480e0b4816b229e3452900c5d121a6470a8ffc0d322851876142861ca3fb085405591630e7547ee03b825d00aa461c14b86210e92085439cc8270e7147e606c8068a3ef03841ef8070a3eb113422484430876476c8dd8cd31c220f54890c03d22411876686861d19d147ce34c8d8f21a636328f8c07f04f2086c10f8221033237f28f7c19f0b6a07b28f6c055229207ac2da8d8ca3d746248a451e9902e1cb28eac5d91bb1342e0ff820318f518760be82cf063244dc1908323016e02fc13c80d3229e460c30e8d151a1604bc076912782b233aa685d14f1a2a04c40a0813f190633ac68591d519ff1c8436bc8170ded18768a786d719fe04c40a0813f18ee1874670912723a933fe8a78699025e005401180ed00d20ffc6708c771a42080c09985f3126d1b5e34c86d7025e005401180ed00d20ffc0ac8c7519fe080c2f9814d146d1b5e0988141027e187436b871f1a171a640cb81590aca341c2b1856b1a15187602a82610e0e1ca40558449089a479c10191ab0c3a188c52951e78d32326c8698c96a3ab015410191d499d3463c0be914f059e344c8f3812f027e33a28f3d14f1a2603b4674c15919d1479634c8449089a478e6b690d31ad1478615990f305e5477e41d8768a303033c064918122aa31c28eec0bd0641476e34c808121a60fec667841f1c05476615991d7a20a1a428eac02d00bd474e3aa82b2a3a335b42da8dfe8e0320a43805143a2860a528e7c2bb2291473634c8d131a4216d48698d1ea12f193c34e90971021446e88d86c4a397446c88346f18de220e436251c99c06136c7105159999e136c66d46df8b3e193c8ac87e68db701e4069805509b6365c0b986db0156451438583230dbe0c6439682bb03d51b6e0be84db1b2e14040b9807900aa088436d80ab0186033c0648c8322fa32f236dc22100f20154384870b0db61b7c3cd872d03d607a415d800f226e0c841f480b70802021c04a8cbca38f20a439d5189a3121cb28e2c0552355470e6b68c9b2356033c86651c18e0e209c37f51bf8092024a8bec07b22f946f601586e500c607a4379800f0dae1e2c1cf515588a245528ddc449089a37fa8c2c7950dd302ac37487108dcb1ca439886d70dca1bcc3c99184a3731c2c05551b781561c1c38586d70dbe1bcc3c79185a30a018a8dac34501560e7c38591b3902e1e3a8d8c7310fba1e4a8d7c05500ae35a28d6c199043d46ae0cf81e8a35336a48d3c5b5234d455603d869922a9469e1a583a4a34b008410f51a380aa079c8a481991b0209e410f51a18d321124226919f9b5a434c6d4519d8be60d2c28083eea337434c705518fa31e1a9434f834105b20c628cccd1f21a634828cbc0412161465606b8443230d464e8a78d18a323020422880c0a31f09f41669138a31b32f48c5c15b1a29462640b870aa30f02ac38782970ea31b943a85185800e0e7a8c1c07500ee34528c0c0d7019e327a8bfc2d9064144f603d913ca2fb00f40474ce580f60564047804519c945ee02f914181564504379517184fa0b340fa51159b3e08146454dd993aa276430d89d29a1b1a94350911522e201ec686911104fa376412781a9043d3766888915f1bb1)) (q (ReplayFast.packedGroup 6 0x332e066817d02fe47546658d791bd2349c94892b185de365a8cdd19b1c2d4a468ea8d2700ea05a405e80bb016a014c34c821f004a06640d183ff1aa2385c100802f0892454405585b30b6a1c1c70588272561332e066817d02d2014c35286990d3e113c948833d19964af403a80ab0e16205c3c792b9256a35946b68d5d0d7e4b1a95ac0bb25924ad410182011a694b2634f86a502fa0cf405d80b50d3206640cd921b043e34d435f8d8f258f0c942808b6aa56b113c0b4805300ea02ac38588170e5a1c1c41387490d3e1a940be833d03ce0aec95a80bb016a361c6d1821b258b088414a52b58d7e4ad419292c325094ad603a844f0d322dac95a92c38a0236b295ec69f0d4a05f419e844f23aa05a46898d1b1a2e1afc1018325116a4ad2665c17d2522113c8ea816900ee332c6898d1b1a2e080c19292b4a523113c06691d502d202f405a80530d324af49018d132586460c68a920f015617cc86983ff0e16473468f834306a6205c68e878f25214b0e8ea8169017a02ec05a8053043e49c49308025033232c468880730056080405591510e0e16cc2da88271a3e4ac637992b0a57b113c066816900a601d4055870b102e1e3c66592b90e1a20243ed817d01764b0c35f92bd0a02363c9388cd382b6334a961c0bb1b0e4b0693892bf82b6331a95ec1690aa54aee34c8d871b1e1afc2808c42a57302f405d80b500a61a641f183ff004a0d0c1a9821f1b16356495e91f29997113c066816900a601d4055870b102e1e3c38488290f361cec0be80bd016a1a6495c90d307fe0d0c95d835322aa496c665815b199d332e02985b5073e0eec0ad8ccaa57b16d494852bb816a1a6405e817d089e05a4029807501561c24414873b0f364ae41fd840121a61c1c41387a905de37846ee856d077e11aa95cc075089e1a641778d652436377c28085f3042a311c1f683ef0d7a4ae28a8d15103d14ae6305834d069e057484b41eba19607aa95bc5f31b0d4ad61358053019e4a0a8adc223198e456c69e52b384ba02f405d86310b6607a4865d0cb05314ac61d983b500c5204e41788130c9d4a1617f9284a55f1a64567830b16d54ab60298201005e017a955c0bd0176176431852a98dae1d3290dc0bb016a06640cf921aa54f0f1c6f252a587923792951c5b30c614a860ad8cbca53f366c9308d54a53b099412d8da2a53702f405d84450892382c71792998b9e18c28f1c69923c54a5e1368d9aa52b0c9414c5293817644ca948c3bb073d4a3e2d981f6a51b15b4238528b817a02ec944c5c70c614a1e227913aa31346240f552858d320c04589515d815645740cb528381564a0638388270e920a6293fc4470155458e00880ab22c61b6269acd351b0245ae03f916aa4fb0b3c6ec527ba4f634a2930c1a324c149ee1778d9a8f0f205c3c352798346094a93bc0ed238549d619e82eca4e71ddc3ca527180f608fc10d526f88020242936d1c1015549ae023824103460732934c709015542ae055847121561c1a933cd8124cb0bbc6d1526380fe4912662c15b248e3312930c07f0476087292fc2a504a545c60d09170a4bb05344cf525b82b632e292cc6d70e05495e139831c8e6f1cdc41051d3905e474a929c301064d492e137821e8e6f203c39b8206a4074754329476b907a1a4e417876a8ca71da4349924b1a2e194c63b82031a320b446894653a4a6492c3298ce10d3e1a8401f8069016203849018646a4ab206c3aac82f0eaa0ad2929c1270ed1492e3298ce1249600fc06f924f827a01a2925cc77249e485c925524d854a0732925d24f0ca6338491680ed0d26492c6898201249949463bb8704a49f493c139817d0639493e3298ce10ed21a4c333865b24960b6c689820101da04fc926cd110096044a925c76905a23462924c57108e148de06d82470555194e3298d1701fe34643b48ceb248e344416892371a321a4c6898201028231da329c6a301fe1da491b8d1905ba194c33284cb24920c941678d1aa49304345ad524780f6036c123915a8dd31ba43d9523781fe1a8c3298665099648da922c1a904ee087a921c81b063548de082810d132d48561dd8d1c8ed31a8c90a91d50ed2490c1858ce10ca648da921c6a3242a475467086530cca04342658b02a48309c40fa523f8d2248f634e881b105e20b291dc7592473203c39b52378cca132c0868c28a46b196c33284e0a42b1a6490a912980fa44a2917c8090e1948563b482fd242a48b49175233a44a0ad2918d1d7056948be3b4921505fa1a9434f80ed025e05fc19e8d27245e48c469486371a4615b462c830b163148c635f89bf03163162917c6a30d3e15f2916c6a50d3e48a609f833aa44b1d743c088250635464e13891329bb30cb418c47698ed206d48f04769a43a48b43b491931bb205e4190827915ae0cb434986a50d42093c53181bb23c1376656b832d226e226c59786931a2e187413c82811a2a33a40cf81ff1bb234428c9d21d1a3205e48c951fb8b06158a6eccd0d1a2e3454069820318ee376402091fb044208940478cb08f9b20bc3e64769a44a1da4636910d8cf644323b4d22d170a1a4c179876910761d4c9178dbf1a3205e4190827d04e635849148d9ea45f1a8c329866505c626fc15a80ff0212132c614522d86460c6490e522983fe0aca40ec81f1039489e38780aa8d27294c35286a30d3e) (q (ReplayFast.packedGroup 6 0x49c61379270a5af29dc13992d706391c3e03a8a7700a601fc92282791af2087c190826b0332068c15d8d510402079c39887dd0e1e05ac0555303902e1e3c8d353018b6a0e92967c225259d4bfe0558707104e1ea438588170f1e020434c83bf08da10041ce834307f94b3e96792f2a5fb33a46b052f981024be297dc35301b610e297cc45125ef038c0604deb9a1a37aa30ec61d1b094bd634f86a10c8d4bce0158088a5e302ac38792ef8fba202c31552ed85de363a975c45324694ba60299149040637241968daca5cf04c4972c2bb025d4b8e10190caa5bf10f4029834b25bd4b8602992df877e0e7a865d0cb22914b5e1968dd4a37f08848df51db80a6491410f8d79034609a48ed8d50a2bf457c05552d5904e1ea4236528b8d4a1a8403f821b043e03040d1928aa59b014c1df83a2a587088c073528b81ba095a937c07f04f6087c012869908ba0ffa916c0531b1e3844066807f248a09ec10f83bf1ada068c1348d4723b702ac100802f22bf1c2c36b80629a634a646d486371c05332e31b8cc11b6e45549614a77819a332c8ea80bd01761a646988a771a3e434c94c92cc94ef05fc53b4cf59c1a32d422191da94ef332c9318cf5251602ec05e8d3125b634341338a7722be361267ad28b199629dc69892d725aa4754931918302d2014c055817d0e1a20243ed870910521e6c8c18169015e02d434c9127245a0bbc6ee90d302b2056c6ef8cf5198e17cc022926f07d948b61778deaa24f1a646c391271b2e366c35f854f0322062c5b5922d13491c4638880aaa5bb498c6c6929925b14b6e96d826504ce377494c8deaa5b7498c6c38d8d25324a5a96ac17f25a94b668f984491b35467694b919ca5af02f405d869925ae4a1c705929b22754b5e94c86371c16110470152d59996498c698928102fa0bbc96951318d3244c2969c6991bba37a486985011bbd4a068f985011b2d34c68ea8ccb24c6460c0b4805325164a046988d291a2a4b4c13380aaa33b361c1338dea9a6334c4940928b23aa332c931918302d2014c0be8ce51b0e37ac13380ab0e1220a43cd92d5233a377a96ad1d51996498c8c1928102d2014c698928b1bd6361c13380ab017a02ec05a8699251f0ffc94783531bb5154e35f85529a63332c94591d524c6460c940816900a64a5c0558d3125a74a049458ccb23aa02f405d80b50d324b341ff928f06a63472967c40107f534c666592631a620bbc8934d3185de4b3c8ea8ccb24c6460c940816900a64a2c94b80ab0e0e209c3d486f314ee02bc05a8d93077e056c65e9247008a02446988401005e11ac0c58060a5a303b408d52cf8c8629da966cccb24c64754965d203241e34a2964c5f307dd4a5e1329296a51f1c2c40b878f0686009402983bb251e0e7a95ac15b19b54a06945839b23aa113421f8cb51a5238948aa921982b6337a855c56d2155485636b87ac94ef332c53b9215231e368a90ad1d514ee345c665926305de36028dbc053236d46ee8c283a2a3170d0c1a99215073944ee8698e1694ef47546659263230605a405d80530d4a1a7c350913b2516463c323833d243629dc110824f04a606848aa81f70b9a32d48c3832519c932d68dd8e0d088a386a53bd1d51996498c8c1816900a632d409c8ce51b2a29dc111928099cb05fc6f44cb5a3aa332c931918302d2014c6728cb52316089453b815b1a3529de19282ef2432461c53b86211a51462e8ea8ccb24c6462a672c053005e081402f86f7102e1d3414a92950446361a65ad1d5015e4ad46888ce519694ad666580bb25914a4e38380aaa503332c0bf8d512502375289dcccb23aa02f405d92930882113c223844b233244ec31885cf1bfe476e0ad91daa52747546659263230605a405d8053231e486c95a820525260c948c38221259234441778d30a59306840fb92c18ba6073a949d2931a794ad60558707104e1d2493191e3252a06840fa82d11b7d4a2e9458ccaa52736fc940c2d12525486e94e825f1b0d478e05591430e0e209c3a492951b0e088c69e4ccba3aa05a405d80b500a605fc0be92b52436344c6b28d7923c601d40668ccb1aba0c948c3822104360bbc6ac4ccb8c6a332a90dc0bb199605fc05a805324364a0406692c90c6a36dc19292b30332067c96052c9a502332c0bf82030c6a36da960c21f1b2d4a0695a80bd0176332c31885b323aa05a405a80530d324b0494080cd23324ae410f802503320ffc8a880791a414ae68c18d15033e45428ccc699088e112c8cc5281819a01d4960921b256a332c0b480530c6a4b2495c80ab064a4a02964c0bd017618c405a844708964b1c19292b30332067c10f91f2a58f17146d452c19996080c31a80cd0c664ae42208db0a573475466592bd00ea4ad40b480530dd24ae295ec6351a2d4ae605e80bb199618c431a85c50c6636a46d8856d077e11c290dd2b5017a02ec66586310b6605f40bf816900a6487490d8de900ea033495c9151040618d46d152b98d32111c2258ddf21a6377295ac0bb02fa4ad4134825d04c648746c392c11b454ad605d817d23aa344c6b2826504be35646ae927124b5332e0be8ccb25234a44135826d1ac94a466be82691bd5332e066817d02fe47540b480bb016a014c6658d7d1a5237ac717913b00ea02ac38388270de64a446cd821f0346355495681391c594a468ea82ef1a51) (ReplayFast.packedGroup 6 0x48b40554cdb82e21e5403a8053017202fc31a929101561c1c41386f319b638342298d7105de364c930821f1a96005c01092ad026204140898d0299b705c403a805301561c3440487db029a198c32d839b0ba24d640b8807500a602ac38588170e5a02fc05c814d0d32336c2da8c4305de0c2c35f8d97235a07b266dd2eb1c491e568fd8cdb1aca1e5453b869926a6158c31a8565258e0efc99e91daa6a7053403a845f08c6116c6ee8deb1bbe16d41a592df26b64d463c6933b90521e6a66dccdb23f710fc221843d0c6a44c266dc79508ce29dc35186990d3e336c8fd52a580fe09bc060525181020fea8edc053077e46ea66dc1710f2a01d4029845f08c6116c94880ab0e16205c3c78cdb1ad24cec6b64cdb80ea05c402980ab0e1220a43cd8707104e1bfc22d845f017e02e40a68cdb077e4cac6ff935107da0fa42f9800726a5336e03a817100a602ac38488290f361c1c41386f308c6117c22d814d19b637fc9a8925107d1336e177807502e2014c055870b102e1e3c94f93150b6a49848db92df0402351a3cac467029a01d402986990f2a38a466d8de91aca37740b990d31bbe18d49488deb01561c1c384882710521bcc3cd935b254a4d52714c699088210f48cd4cdba3b61e5453b86352522336c9b14d958d7e15b42a74cdb80ea05c402980ab19b60f2403a817100a602ac38688090fb605341778e29253d336e9ab82ef0d32434c38688090fb61c24414879b02e2053403a8a77253e336c35f854f0ad24d7c6ca53578e0e209c3d486f326ad4d8e1778d8d26bf09bc9af536180a602ac38388270de6018c0029150a6bf01fc10d935d854e03028edc795029a01d40298699017202fc21d91db1bd237740b990d308c2377c9488deb01561c1c384882710521bfc39d879b26b6001c007834d069e4d746c385f3188e08541f686bd0c16101484b535da4e2086c6638221081202229add2c907d2361c2049271198d4d5634c90d31bbe014c35186a10686001c1a380631bb6080469e83cf0b5e013c92384350725336e70b8d9707d249c42048cdaa3b71e54029814d26aa10ec03a8171252202ac9168e0d0e1a20243ed91db079205c421d8e298aa638a29accd790aa635f28edd3590d32434c38688090fb61c24414879b245a05c421d80bf0172053403a855323b6385c9648d96a6b31c1c41387a90de610ec9abc053000e01840c584709c1b053434c8e0b1ad2383435f82ef1b1a49846a1820114754d560b8843b017e02e403a845d08c237fc6b4826901561c1c384882710521bfc3cd935107d2001c17793539b1a49c410d8ccf044202229a8c409199e49c49a7c2ef1b194946029800705de018c6c6820124c2350a3cac07500a610fc1df87950c6a4a449a78de902e649429a7c7950c6a4a441df843f00ea014c0b8925181561c2c40b878f237548b6177929ea3770e6c1ce83a306860d2c9a191d11c351e561df843f00ea014c3ca8de91aca05cc31a8deb252216d48dd4cb9998e49c46c34795887e0e6c233807500a605c43ca929108ca02ac38588170f1e1c1c41387a90de602e41df843f00a61a641ce8343000e0ff40308401031611aa3cac45d02e202fc05c83bf087e01d4029934d01560994134922d1ab20d2c938821b073a32e4110879508124944979534d80a61c2c40b878f073a4d2e0b8807506960bbc91653498c6637aa9a3c6990ac61a8c34f8582a58f136c6ee41eb94ee014c140831d064218c419182bb0b6617149638d69040607aa9a2c0ab0e0e1c2c41388170de61e3c030933f800e0e7270ac3bf087e014c70a8281267a0e741a1834b2686377a70ac43f0c6216cc99f4d75889a0e6c0298d7506860d2c9a191d11c2a0e8a9a1c699268302041ff4d75889a014c1ce83a5078216d46ba533f87464cf63c588270f5211c299dc3bf00a64cda99cc0ab0e16205c3c783bf266f0d2c1ce533584c209ac6ae4df388aa117c701472984e2030236ac443262644c2074c0810d32116c1ff83530686008c53b856307f618d423f826500ea29dc0298d711b6237cc0cf820300620eec03186f3104e1b543948011229203a415d8d03025e04fc6e65333878a11aa998c0810d320ffc1a983fb0d4209c497c80c101b642ca6fbc3c1077637da94cc27f25314cbe0328cff99fe065a996c0530b66454410192c6a657117c2318e0c9c2b0f0470a532988aa118c712532787c647cc21f8d9322aa4a82992d2630696014c1ce83c11b294c8e26d8d68a6434b1410e531f826204ba98ec07f0e0e209c3798053043e068c696802f040a018c1e08d74a6030d2c02980ab0e16205c3c79300a6371a8c34c869f08be158c06080e30b054c6602985b50402454298ac26d00ea05c402980ab0e16205c3c78d8f1ab24c5498bc4db1b194c5602991a6a5cb136c7064e2d878238b294fc70b102e1cb438388270de6366c03f92451afa0bf49488a7700a64a7c137820103364ab410f81e702620084972530588c64c14989c27f25114c1631a930d260a136c988d30f1bfe10f43198e02a61f111421f86331c214c3612f82691ab94c1631a846302e201d402980ab0e16205c3c7872d260a136c6c69307261709ec951530984f61714318530780a635a46c68da900fe09ec10f8203033207a2982c46300a648b41a583a5073a16cc1e0863104f63652916c6332459)))) (q (q (ReplayFast.packedGroup 6 0xd2c01782011a63018c37988270f160e72477c0bf017229dc18e83230f2a086c110845d00a602ac38588170f1e1cb447790cd228a16cc10192df1ad923be53b80bf06420aec05c8d5d1a6a08048d1479580a636046ac825d04064a0a35ec45d017e02e41df830d00ea014c3ca86bd043e068c2038d651b4634f412e8203005e457a203c3bf061a01d4029930d080d1e5622e80b301720efc186807500a64a740558707104e1ea4236934d080235946ef8da30812100c1019143198e46fc6ed46bd88ba1886186807500a636046c3825f080f4d34055430d829a29dc34c82850f2a09c4186843b080e36fc96e8d31250e0bbc6f584490d7a038c06088f70c4223ba6dfc407087609c41cd844508961af497c863719691af634c8e211c224cc42b1440788761a6421f8443087a38a4898856325324cc46ff430d82d61e541388a7722fe1af4186879504e2498c142814d14ee37146988dbf080e0bbc6e44dbf9bc237ac07192f91b7e03026e4c6991b36361c6c986bf01c623dc0604dc59b8a0bbc6f084531bb937166c984531b1936566ca80aa8d7b1af43ca8a7704e245fa6cad33b0e111af6186879504e2498c0a6807514ee014c35e8635233a02ac38488290f3637146ca807500a61e549318635233a373235ec30d0f2a498c03a80530d7a37248ce80ab1c0e378422a8de89c0f1c24414879b061a1e54931814d00ea38b4958845508b64ca41a78e109b93118c22b8e208d7b0c343ca827124c6053403a8a7700a61af48ce80ab0e1220a43cd8e071b8b361c6f08deb25f20d3c6ef46bd88ae37841a6c2ef1b250c360b5879504e229dc8bf830d0f2a09c40a68a770d321af41a69313080e37ac6f48ddd21a64c6c6dfccdb1bbd101e93192b105de4c5a1a6c07500a60c343ca82710d7a4b6c055870910521e6c931814d0d3218d42038d871bd63774869834d1bbd1af6186879524c6053403a8a7700a61a6435e8635233a02ac38488290f3636546c38deb1bd20d3c2b193311bbd36563ca926314ee1a64958856326620bbc70646bd861a1e541389263029a01d402986990c6a4674055870910521e6c2038d871bd60d3c6ef8081251d101e38688090fb605346ca922c861b1e541388a7722fe0c32202c4611b890d3e1a592c8861b36fc1868171198a117c6ee430d9b7e1e54931830d233a053403a80530d3202ac38488290f3637246c38ddd1bd6434c22f8ddf1bd20d362f9935b188e0fb41a6834f0d7a101420390969b931e54931830d233a01d402980ab0e1a20243ed8dbf029a48b42a982ef1b2e117c6c64dbf861a1e540a6807500a60efc6e48171198a37ac22d8ddf06964d6c3ce88170f1e36fa6e4c79524c60c348ce814d00ea014c0558dc90e1220a43cd913b1bd237ac22d8ddf06964d6a89dc79524c60c348ce807500a602ac6e482ef1c5b498c6cb845b1c1b1c2c40b878f24c64c946c74dc9877e0c343ca807500a602ac38588170f1e381c6dfcdc91b7d381e03a80531b9b02ac177870d10121f6c0a68553253d372613882d103f616cc1d1430d8f2a498c2318461198a0c3469cd34f1bb933160b881731bd10c3603a8053198a02ac1868d3904ca36fa69cc79524c60c346c2421188ce1a8c34f856d0afe0842662c30d08ba0efc9a68dbe861b1e54138862d05a207ea108c699186a30c4108830d1b0d23ae38588170f1e4b7c970934b1bbd1e5653b879511d6331431a82731a1a4a1c226844923924be465a84db1c2d331621d8467087e4d1c71448eb8f2a09cc53b814d0d32331469c88eb1ae2038c97c8637018235b4686807f11de17cc6ac48eb8f2a05346628d391c0e34341398a77063a0cb434c88eb1b8a373486980e31b92030403f88ef0be63612703c27314ee0c7419686371b9923ae69c8cc50f2a09cc53b831d065a053434c86630cb60e6c31a8d0d0ba216d46e688eb25ed34e6662879504e629dc18e814d0d461a6434f8467268e15fc69c8d790ada239c86d4d3982d60bf470386351bd533160b58d390f2a09cc53b831d065a33146e284531b9934e60b58d390f2a18d468680b904e629dc18e832d1ac209cc53b831d065a381c98d8dc49c0f119c53b827306420aec18e83230d461a7c2bf8e0725ad1c3e3878d969c0f01d4029826b01561c1c41387a90e3e053434c856d186a30c40cb861b1be601749464d3982d6331631a87951a1a09cc53b831d065a358453b879504e60c8415d831d065a01d4029826b0b6a37cc1008cc51a7137ce8c480aa9a07098c8a44cdb8d3201fc95b88ee999f37ac6b286990cc6196c1cd85b50ba223ac61f80c104de361c14f820f154d1e563ca8ccf0c863782667c79514ee333c66d86351a06350e26d8cf5887633d2681ca77028e0e6c2268cb51c4a4be4137927a99b710ec34c8635250e38bc226844922764d8a667c1710f2a01d40298cdb1a0618d494880ab0e16205c3c78df31aea4c8c66d87951a0605c403a80530c6a4a44055870b102e1e3c6f98d750e0e209c37984db1c0e04e4956815b1a86491c6674df380a64b9471691ba9a07053434c86630cb602e405f845508be118c22d93291be635c470885d10b6a30fc62185f306024c545b282a50435336e0b8807500a61e5466d8635252202ac38688090fb6340c1778a771c1a38846cb80e3254938360b8814d0aa5340e0b8807500a6) (q (ReplayFast.packedGroup 6 0xfb42a98d0d231e1e5430e86210db7014c02c86990cc6196c51d8a370c36083c2f992011469187618683ed0aa6463c3ca8d0d053607ac0a68a770d32198c32d84050c3a23bc6ac8203147628dc30d8a350ba20e6c36d91f28c3b07ac14d83ed080a0c342a9918f0f2a343403a805308aa187405581730e1d187653b83ed017e0c8415d831d064607ac14d840508a60c342a9918f0f2a187435e86f71ad11af602982030d7910166c982790809154e1f681eb14ee0a0419085530c660b646b845538536154c12d8a7707da1b56140832105760c74191805325c5154e1f68281053607ac319840594ee0c8415d831d0646014c6c9807f248a075c10f8d7104420664101825d22e90fb614d81eb061a053403a80530d3205ac2029263243602ac38488290e761e6c2a986d511d60bbc6f08deb1bba434c6ef8cdb0be64b241f6800f080208541108225198e037404a48eb8daa154c0f5816b00ea014c14d830d080a498c90d80ab0e1220a43cd8707104e1bfc0a6869911d637846f5834f1bbe02048aa8451259e331a475c2ef0dab10149318d85080a498c6c3830d029a1a9434f82d1250a0cf4957455383d6101413f86d505de154c6f046d584fe498c6c9855388ae4a22202c1eb02d60a6c0a6807500a61a64202929101561c243858829102e1e6c39686d50aa60bbc6f08ddd1aca37ac86982031bbe46ac96485b3068e42946ed45538daa07ac0b5807500a6101494880ab0e0e209c379829b0aa637846ee8d651b0e080c47590a51bb600c4953806291d701fc2d988ea8aa71b540b5807500a6101494880ab0e1a20243ed814d134235f49918552934305ac03a8053080a4a440558707104e1d2414d814d0d32080c51d830105311b560b5807500a6101494880ab0e16205c396829b0daa0bbc6b28deb040616d48d546d5880a4a440b5829b00ea014c36a8d651b0e37ac101807f0b6a23ae8a88199043a08848a146d5880a05ac03a8053252202ac38588170f1e0a6c36a8d7d1ab21bdc6ba45538aa635e237bc0bf26391b560a684050cb6198c1cd85d102d601d4029929101561c2c40b872d0e0e209c3a4829b04061b5403f914305320884942821d057606640f346d587361a646cd91ed0b6a0c2c6214405880a18cc0f582ef1bc11016319829b03d635c46c98de104d201fc13d821f043605c40cc822108090a6e0f5830d029a29dc34c8db10daa0a6c6dd918f1aba23ac6d486f708a623bc6c085f3188e28dc1008d9f07a62eb402e89a124163114553d225056523be13c928a91d7463c6ae8dbb0d4a1a64331865b0d420e6c2da85d1187e28d410088eb041a17cc1078dad154e455412948eb9b0209e469a46d5861a01d40298da302e20a6c6dd826d01561c3440487db0daa36a46d18dbb02e2053426d85531b6d1b561868da302e201d4029829b1b7609b4055870b102e1e3c0f5814d0daa498c4758d808dab36ec6d888ef08aa35d214dc30d03d618cc6d841eb861a0a6c21d80a9087e110c21e8e2922621b540f584db088610fc21e91311bba37fc93782ef264d1bde34c919e8537119c186869f0d420a6c323462184064bf2202c07500a602ac38588170e5a0534101914503ce0aec942429b853629dc310828106421bdc98982cd08091bde18686f71a5a07ac903825d261235a2696ca7705020c8415d807500a6118c2308d691c16080c12e817323e202ac8f58d8c8def36a42309309253207ac37b8d808c430a6c31092632626118469c4621853618840b892c71989188614d8d2d1b7e0c3403a80530c4237746b29309040609746c3819f265a18c405b80b122860884112915a8c430bbc3104dc990261fca310c30d00ea014c14d8d2d04be02ac38588170e5a36fc6e48d8d0c4217141da83c507660d446c54dc984f64c2431885b3260d36fe0a6807500a602e405f846308c233146b48ddd04d2080c05587070e16209c40b87490e5a450c14c8221250a086c15d91491b1934b61868da908c24c24933429b88ce0c3434f86a10536191a477c39b0cb6198c2e886991b4635746dd8db7080f1afc2da8c4285370a6c1df814d0d32186420382fd050218c42ed85d9176242145d7440785364c4c53b8699080e05c466285630aca3852203c3bf061a01d40298407253a02ac383870b104e205c379878f11d60bbc6b28203267e018a475c30d24c9101e186840711d64c3412e8d6491d7101c14d83bf00ea014c055862124de09ec95188ea8c4301d402980ab0e16205c3968707104e1d243798d591b0e080c031800503ce0bfc14c4407861a368c6c0926f080d0a6e233830d0d3e1a84323829b017e29dc231862122fe3312310c29b017e29dc8bf845d061a01d40298621253a02ac38588170f1e0efc029934d266e377a310c45d0536498c1df86208537119c186869f0d420a6c3234795a5224cd4888429b817e0c3453b805308c60a6c0528173198a35e46db831d0642080c19182bb0d7a432c6cb46bd817e02e410f821b033208848ba429b861a0a6c10686bd240e1bde1318d5c8d7b0a6c53b80bf0d7a0c8415d831d08ba01d402980ab0e16205c39686f725d235b237bc07500a64ce214dc0bf14ee1af418e832308ba02e41df830d00ea014c3ca821f0436068c11088ef1b7e0974696802f040a018c37b88170e9a0a6a6dfc0bf061a014c6ae8dad1a6a) (ReplayFast.packedGroup 6 0x345413c831d0642087c19182bb004a1af41ff46d5861a02a468b8d1304061a6430e90d31a3e0f8c1fd80a7013a02940ab920300a6198c32d86d51a1a17448e6820f13a646ac8b786e522aa0efc69146d587f60274052815714ee1b5230ecc3f061a0fec04e80a502ae02a453b80531a26345c101861d00fe075c13c821f04420c74190819922ad187605483fb013a02940ab8a770f2a1b5468a43fb94ee453c53b8157019a1b6c61f861d061a1a6486981570152014c331865b1a26347c68b820304ba0fec68685d1089a16d495c886d23e1187653b914f02ae187453b86db84fa0c8416680a91a3118760668a770c3a453c0ab8a7704b20c740548d1304ba485c68b461d987e0c340ab82fd0152345c6908d130c3a112421e93491a45187610180a91a4201e40ab8a7700a602ac8f8870b0f2a345440b82810e5a473c190430d82ae02a453b8273063a0cb490f42bd8876111494c8ddc82af02a40ab8c3f1a35055e0ab82bd061a498c1f6861d02da1a6486980a90db602a402991d51a2e460c69480cf089a02ac38588170f1e1cc48c593428e631a7c35092048c3b1174989430d8d320af486981570152014c30e809d014e0c3422d934306860d4c8ea8d1d1a2e347c6898df70062080c698461d8d320af486980a90c3a1b6e8ea8d1e8c3b055c15e91d5261a0fec1f180a900a634a468b8d13239a113406782030c3a4d0c1a98d1d07764d84372800b03d11876054845108b623ac69143fb8d32434c0548a7700a61174937934300460d4c88c8d1d1a2e347c689918300620eec067820300c61bcc4138707015610fc3198d22857b0af430e82bd2522055c1fd8c3f015234a43ca8d171a42347c689807908921b6c26d830c8db7033c02980ab0e0e1c2c3868827102e202437987490e5a1f6c10180cf00fe02a426d8d270d7e1b6c01093208db701fc05480530db64ab402f8d11005200c40d1802706a2347236dc0a914ee136c6938053026204bc15d81e70aa2349400284f100c50fee15e83fb0c3b498c61f879487f7055c15e9291187e0e6c65a80a91a523484689816d00f202a468b80cf26010af60548a77057a0fec36d83fb057a055c53b914f261a02a46908d1f1a26136c0548d1f2612345490180791a2e080c0678053061a349c8cc820f22850fee53b914f057a02a46909313069611140ab80a91a2e033c68982031a4a014c1e0839d0f16209c379813900c90fb694e921b1b010af60ab91d50152118c18684570c3a118421d80531a2e34846918d1f04be01e499c41578152487431a8a770d461a6435083ed02ae498c138914f11de1e54233808107f60ffc97d872882af0fb40548a770d320af4398808121a60ffc68f802302ad1cc631a83ed14ee453c53b935f0f290af631a929107da02a453b80530d3228d41f1808107f60ffc200802500460d0c1a991191a3a34a468991cd00620eec22683a50f161e343c9882710521f743c186d90e620dcc1b8924b0152480c300858900a6460c68a819f235647bc0088201057a124c36f4a3594ee18d4948914f146930fe53b914e946b0e6c65a80a900a634a46898d210f2a16d41a59261074a34443c9819b04021f7439881e88f2b02a496543ed87da1e5405f863524c6475447744658c861192477c0a9240629dc6918d2925f2483a3cac0a907da23bc3ca91d51a46114c68f48ef817e02e4054920314ee1a6422a932908b6348c70881570be6008410f8d928f2b0fb405f80a914ee23bc97c879491df02a41868635252229dc8a7843b017e02e405492031a52344c690920f00f24984938821f1a2232c40cc80c526310fb631a80a911de0fb41868c3f24c64a5c51a4c3f815223bc1f6830d0c6a4a4451a43ed817e02e4054920314ee4cac98d845b07da17cc6ff4a35a3aa034421d80bf017202a490180530d32347c69490d3241e34849309271043601e46888cb1044202ac017840923820222477c63523aa23ba4d0cd9b0b6a3562477c0d1087602a490180531a5209b447792632306483c22d830d25fd23be0548d2904da0efc068843b2406344c2da88ef241e116c47548ef8152014c93092711a2232c410091bc91d702a46948d130b6a0e6c32d86630ba209b4068843b00a60c3469386bf122a1e6e055870b102e1e3c9664795a3aa348a37bc2691ab11b6e94c914f1a3d18760548a7701a2453c6914405a2ce1bca1f6c0a914ee1a6468f8d8d234a055a186c17523aa349a14dc0ab25aa1c1a0f5c05300f2461496f40a9819a02a2074cd651bd61a64331865b0ba237742da8c3e8153053453b830d053610ec05480e903d634348c786210dee11348f288ef25b2080c36d41eb8c660c340f5829b01d20fb421d80a7029a01d434c8db1262635c41018dfd041e28da1f6c61905fa10ec53b83ed26921012074c61d05de0a6c0748699242237ac869844d19e903a6319861d053607ac34c8de101d2380c8698e11088e4722074c29b08764c4c0f58445089638440748e208e1f4a14957461d85360c340a6861d250e1884387844d0892350c34c919a8e1f1a9434c869f1bd6366c03f92451afa0cf4101832513e91bde14d81eb0d323894226844919ea434c7084621a34236ea30ec29b0aa6361c30e91f307c6111c9828d968c3b4c9c9874553887649bc984931087db36c46c0827b25150a6e186814d0536))) (q (ReplayFast.packedGroup 6 0x20c2a985630b06268439188090e1a47d40554553887632c22a7ce1b0d321afc0a68b6a880f03a41ed85530a9e1e2c452807f261a05c403a809d0d461a6434f832501a622cc6be8c7f23ca101c2b1858313421c8c404870d0156136c8d744078d3e1a8420348b381a60c9403f817100ea1a8c34c869f00aa22cc22480ab0e0e209c38f8c471962158c4d085829963015403f80bf08aa086c1108241232a45140ff8d4a988f05c403a80d300aa1124055870b102e1e3c04e84db234e325a459c05501a60c9403f817100ea027435186990d3e32a445985630b06268439188090e1a02ac22292e49343159406c803d032e04c4048847900d522ce02a807f017e4ca410d8221048244fc0ff8d54914b150c98680d324b605c403a805502b6337c22480ab0e164c0c8ac478b8d3e1a94074833d07b61a643c588b3064a26846be91e51af2140445281929343036401e89a102e201d40698055261a1124055870b102e1e3c34f86a5067a064c6238ce525e9311e2248055234e382a4d0c03d196238ba459c09d0d3232a49048ca5064a1afc5b5478b8d3e1a9419e878b064a268490c805511661afc6bc49a1a43211240c992b48a9f1a7c352833d261a02746438d5d0c4236ec02a81931b6e153c04e8c87007a30fc6cf454f80aa05c403a8cc1018e02ac38588170f1e136c8d44193a61a05c403a86990a021afc4d08b6b028226940ca81930a9e02ac91787da8aa71a7c07483db0d420a0c623830d11de01ec06c80c1080f115432343db997209ec03f821f0346086c11080e9261a05c403a83db1ada36b46a3805503fe0c94069855322890f6e0748cb900fe09ec10f81a30332005c1ed80af017a18c42038ccf013a31fc0698d0b00aa0c949594407802e02746678c8687b71a84352807f04f6086c10f81a304ae005c110930d02e201d404e855307b6118c06080d91a1a321a1edc69f0d4a0cf4986817100ea1a8c34c8cf51a1a0364060845708c215fc8d784071ae20f6c6bc440780ea05c498684070e0e209c3a48cb11aa2034c0ff92949a1b027463f80d31a160154192914499eb027435186990d3e321c6db80d90a02030422b857f1b6215b45b08301186933961ea806c99b700f4667c5db00d932e607488ef05de1a7c352833d013a320c0a6803d0e1e049c8fc4cb58e1a02aa623c0e9061a23bc01e8c470a0230fc6ea4c47807a311a658c501188f268461fc14123f1268635286670cb61a7c16d83390e1d0ffe17783fe8db708848be4407880e36c471080d324fd101e21e86da87ff1a7c351857f0d3236046cb8d9307b70c94280856d16c10c3604e82ef190503a618680b5017605a40748d1b1a42344c03c805504d20ffc9658d2924c249c410d821f089234446588221002e00cc1ed80c70e610f6e04e8c770816102468e83db1a450ffe14292bc81d30c341ff80e9013a323c05792bf007a28d21ffc0e9061a02ec05a83ff080e0f544d08017007a087c47749a1815e01b2477c2ef2541101e04e82ef190649c420343ff861a05fc31a80e9073602ec05a88ef025a0ffc53b821e87ff0bbc1ff48ef8d3e1a8c2bf809d0d3232a49048ca5193e21b635f856d18691e2e04e840782b631c21ffc69f0d4615fc34c8d932502365c2b68b09061630d2074c30d07fe377c31a8deb19ca140407485f302b632e21ffc6430cb60c3431a86630ba20ffc70d91d11c221a8c34f817f0afe385c2b686bf18a90ffe1868635017602d435286670cb61a7c0bf840705de0ffc10f879505b60cec387850124e24ad21ffc3ff1b2d0c363c5809d18ee0c3403f826f043e1e5468c478b8f16196c04e8c8f061a01fc137821f004249c433388ee8f1701d431a830d00fe09bc10d822124e249840b8886d13a626843c54a7781be005c51ac3d700d91e2e04e878b1935274e071845301812686186807f04de087c436801701be03041d5806c8f170274654844918fe01543c5479581be1e52436c17100ea196c31a8cb5235e0c3403f826f043e008410d822124e24984333923511d621b4477c0df0f2a0b6c097813d19d523ae07184550181101e32d86630ba2027434c8c7f1952325c9048407194921b604e878b19351e5600b914c8f17027463f8c9f18f631c413480330812032c398d26d01110c361868635259605c46628ddf1b0e37ac26d85f3029e03a237bc09d191e0e6c969878b07aa18760368465807e00f4675430d861a18d496584650dee136c1cd86d50e62377c9698deb0be61e2c1ea861d257d1e2e6f486a30d321a7c2bf8de10ada30c2398c2ef25951bde36a80df05de37740a68cce88cb0c3423286f68e5b050403844658c6a0c3423284db05de37ac2f9814d01d11b6e06a80aa88cb11941cd84530db61bde1778dde8db71a7c351857f0db64ac46f446db8d3214046e282ef1bd615b42f98c308dab02741778c8e8d7b03546f043ff9b36198c32d8d8d0ba2268495d430d9b1e18d46cd84491ab2015404e8c831a2a0c348c183ff0156031c06a8cbd1b260f7c30ec03d215d0ffe6cd84491ab2015438588170f1e0ffc26d8d8d069626841d243ff8e1a20243ed8d9b0892365c280912687f700f48fc430d861a09941318d64861b1bdc6c341578a0202a62b6854c813b29dc0ab809d04fa45fa04ecc3f0c3a020418683fb013a02940ab80a914ee1a646898d170daa) (q (ReplayFast.packedGroup 6 0x20523fac81f0fe91d8e40f87628fd7207c3f547e5905e20423d1c82f0f451d0641787408dbb205c36e47c7902e1f1a393c8170e4d1e6641392928f03209c3cc477f8f021dfa3b9c7810ee51d763c0875c8e8f1e043a3471d8f021c723f1c7e50fc51f4e3f287d28f7f1f943df47a78fca1e9a38dc7e50e351fee40788008fef203c3fb47a5901e1e923cbc80f0f2d1fb640787ec8c9f20ec327477790761fea24cc777093120263bb880c8fbf1ddc3ef47b38eee1eca3c4c7770f111f763ee880a8dcf202437347db90121f6a3e4c8090f911c8e40487228db320a436c478590521e12392c8290e491a7641b869c905b20d434e4811905a1a723dbc8330d391ed6418869c8c9f204432744998f6e1262373c7b50931004637380108dc71b8c00846e18dc2004236ec6dd00211b6636c801098eb09e410f4c7180aa340a623c68322150fde04083f6812f01ec04b409380f6024a1fcc08107f10ff604083fc843f01fc10f421980fe086210dc07f0435087603f821c899719d426545178d32145a28cc6990a31146e34c851a8a2b1a6428a409180f60242047c07b011d025603d80948b6319cc2d844d18cea1342266c6750999132633a84c8899f19d426746978ce21a5a0a9c07d02a5054603e815082ab01f40aa451d8d3214720d9c3e3036530fe04e91e694ef04fc93b49a1808242ba477c0e1232d22ce04e8ca890db027465247a1813a327a3c7c09d19351e2e04e8c968e8b0274649473b813a321a387c09d19051c3604e8c7e8e17027463d4709813a31d2383c09d18e11bde04e8c768db7027464746bd8c261aea30ec57107924cba232c23708af1d641ffc80f0e890fb6192825f05310e9e17c824e86eb185c127433f84be034c1928290866f00f461f430d867e1ab419b41b3a3aa02a4139913901d2037c0d9807f0dee492a0d9c0e90366037c18641b381be45f4054817d04e6037c03d80c1007a199c3318665048e47e403681b3023e009c04883a706ea0d8a1a6c7770f410c366758123807e493a074c0ab24fa02a68ea80a88157027464540a98152498c0918d21259603a468f844506960c3493191831a3605b40748d1f00ae34541328d1701a602ac38588170f1e0c9413f834d034245a40fb434d9a2e03a468f805704fe498c68a91831a22088c2e390cc861b048c05492630c6a4b2a15ec1a104fe08462e381f682af00941cb4123813a048c647815701c2187404e83df191d055e0918ddf0152498c8c1821125ea18cc15e816b1b46034c93183ed01d2377402b80ab0e1a20243ed8de12626118c0ab8de8824702a493192ed0152048c186846502e30384858412384224bd40548211061a0d3422b812308ca038434c806d00d2120c0928562824709fc22b80e101d205c434f86a5067a498c1f6918311de020c03d803d0182048c38785011996382c94d832501a6015c36d91868247048c034434d8152084434f86a5067a498c989846307fd084632182111bbe02a49318d870c6a37ac2f9809d191e037c351869f0d42378495f803d00da0f746f28583085e376c2b8840317dd084610880a924c64bb2108c21101520c341a682ef0d791bde00b812700d11af606f926301aa031c6c98cbd08aa01ec0bf8728869b190c0549263230618d4186817105de0d32329c0190765154e00b9240869b498c8ce82711b36364c224834d1b1a29dc203c5cd03ed0d3606f8057069602ac38588170f1e0e7493183b5076e01b40218d8a861b498c18642118152498c8c1809d0cb61994662834d191e377c6c38de901be14041088deb0be61bdc27042119bd2111c931863701d2378435e8ddd042215b402b83db81561c3440487db0a990d36054926325da02a431a92630c860d34958869f0d4615fc34c850105de21b46cd40e988c24a62054c0a91a260154690807901d2346c9868d1702da034c1ed85531a5211240558707104e1d2420392f48aa7346c6898553088a136c68f455380f2034c0b68055064a461c11085531a2a188603f90948aa7083c32943db81d202a468d869f0d4a0cf4689930d1a2e034c690807902da0154693919901561c1c41387490e3e0c941ed8407a52a027463b80e103fe465c68843db9a4e034c04e8c771a42194c35186990d3e1a84691857f0ada2d840cb83e502622d241fd84348327010c84f40a9832603a46ef807502d602a49088da301a6359402a825d01561c24414873b1bd6027464792f501c20f7c203806d1b0e004c1ed440784ba0274647819f0be6085411082250f150f6e07086a50d420f7c8cb806d002e00f412b821c8153368c6b280a907b618842038445258d101e04e8c8f01c2153c69e819b080e118c069816b04ba015403a91512616154a452c27b0c611e2e8be8cc68aa7027464780e102d601d42a9462188c61a64241817f0ac5154e069825d00aa0274647840723c6153e020806c880f027464781ff00da010469e43db88c602746479347017602bc3188cdb257d02a6319816b00ea368c069805504ba37a422380ab0e1a20243ed8501015237820c9c3db01d21a9434f833d080e064c6d683250a9e05fc70b4193880e05fc34f86a501d20cf41ed809d0f16321c6ae86211b7636dc02a8192880f1a7c35280e9067a0f6c986817100ea02743518699080e326c6b68dad1c36015419280d325da01fc2a78e1719a6) (ReplayFast.packedGroup 6 0x478e3778824a3b719ec0a69222a39f148403d807d091e139425e91bf82c63bda7cbc0b5016e0c8407f91c9237e05347cb80ff23a13e5e8e7801b016a04bc09e813f0262004c00e82b10236126c7cb50098c0a226a7cbc081015202e400f807d20123e5c72e83b5078217247ca51d18a4e42f28e7c01b002619d408d51cd8a8a141a8e4c08100fa4706251851aa37f22548d891bd861623da7cbc08100f601fc03e8f971dd63e1c72e840d018e08ac8ddc02b00c2496440a51b18cf60ad463f82c2913322442728898a01301fc03e8f9b20120bbc81651ad8d061a5a77ac16302b23bd28d5c2f9054a0d028d4cf9b02b63c6a8d3c5270d39469634186cd0d2d3bb679681631dd9468e0ac815b1da94686303923e9e23056c788519f84ee06a40fb519d84e244b28cdca27142a0da4502511f8c0a186c88f51998c0a083c41591df05e106c60d781b10cdd0fbe222834b074a4d441f74d3186a234c28cbc5b50745465629c8e02a31701e42238798a31315a42a8518582f205428c1c67d0d853d7e7af83c51eb945fe020806aa2fb20e440c508fa11e1a428bac5890b4545a620484031dad456e91e907ca2b31ef43ff51579b160e728a8c2e50d2d453e28083e8a29b08946c65149809604628a2c5f307d544fe13982aa8c5317cc314513b80fe09e4060513984fa07d2898c04f224f16bc0e95111809e009a885c2a305f2185c0458252a1d716c43098615012d432e12d819d04460852857c0bf016607dc00b806c9bcb11648654dbb8a66021c20c8dbb02cd024e06d8092922b437c3be48f984e60c82475c53b11d523a62c3859e8dbf161c36f48d98d9a1aea467c53b0d75047629d84c8822f047400a8116882b43ac3e98415119e23e46f29078919f1c6c03a8073119e059c07f87d3122a01e48578e1711b242dc47450af919e42ba875c7711bfd233e29885330a4e236446788e9093a1d9c20a50cf893a1d9a866c49d0991432e1ac83b2a1771c740b348eb8b0615f41a088eb0675105620a80ff1c5f38846ff4df78fd61ffa1ccc60d0d750e3e1c780190731244636486ba91870124211835307211056461841511b22416298807500e637dc6ff44159c5e244448a807500f201cc85b88e920c6147c29f853b119e23e42348e170fa21e9420a86070bbe241285bc537093a132a6eec6011bb942c624e84ce85eb0c0417a50af80ea01cc6f950ad870e133a853c383213f126c26650978706134284ac6d30af141e6367922aa0ef0c0c16150758f6e1fec2fd50638936132a717c9150cee1a44716c81b0d2637fa714c3870b61389607781509c431db470dd0df0569385e2a285089c2b09e418e4e1190361a3a706c6d10d75382e40e84bd0c961a3a703c5930b22009a701c4a30a2d37fe03a807705ed37f614f935c9b8b148c6e24df78ee21c6c6f9c10d02cd37a63fd87b69bcb01d403c851f0a6a14ec4748dc511b1378641591df05ed377e0d182189bbb01e403b8dc89bb748f43474dd58eda20743474dcd88aa12240604dc98b1217ea6e2c48f0a1536fe13c91fe9b771e9438c400b80aa1e4c8d991532372002c0f44db780f211243cc4db1802a07326d6c5390a3536a66e485b89b4701240484d9fa4a24d041a990b29b37012c0e94d97873e10140314d938ce6074a6c7c0c9081600d40444d8d8192102c01a87309b1710140304d879b0e407c1e390169b0f0eec1e0901a9b0300f40484d7d8abe128c28a4d7982ee03d40a845818c2e10da288c51102a515ee2c086ab0af535d613982ab066243aa6b8c0df008642b26b6c13f025d35a625185350aaa14526b2c145025d35760658035081e022207ec151229603f428a4d59805e018a6aacd550882112c8314d55a0ea10fc8334d518b3219ba6a5c2490d750d6e1ae835b0cdd351e939839c9a8714f421747db8fb6154269ec453076534e624d84c89a6b1b4419d4d31879e0eca696c4410f31349e0be80c09a4b0ccc35d4d238792018468ec6fd0f6611c268dc04b18ed345e0bf812e9a2305048e1801500d1343613a82aa8537110c14d463d8c8a18f435d4d03817e122a67ac53f0d7523ae139818111d5336e0c08cda98f7067410a8c7b038d33ae24d876699cb15c42354cdf868a0e7266dc281216d334e83c844f20ed332e29f84ca998f06940e9463f88a6122a31cc63f0c721aea662c0dd08560242197c32f0d7507560ea8cc1804a0e4a65ec7990e221bcc9398063000e0e7265cc1a503a932c636b8062995311848514ca58c9e1d4a128c0ed025d093612886b70499327e1a883cf0729326e3d4846a992f0a0418f4c93a17e168a647c323062d322e06e84290125321e1a8839486ab0d5c1aa866e99070b0463fc75f0ea531ee393873c98ef03b409f8112907703740474837a3620e7a30ec0530c391cc60398730906b01548a8483380aa37ca0f5c44503d51b9602b86e490630344999482f88824a32414c07925910d3e03c834e904f015c8f7481f8096433a40bc43f25c1205603992f290230274904480f80960732406c6992175202e04e90a680c7014c031405f80a6017a030c05300c10196029806483cf01540f3408980e6022210ac07704290e8602b83a0873f015c1cf43eb80f20faa1cec05707390e9602b83a48747015c1d141ed80aa07b20f4c05503d10fa603c83e887df01e41f74801903e))))) (q (q (q (ReplayFast.packedGroup 6 0x263a99ac0e30af54cce0868b9ca6630dbc1b58a02a4930f24924532f833609a40f34d8181b2360208ac03f01da04f408a532d84764cae2d781a303a14ca624e8516a64f05ec71253258196110c39853238b2e009a990c6d10c8d0fa61a3840307d149962e292649f6b0b3c6df4fa79f4e080c7da531d88b6144c2b1531b81ea470a98cc019022535b607682cb1ad94c5e32e86550cc619a4884827103ed4c56024808ea6270f0c2078035019610fc1a2927b0f1a46cc3c287ad06e2139c2355311a3660e72987c04307ba01aa2cec6070b39487633c8587243a1a42938c5b524e14c3629f84ce8977148c24784baa4fb066c93e530b81fe43b2984c1cd0b614c1e0b181591ded4c1618092dca60710ac31c4fb584023ed2980cd69222d4bfe33484cea5fb18146ed52fb8a7e134297cc22d0111349619a8d24a5ef1c443d9846ea5eb066c0f352f3841e41ea976c75d05714bae9758e9b078e40ba975c3c107723a62822c3bf20894ba61e49038a5cb067c41a52e38c12070c970c2b90b4b473c2d251c584c6471296ed17d063549f60ff927ca587126c08e4ec3a5861c3a0d9c1b30f1d3906761840b1c813efe1008fbea5b714fc69c52d984420c8c17d52d79e62056c76c52d59dbe056c79b52d38d1e193c40c52cf8b1218042cf52cb893a4d02964c513222d4b1e2c3859ca57f4afc10082051ffe190c7ee52bf9f563f4c10186431f714af688182b8a57714fc83152b9877640ca778c16302b23bc21ccc6730731352e2168d4aa56f126c856c53f21594ad633b86c0a5670c0488352b18d2a181491e52af86960fa2953c1c105654a8e92a8694a5434a7c718815b1c854a7e0b181591c654a769498e9aa537003c0028d96a53310041cb5297877e0f147b54e519ca60edc72852958a42446a949c3bf078a40ba947c6f322ce0e72946c6150d753e9e7d382051fb5329665282b2a51707fc1008e94a513473c1595287a5520a52942c30321f20c9c3bf8844a50708ec1554fb3840608047d95281801e0e9244cc6b311311e4637c8791077e49fe1ce800700c149f612e88348dcb1b940f4527b868a0ee41ce5277833649c613581e8a4db11ac658ccb10f59499e01e80d900d5430e86183b2a4cb11841d9525f8b9a44b292dc35307ed493e13080c92371492e079849d02351f7688481f48f3f0fac31387dd0f3d491628990a883db098c0f64d7d8a720fcc6be522fa45e1cca91ac2150e7e48be4048626a1c34384313522d8cde11741b083f8a457051c1f185188fa31fec3e852298eee1d4a912c105021a264a911c47f0725487e0fb801d0181487640d87e90b39486e24d92198d1619ba905c6072415431e36990c6a42f00fc037521186d6483e2c4859c91c7192c471520b86d216723d2c60b010e1edc3d28418a4131a2c27052078c1206f41458238a40b012404b52039faa3f942f98feca40314b46ed51ff861646627c3c14d1f0d47ee1a59162923b14f448e447988f2160a8fcc7e510361a52795cf2b02b63b4a48ec60f123947d633d923ea3e7206c34851f1856a1d74412868ea3df14cc29388c8a3db01ec009807f003a074c12a51d38b3e473e3f68758912b0be403d807f054a22528e4c105056946c604383e51e0543b629d9062a1c31f7491350bb82b63b2a804c30b21093e5e85d869c9e4f1d5c1594ee98d1e382e8e9881a90d706ec0e1886a923b020403d847f0869240e29484e5105a1ed43df8e0a91ef139c876489b810201f429b889a909f0414086884e8bf70f942fd48e3897a227615a87c18eba1f0244dc49d0a350c2605b80b506120c847cb488d8056017a445c54321f121f636491ac86132234184887d0d9a222a43ec0b5003604bc184887c9133364c12a48958c22094a43ec87d11172274185892090fb0b8c8d643178f6e1fb42ce4309913602d400d8309062e0bf428f812f11c6472444a887d0616222c44c88f6912b053444a487d90fa402434e877305ee2266107889891ef01ec03f807d1dd2058c79348e3911a0c5a44fc7fb0bed226e18b8309239e2236870889f0602223244cc89b0616247244ac895113246c244ac8f70616225244cc0811ad214dc44c830b1206139447151eb84aa479e009801d03a547966f485f6a3b7478c34851cf8d721ad403d807f24bd0c5e18b8309016a02dc190801b016a04bc44791c98d721aac9144f97803602d47cb4f119e223e428ded1d30ef50c5e05a80b7062e006c7cbc12f00f6223c09f8f1100fa3e42776d1a31dd90c2605a80b71f2e0c2419091bca37f19ec8f251bda39222548de888ea36301ec03f82ef1e1a057c7a8488f80f6468c44748918d261d82184c0b51f2e02dc03d807d06120c5c448888d029a227c1808eec91232244870c2ff061622da448c14d111f01ec03e8eec861302d47cb9063016e0c24369857d0a860c84447814d112246fa46bd0e1107d224603d807d029a2244471830b1dd922460a68527091e13a428387d50ee6214c83c88c6911f22440a691bf09d241e444746eda3c60b0a184cf9720c60c2444c814d237d0c2619180b50036418c097813100f601f48f38141029a46fc37688d709d204347648e43236200ac0628061061233fa376c14d0cf6418c8ed830b0dda238a8dfc07b00fa46fc79b46ed89ca1bb48e751e7829a01ec03e8eeb02c63caa8f2c2c30d1e) (q (ReplayFast.packedGroup 6 0x13a457054a5935a25fc2718998a71714a49c554a38cee19ec33c8b2aa79b4f3421b54a184de0862843c82b0f96421aa4fc35307f1527687a82b4a93719dc8f85499a932180c3028a92a9332b143058c00a92f192c2855495a92a180c3028a90a92b2b0c3058bfea74712349d154938b26163c86153a3a1de133a3a1d3a30e8552460dd82b2a91f0d4c1fe53b589364ed2a46c6770cf62cbaa45c0ff20c5522607f90b6a90f4d7c85b542b83861824a155485838607044e745978d12165c3375483838607044eb54818a5a149c61941f18cd2197c0f854738c0a2a920f8c1f10ba1168e86f87eb056e51cc2d1547f81fe059aa3ec35328f701341c94bfd8cee19e45fe5479962a51de33d9230a8eb06ec51e5405a80a45d2a25c601289551ce1b280ff099d474e8e982b88adf14cc2968bf08acf15bc181907d1032159c84090f8a8df14b4a3754718a5a14cc5a4546f8a662faaa36c52d0a662fcaa35c7ff0fea16e2a34c04f0096133a1b0c60d06c1519e6078a9726b62892a32cc0d0a4a2f72a31c6030c022f529bec60d24a20ff4228845d26fa0d82a30c1c32891517e308937ca8bb149c2968c048dd71bac348545b8c320a14323508f8c02423c90754598c064dea8a3d41d228e513aa2bc6090fc927160e181c11389515685f920e920704344814f4588a23d12a29c5230a5e2fa2a28c04f0729513e30d867d0d813d1623f9250882f057c20b4f3f9e723d142da8f3ea89b139458a544b8c0a29c2a0fc531283d50be29e942ea89306ec51352bd9036041495e5447890615eaa22c89d0985510e0e089d8a8831d643f688e8a87f1a04327543d8a5a3042a1dc1c1139550e60828990a86f128c90454359c1641f2a19c11719c550c60dd82b8a85f11fc2bc542d8d0e0eb4270542b8b0e50a68e982b2a84f509c3ac82b2a84f16243f6859ea84b119ca11c6190c8d4bb6976869ca8431edc3fd941ca83f504c628541b8c02506a2cec6010b390d86012801906c150762c5861b0be92fd604384168b3b0dbc2c487b50fd61672547cbf50c12181c5474bf59572182c5fa541b8c0a180c5455419a11a08daa0bc087105a4c263d3841686c30d841a99308a82b16c42f08390a82713949f154118a6214b42998bd2a81f011c048540d8a662d12a05c53317b15026300937aa80f07044ff5405a5da1fc2a01c285049d500627288e2a7ff11442bc53fd8c022d2a9fdc61b277d4fe6301860117d54fde301860117ed4fd633c8690a7e706d415953f1828e380a9f7c45108ba191a9f6c1c111d1468633b91a0a7d7043491853e988a20fe29f3c60724394f9634e875d26f14f8e08688e391c647c29f0c35908b20fe29efc45d0c614f7630087e4a7b707049ecc5890c024f5e85f859ea59714fc20d84510992127c96553d581664d029e9c1910312269a9e8cceb0bcd4f3e8828694a79b4d042398438a797192c36253a9a7521db246cc2f911b14f263ff87eb241d4f1e0a682f6a78b008c00c8118a78719c436586ba9b9318046e453c185da34da9dfc67f06061b0a9dec36126814eee34384e0a7731a1c2e851f38b1619e440991f2a76f043491953b58d0613829d9d0f305e14ec670d87fea1c70c0418d90e305e14ebe22e827b275d3ede41590750f963eda9d7c21f004a4d029bfd37f107d4eb627284e9176d4eae87a86c2a753207487e53a782ee452a9d2ce0b0d293d7e7af8e4ca747437c15c53a18ea60aca9cfd2bd10354e76253866ea737013c0e953998a8a4b729cbc19118254e563008b6c922319c448853938032074a9c8c6cf0afd4e3e32886baa71b11cc22e9320a717139426148d98ce223629c4c2f721e60aca8bed17d0d1d17f62c5861b0bf94e1e3ae82b4a70b043492ad25520f94e0e1c59381839616c29bfc81d06354df61529320a6f71f949215379821a0ad29bbc30123c14dd627184e51781424633b9090a6e7043415c5371831625a29b2c57126c94dbe300936ea21b0c2c886536f8b1241d27cbc10d1f2d4db633b8ddaa6cb15b4713535585ce373a936c0d124d91e7e224879e8f4b14cc3d24d6582fe359230ec0d10c394926068924891331abc44c479181a21e42927c073249d36ee3058dbaa31311048c441eb81a207aa9a3c601268d4be601992f891ef148c47b52118c02484290dc6752435465e22691969c2f148470b482f81aa20ba1f6c0d307d920a62248828869f11141a7482784ce209a0d5c1ab26a94cb6027932c87d310f41f4531d82f64c72937c17b259146ae36891aaa2eb18048ba4d29860643e264bc181192d347e06e80909a23037c6884d1581be28d240ac0c51029203604e880c9a2701d434c80791a42434c68f80771a2a498c689926f1a52198c32d9364a62f170498b536b8d9646b29b4c2e3234914460bd8510998b01146625367a4a20fe424e8353099d1b962da86e49f6f19342854e9184f60302737ce911cde080c7db4e9183fe080474853658b6a174420a5363838608da9afc0ff05714d762aa8578a6b706f430488e8a6b309c40fd5345804200540e95157a68a000c0069156a6af0e5495d8392a6ab0b240fc5353834207e29a8c00d07394d3e06786e4a537037404a433f84460cfa372d29b0dc94d36231934b8302158a0f6c19f03d94d26025811aa68f0dbc8ba533f8a76132a99cd3370a4614bc4c253378a4e) (ReplayFast.packedGroup 6 0x4fdc630860717fd457e029915eabbb173469855db889649eaaecc07f04ee0302aebc44506960e72aeac0f524dd574e1a283b9096e0dc2ae8c0dd08a2107c048801907ed4ca629b9328ab9f033c03155cd8f0e0dcaae5c52928015726a4e9106ab8f0b9c81655c585fe0bcaae1c44d033620daae0c4f32b5956fe0a38852ab7b14fc26444c38a62130aaddd1030c9e1f9428f93a2ab730bfc16055b78c021fa43fe88e92b6b53a40da820d049d1f6e3ed8cb4ab231b5c0304791887e1e42ab4c5432ad1541e29e95068beb18042fa54e98c0253a2a2ec53128b94e0e30b9382a41f18049074e298c2638a297cc0c925f1539629a9590a19b14dc86648eb8d0a1b2ca7244338da623aa218c4330d6a10c241bc5b5106e49c2ad9c3c500620182397c72f0df2017c00281e8ab6314943da55af807e01aaad6c10523e14eb69d68ba109de304aad5c25704aa0a7410f55a98a8a43e2ad3c04300dd569603d8081086d4e7603e80810a3522fea97939c90a32cf430d8b3e909b214427784f31099214642884f5117d568e24784c0a95f114424554a7a94e52ba317c62f043d2cc65988b86ab433f7c1008e96ab3f4944054559d8b263c3aacdc60d04aa095c2d8829f0b26087aa67c68b299d5666a938646ab2f095412b829f043d56561078de0a7570c049d582b297a713cc5e94235841e08d2ac9c5430af956462aa8e02a453083ca4892290bed039e39d80e70e0d563e98582b4aaef0e1c21c556f8aaa15f28dec60b0c0a2d3a802c20d05e13ebe18091bc9e1f1834ab74f0d810255da782cf05200a3c3c1138fb89e0b3c14111822d1e193c1678282251f5d563618082f29d871cec0548ec30e15562e05680b70555562616d9587824e0bb2ac2c26f04354866251921886c30d841fc5581817e5602ac1c20f05e1534e05794d2a2c302ec8b04d0daa4e3432ac0c0b30555039e0eb80e7044a1c3aabfc1a3043955f60bb80f5025d55ee05880bf0916191aabcc20f271136c60108db0aaef0d4c01355758a864b72ab9c3fd0b220d4c2d85571aaae0a048ee556f802e0094a0a556d944a0784608556b854a095aab4c4471aa9559ea939320aacb3d840ac8f9aaac71b44152824f2ac331d419e4ec383ae3b0aaafc5f3042955769a180a8aab70d7c1fb54a7a94e13bcaa555598c162862809cea12026080c7f45557850218c2aaac3251f1d554e22f83b2aa6f54dc56350778cfe41da598c2ff166146f68de94aaaaa3530c28d554f856631fc83b554da7de4942aa5cadd15c21394574441988d21062aa4ca11145a138c52155479422290c2348a1eaa8b1a24a97866ea96b0c04a5a5543805a0182aa0c2ed2a7f049c173479f8be61e7aa9ec35121853ece0dd938893b70c2c18089da9d173a2c7348fb31f4954ee0dd8206aa7302c4057831ca23f0c0488f5537841e31b29cec68b273954d653e84e514f554be156952e99170124645553395062ad42718a9eaa6302f41d95527816202cc3184e8baa4e3a2aa97c2af004d54b622a848aaa5754ac4ba84f3173554ae27684e512f1535617680aaa96b0c2c56c54a5a96a5294a6a8c14aa4f08140ff8e74aa4b1a2c25382af0cdd52cea939525296554a6345866d05b552bea578b04a95352a45a08b5d09c62dcaa54d4a909d2139459c5527979e30ac2718c5aaa4b13a42728bba9d173f647d98e8aaa470ac41aa515780ae455aa90c04d0231547e1858accaa3b1d8c41f551b81e203cc3375519894a0d8a9d9c2b306024ecaa32c1e121ad514e07b866ea6ff290c0f08c52a16b4dfc95a4d9fa8a65192259c677211e12cc9bd43f1a16a367c1f890b8aa2f545c27484ed127d545e53d84f512855456a8a84e909da25f2a8acba109ea265aa89c5a50565544668b84e0aa1f070c553431f816202bc18f45f58b1217d2a86c45d29d9542e139831ea43b0d9490e550386de540aa1dc1c328755326a64882aaa13538c11c55078d9611e2a82d5050a4614945ed5505981614bc5f353918a864e42a81c36b17291bc62a186f0aa03162c2fb53238da20cf23e8c5f50fa21422843c525210d1656343866f0b2a4c8aa7fc379099d075602781d4a9ef03fca7b54fb8c1253ea8bec67722f953f61b2928922e953ee0e18f26a9f3437c15954f786ca1342a7ac60f087153ce3048601158553c62a289a2a9831f2ca6053c9a79253a2969c67b25a553be304860115391f063e084c0a9db020406054438386510a242c64b090943d669490f5056553ae3078910a9d316242fb474383861d0c11b54e78382509aa72c2e10d2d538e3a387f0a9c3070ca13489f8f6e162444f54df83c216e2a6ecdc50fa217d2a0dc1bb1415104e2b48412951f506c54754db85ca46b2a6cd0bf268d535e0228118a9ab13c45d154d3817a122aa68c45b24a1533e252866ea99b114492854cb87c60d9421754c98f96141a47bc109113a23daa63c1bb147553163f2883d0d81530e22d83f88fc31f843474bd997b2182c3018a9c97b32f643028a86a983123c24254bf802e00941c851cd891e4732a5ed4bd0c06181454454bd97de182c55954b5a96a5292a5dc4e509d213b44bc54b9942206ec54154b78cf619e458054b589ce13ac5dc54b3982e13bc5d254b1982e13cc4cd54af9636138c57454ad8cf60b02a54d4a916a952ae1458326a95313bc59a54a795fa))) (q (ReplayFast.packedGroup 6 0x4c1c96a48e78a7e0e1cad248cb8a76425a464c8e71196148446448e78a4a14ac473523b870634e28fdc5390a314396872850aa17742ec7915163888a47ea778d1b32bad399e0a4814b22c538e691d82b29c6f3bc496b4e359c6e399c71a82231c71399e11282271ccd58b60af82b69d0316cc1d24e65a4e658b271bce371cca08b4740451d894614729cfc1c1273e0c6ab4cc02500460ac297fc53f070e4bfc71456978c0614cc3f254e78c02539a9c3d20f270e1fc2b04c255254a095a254c023095236b4b048514ad2b14b45aa56938d36592ab48c52d18695a3e296852716c14e0630a838d27015a3612a968981b60242b42c593039238a2b41c103056959fe29687e4acc31ac43538582a4b3496440a564f877e3502b14c10d12a155b630394289b5f03440678daea90b066c15954759a92190c699546189b60f82980c67b23b1476ea429475155d1fe608687f8a1bb07048f047f9ac9e1fe4093867513c219cc57f8671160a596458347f98ff2437432b865109c2150c3388675057630acb3088d6a1bb593c07f9301057619c40a282e70cf61a4440d881922061d7c16182fd05664c8c70fce1f0ce619d4b4289ca9c3f19cc33a94608ff358a4b2780ff2602051433986b30d4e19c433a839b09b6049409382e70612387c60a8c0f15fa19ec3fc83b123b60b0c17e90dc8ff33044ab685870b760b1437787f89c3f387c22986b30d4e19c433a856b07a6529c86d833d29660bf446b5629ac9e03fc98086a70d6215f40bf8583028a19cc32a86b30ce2049c26d82e7061259fc2f386430c660cf49dc827d1b994c0608693012c525a0cb2785710282372c1ef964f224205040b18cc2ac53593cb1481411a6d58a6b4586730082074c0d181cf11de58a4b44568b8ce601040e981a3039e1acc35791211342094ab44d64f02620ed41ee81411b82372c6e18571087e13dc93d9687a2ce1f0ab14c6b30d5e0f5c68a912104a54c0635886a70b0603842be83df224201b400a93012c515a160e08a98ad0719cc33a8c0f03822892b27c1052c9e19c433a9681821a2662b27d64f021a19d44969659133559fe3589078ac9f19cc33a9224880b1014aeb44998c12593a008c34909320042b3ec10d173559ee8b387829c3f15ac2b88e1eacf3108c1cb56778852368ab3ac587062d59ce1e78dc0ace30344ad9565d803e5972b37c55d0af951563009454acdb043460a566b8ce219d4339953303864dd660e9375189d599e2749666acd32ecc9ba8b9caccf13bc60756658086321ab31c6730cea321ab30c6710cea2c141858c2aacbf0434611565d8d6219cc33a86af0026020421a8396aba70e3c64840398072574a3e8c60307ca14943e8565b841e0bdab2cc1c1154d537e34094dea8070bfc83d8327041a500ab2bc5312179595613e87dcaca736b4b28d3270a29593e0e19428ac9b39c41e08fca9983005c6605633ac66418ab25c1c1285159264d386011355406e1e2901aac8f14fc1c384c8917f22fc01351e3861619ec87491e30635591635286a1049e3b0a65ac053019e096c65a56438342366ab10d617040a5882b20c6750d3214dc35d563f8a8a4ad2b1ec535222d58ee35a86b904a558e6aae83530151586624d90632c321322b1bc677211d58d6876853b2c670134264563186160bc2b17c74d05293bae07780f30a2d350e23f8d429dcf058c7754b8182c605647734ad597020c2c56a46e5889a1b92b16c16d01aa1c42adcc27b043d1b0634081e12b7112162a290810f961214360562b8a621f92b14c15902c632ba777c15902c63bba792cf251d99589e0ad8f2e9e4b056c7924eeb82b23baab12c3b9068a067c2268836ac4707040dd8a60ac2f00bcb0b561f805e01823a7c7230e9d586e0108112ac0b116c289925aabeb116c92d4f958352084272ece5d21d9397e27e91169cbb14ec3698e5f2c0a056cb0d857d264e587c19484db1cba056cafa83c11f2958869548290ac3f14ec33a96112c0a056cb0a8638ac375844b0d8643061958762e0866eac3743b4b0cc04d18ed585e102805eac2b475437b4e5f9cbe1adc36990ed2c2a0cf453b8340ac2b584472f86b70d4214ec33a863ca60349bc0bd93009cbf43b40268e5f0262434272fc6d30a76031c876857d009a15942558e5f2c261be43e48c7709ee57d272fc6d30a76031cb02815b21da15f433a93270dee1aec19185650956398c72f816d032e1c843e384f69cbf397c1948e5cac2700ac030549f88a2527ab08c6d32c1f14ec2c1560d810e252ab05c1512c0f0054b03560982f60542b03c0230725548e01280232a455816369853b2246160ab01c6cb0b0542860bf90a0ac0306a413b81f4abff00fc08c55fd989630642728c5c801b0034007883492e357f45ba818b12e157f60c88189135d57ee98b919d0b6133961de8ce4abf30d4ca6155f780aa0b121d3c611074d4ffe13f81fa8aaf155c9ff8514abeb058c0ad8f61264e3e6aa14d1d90c9250a2af9c10d2be314c44715287819e4a1c03155ef887a11b2af6c0ff267d57a622d83f6928b57a44a284e5128557ae54f8ab509ce252aaf4c4f309da2a5aaf3c30b162921063fb8840abcb1864a2f55e38a4e1f92af0c53326f556d62c487ed0ff656d42cf532385f20a9499155dfa1ca141aaa7c67f2a9d4d3e12e934e91af19fc46b90f8a7ef) (q (ReplayFast.packedGroup 6 0x3b7a41bc16b02de05b47648ee11daa55f4098814109b638c476f8ed9078220dc8d986d724fd20de26a84dd195a32ac3a688372caa3b3241bc4db1f6a3b3c76c957d028238c476f83c1026220dc7718c9706460cb47688203053120de4139197000e362a413c44d0b6a067c03b826b00aa20dc1cf82030f2646cc7689153104e0aec06691b902da376476a552b82d63b22688d4bb07ae344476c54bb81be3996a5580709a2335c476b80df00ee09ac02a85b5089a0d147698d1102823b5403883b507be0e7c7328edca95705047694e219c420bca830c3cf24c93b16a55891529213ace7628eb3077e4182762c3b707763b12a52d4a5278354aca5d84f509de2642956c9472533182c4c44a938c12181c54952778c0e250291bc4ed09e6303a8f5cb6d09ca2d5a795cee71e5546ee1808b7a96570c045ab4ad595aa0bfc5955177964a0bfc5be4f7786020c2c5694f0f86022b52711c4d309b244222e7c5cf27fd2cc6a5a8b309be352d4180951f09ca371e1858ad09b1311046914d6f821a2d726b3c9452bd53576086899a9a1f0414086894299fb45a47b74cdd99ba3ddc2058edc99bb103c2018eda9963034465895ee99ab00940d68f0f072d32de091872bad62373a08fc72b054a047cb5381272d551cae15382a5024632dc0a08cef054a0a9c0918cb702821caa65bc67105da32da661c43f0ae20ef4238472599ae058c68243f79a9a1fe4671411f854a19c4aa08725023e19d415283f729ae32deb5a872b8ff2373a1fbc0cd07ee1c9411f8d83033a014c09886430c6a372c6eb8443196e1bccb0f95b3076a0efc3958dc0996f099c03b82210e721e6410a816902de17cc8f58dd308b6371a395d6631b851c96152872519861cac65587f919ad1cae09f8d668e4b1cac068872507ee00bc66a80610dea1c0402c82a5044246ec6ae8401081232dc66e82a5196e058c09f8cd50e4a088439580d12376102420083f7005e018437a87011aba047c358865719ee33f41a98d0e99bb19cc33a8dc11b8e0d4c1cb804d028932de33a8cb699ab0a9433896a0996f045c0b196b48e5719c4152872b02620bb4b5b472b8e4a047c33a82210e56046c00c804d1b1203148dd84010d62195c3218d0f1be1205622787988e571cac3218d008e57190c0b18cd48e4b0fdc339867104420ed432186350bce16cc65b8cd51c461c946b785cd1c020f0470e4725818a0ed401786730cea08040cd92770e5645cc38087250de620540e392ad080204141b48131071e045c67b4cb78ce219cc1da85e70c6a0fdc15280d107920efc65b8cdd22ee04c41768dcea2ef19c433985e7255a35cc2e68e0499bb0f241e283b50ce619d411086f50e022054200838f1be932de2d98d6719ba333409885cd196e0804956917724ed383e06291ba9be337c42058e0e9b13190c66a4d678ce20bb46614d0f87f2530c1fe80bd02a2145a664c671278132be1a384032bde17cc44cc7ab26760faa1fbc0cd0ce619c4308864307ee22641da86350bce32bc1238d3f1a92598cb274caf995e35241e48d4c995f0ed4358822104765a946f884391b1237ec1df82671bda5a8c2e693e10dfe359c6f78739033e557a44cc3f70c86047c3398675053e0a941108caf1a9237c491b823b009e5ae466a8899253246ea657c3f7023e19d46879679195e33240b1934919ed32be339804f0cea08ec44c83970802047c15282212d724d248dd8cab005a018437e87b32d76056465756bb905e11b466c843b02f647aab3cc6751a7e32cc0b18ce31b23013408d4d0f87ee19cc33a82471a7e012468783532cf1343e1fb82471a7e012415296bb023e19d46a28d0f00c200b408d8ce29a1f10f437e87b3249235321fbc643054a00c41fb82471a920f14b5d80610dae1bf43d68d0f2bde3512687c2471a92047c33a87b3105e353c22d8d9124a2023408d926f19c605646874d918a26364468756bb8ce25af26c8c67502b2338c3cfc04502350fde152864300620d9408f86b10cea184421c879f19aa32cc1e2823b2d72226403086fd0f6620bc66c8d9108c657bc66883f70a2632bc0ac9349195557be20195ee9b23337422194c308da100c668479f823e19cc33882a504425aec1da83c50776179c31a8d491c4638042d9823b1b22099c9f0879f1c1d5aee01886712d7635246ae87030dae0184b5ec13127815aee01886752d72018437a81630e024d246ae8d00ad7319d4098813322925ad23cfc34708161e7a0abc6730cea005c0ab51eb8ce61acc15386111bfa4a9403d91ea823f03b408f56b78c86372a08fc2a50ce2047c17696b71b9d047eb5b82a5023e4d563389354ad6f0a943fc81212d6b19c41768ceead6704344964d2381a2348ab58c7f919dd339e6b987f919cd5abe3fc8cfaad5b32843fc8c72ad5719c41738c88ad53467c8ce8254ad4f19c41768c889133009400c8898acc70124b3156a58d6219cc33a838f009e10d41a98394ad47119c21c8cc91bda4f8440a84091bdd5a8633a8131022e0bb40998cee8c53099c314450f82f6143c8a5569fad3e062c0c489f6ad3f24c40c8892681f703ec0a855af81c256ba94fc137253d5a7658382ff16bd5a6e4e289f8acaf037cafac04300d9143606f80708843108428695f4a60f14c42998bd6a10f180c8434ca58cf6329296bc10d2cad239e30988e6a5ab) (ReplayFast.packedGroup 6 0x846101825d01a603e409486d723d201949738210a0c33b7c13080d307823a0476696790dc93a061689352946b0f041e38ed9214a3b5a4e9c27f0b8e487a39cc35120c10b6639c8619025209f451a8ecf0be60b6476c85cd24be3b2c8658ed103ee00741d589d31db928d6224919f22ce16cc2e68a351db10b6613e834b22ce1ce422485f305b2432c7658e8122590b66224834b22ce3b4474082d8874b05bc8c5400d85923b4a005c00b001a0e9251ac34b0749084610196dd000a079a07cc0f51d925b3407c8ee3050209ecb0e8ed481f303d476496cd01f23b441398ed504de587207cc2111d9a3b4c07b80f900420b4488481f884235b3405880150422080cb3c8e31146a3b62108c0d32a565b3405f80f51d9201d4108802326363b8422792711c624a0476c92e50b660f5c1d952e580aa034c913875125ca3b3c13c96eca503034c2da927d2cc63b2a938d52b00aa03d47648075042246e48d9922722a64d8476c85b5250249c29b0d52b01ea3b2403a82112d9a02fc07c80f7004632b46558d31076a1722698d36122be16cc0188d30a63752ac02a80d32a565b3407a8ec900ea0844913875122a64c6cb76c3ed1da94c6e13c8ecf033e49c498d552b81ea54aab66d6cd1daa04a419082cf1da55bae22d8eda906f0b3c41b56cd81ea3b24010821f2c3b0bbc76754ab889e1134b66531b89b63b62884ccab195a1a1cb0e4211a212096401081f522120844771826d2da10846884825900420842884cecd04c63b3c12c8021043d388e0528175106e0b3c76a4bad88b234c45d68e309b1305cc0ba8ec91daa2eb4098931a975b00c42b48d889133014c2b4844101aa1e643d488312956100485484fd07b50eae6568cab1c463b8476f85691dc606a47678025002e0eac1d995dd076a3b5c37490d30946137c88446e98886119c76d8cdd295617cc1a3889887573b8c767826700ee0354059845907563b6c2f9854b00da38c22a5c5690886014c1e48bb71ad22f345d684710a961ba2b74c16f215507c615681f10b2d5b9e221844d08923b7476c8edb0102274ab72c44304da46e2b71c16d1da95b7610195ceadb71eb4417555f88d610042a690a8a95703542338edb19ba10f4235454d89fa15321cfc39f1d9a190cb3c8ed0873f0d1422683b90b660e7c8d980570c863b44067820504c23b2c8b882d11daa580441b96bd1d9d46d6066813900c11e6e1df844d0f3605d476a91b50b6652aa8dac3bf089a46d4a55c0d51dbe15a4b7151b58b6a3b3416cc2d926b11e6e1df80d5089a015c13380770f321bcc8da879b0b6a3b348ce8ecb005e5b6c031479b80ee099c226805701aa1e6a8dac05701aa1c4493996dc902b0edc8da417784ce557a094c8151c6204a41da81771dba02bc76f95f507863b5a40ac12902ee3b741e48ede825304a440a41698f6620ba094c1771dba0354a5581291d9a01540b4826902fe42ac7704d319a623b5a66fc3b719bd5b8e99e83a282ef05dc71883df015e39920bbc177102b05f476a4177ad9603340bb8ec900ea05fc77081291d9a080c0948ecd04d201540b4863307da3b8c40a8748adc318cc77154ab80ea05dc76446898362087a31bc0cf2c2d04a60948e31238e5b82094d6df02520334029817f1dc205f476a94ab02d202ec02f86fb0dae1d448e381f52c0206847678ecb067e5af4768844f08823b8c31b8edc825302ec05a8cad195600bc0188ecb1dae06840fb81f50d120b5c0949110adc302bc05d81f5002e5aee0928068a95702bc05d96bb238e07d400b94ab00d15aee05d8e312dc244b4b5d56e19c62014c0b485b30b8e17347718ed9089a05f40bb817f1daa3b24770826d0d7e01d406692f0adbf04e476f56dd8b664b32b6dc271233a5aee0fd96bb1d955b6621e834707d55b5e21f87ad236649eab6acbcb18ae138c61356d3849a088c10289c6ada30b6476a429584b6088c14a56cf81c63b7421f84412d9b57bc76c4c8f84b6088c6479620a157110485556cb8c863b42a5dc0411d9607fca5d8ed0ad93190c76e56c787ae3992857c3d70b9a42bc1d956c5802602040568edb00da0f7c76e83d72d723b62b61c0df01815b060b6825f0f315afe0a88ec8ad7b01dc13291b8ad77080476982d11d9944461aa9110ad7348d406a8ef12d6f1eb46618edead6b18d47714f9584b2096c12e82611d9e3b347ca8ee2ad63118c22e8ee11db601e40b791b9236648d4aeb56a59da2081406b8261233e0a541118ecead470cb476951898d7e4622688c729254a3b346888ecead430344031526981ae11c291ac3bd1dbd201e93f8ecd0342201c8d9874b0b6607e48e3c2d11da51d2e1df8305889a0e8a14bc5f304b601dc86582230e7e471c404874b24d218a418282968aa7154c0364a4fa2663b2a3cac26724690d7e13782ab0476498c7668ecb0cd2197c10f835f017a117422c845b1dc63b642e88ee10b6a0c7476a86bf15aa293ca9482010f2a38c21afc35f09464d02972c07725c959e60ff82031d9638c4b31d27f11de3b7293fc5b5089a035c76f8cc3077a49fc3d6565581ae09ac101964f877e1b92a4fc41b293d57be26d8ee0a6374c6c769531d82d6575476450b981ae10fc85c839f23661eb42388565263a54aa85cc3432172144ca9555eb906e3b4a93fd1b307453ed67698dd98282362e7188c978782)))) (q (q (ReplayFast.packedGroup 6 0xd141dd819b1b2d07b67718ecf050a344471885f30336283c1dd8ed722623b2c12681eb844627520cdcd111c6208147658ed322623b5c1cf8ede814f00346888e310252029c76e91911db607b476c81eb033507b60538edd0252114c060801f0b9a0f4c69e419b814e3b74094819b1dc21154aec80c11d9e18cc0f6419b9a2238c464b844500f2029c76e800d01a6344471886331dc609840cd91b722be16cc017912d1d95066e6888e3101f204a420381751daa0b6409786f302620192053c00d1a2238c40538ed9033616cc2e38ee304c206a40e881eb840a3b2c76982d1226507460698d111c6218a40148007006200bc40b8ed71d961e4c2d781a10ea24b140e841a99a2238c437991670e95066e0538ed9001a0a146888e31025244b4765802f040a18a437d87512d4a07dc0d4921e814f17341d585cd0252118490f400d9da200340538ecd0b9a323a053d6cb1dba3b44094823d014e110c21e8ee31db609d4a7640a79da25ad4768819b1d9e098cb658edd01aa34447188053014e01dc38887df047a003409481eb1db6020406082731daa136c76f91891dc107ae768854b03363b3c13196cb1dba03546888e3100a607ac053c23d03363b3c0cf8ed31da2152c09480a72dc609cc19680c10c6a0aac0408ee304423b6c2f98794847b066c76782631a2238c476996cb1dba0354768800d0a96014c21d845f08b211847708edb1dc6388c0f5c5f300ee43820cdcd111c62066c76982011d965b2c76e80d51da200340298129254a08f4996845f08b211841968ed71dc23b6c7718ed5078a01e4135816d2155066eb658edd01aa3b44006854b02523b4c12292a503d610ec22f845908c23b2c7708edb1dc6066c03c826b1c4620d2122ced32d963b7406a8ed1001a152c6888e3100a604a4767807704c647148f49153069e0914060843b08be489c7118ee0848b3b3c040886f048a3b6a1a7cecf00ee03546888e3100a609d41398ee31daa5b8cb7242458b8a07b677185f310e507aeb658edd1da200346888e3102524a9499684591dae3b6c0a7c031078a32c2006c643001a3b642a58d111c6204a476e80d5077e10fc1228edb25be46cc3d6814f1d9e01fc3948ecd0c6a11b4771916904d6362499682011d95053e76c854b1a2238c476e82451db64b7c3c99153087e03540a78ecd04c607b40f5826f857657aa0a7ced90a9634447188edd048a3b6c96f878d2676003409489d30e523b8c03e8267069e3b240a781ea848b003409480810e523b3476c90db1a2238c431a8ee31dba09ac6c482011d9618ec3208cad195608f4767879b1dc209bc35d8245039e44942d78439298509be6888e3104d636241008ecb047a3b3c3cd8ee11da60efc2108ed7068a209a11ec26f2505003676c854b1a2238c46568cab047a1ad435c86e91a4a18d43218ee31dba347476693172d521ec42e58e651db6116c770879b1d9e0d7c006866e9ccb344471880d525be46ccb5b4d1d844210ec6888e3104d636241008ecb04763b3c3cd819f1a3936266888e3101aa593a692c2a50dd11ec6b00919304a91ba62a586351dc6344471886431dba0efc06a95810876014c07c81290f623b343748ecb1da60cb476a82d102da580498f8ecf2c3e1b5cb5e47b19a2238c41df843b04d63b4c1968ed502da07ac76d845b1dc220bc35f92ef0f611ba6960919c847b3b646568cab047a560431d86e8847b18ec110854b087634447188cad195618d43218ee31dba190435d823d048a3b3c765819d0f3634763ca8ee10be65baa374cd251da518a61df96a08a975b2431486351dc6399476685b51db216cc3748de51db611246888e31025203542a5826f254a0aac22f823b1dc23b2c100802f1dbe32be1e485691a3a5a822a5c0d50c6a3b8c7328ecd0b6a3b642d986e91bca3b6c03c826b1a2238c476785f310123b5c1a895531dc2152c76f480988920f1465746e99cca3b3431a8ee304d604a41e98edd10124a9426d8ecf1dc201dc44c46299cca3b342d981290c6a190c15082a51dc63b7413585b51db218a41da83cf1dbe3b5c40492a501823b3c04085710dd1202622f84591dc23b6c03c88988c53035409496e71a2238c40298f951bca117c76d8ee100f25a8c76a86bf02ea1c4440486292b0a3b3a44cc3cf1dae3b7c1da8d111c62362444c4405880a018a7cac0c1003e0eca732c5b3191d345613091b89a23344476e83df01c23992688cd1102de3b8426d8ed92d724c7476d4d1182523e5476880df2d8a42bc92f8d151dc63b8422d8d10a15f3b6cb5c92351db134562a18f951da235c476b918b08ce49c41eb8d1506b23b7c2bd90af07862824a5d8ecca4e311047ca8ed11ae23b5c8c580d51db20edc1a2933d0739497e22e82752d8548d67ca8ed101be5b1a7cac0f9025232b46558f951db23b4c1eb81410e5a04bc03780b309ae0b2c00c85c89f2b3e5476b804307ba3b4c0a0806ea31715c476f4f95868a0edc21f8f9501aa015c07c8129073a46cc8dc80752d7d459676c8ecd04ba015c06a843b24fe5ac477141a99dc6117476d84631dc248d41a5807900ae035421d81a91d9e096c0b79164880f05d4b6843ab8756101a884c3c71dbd323e8e39358867f02c48968ecb0df61d446478ed505a207f419f8ece991f02c48968ecb018604a416681fd191e3b3a865c02f2369) (q (ReplayFast.packedGroup 6 0x80476580050016038c76e80c3016204a49968ed72b6618d437e8ee30f665b9c9248ede81cb039419180a71d9a00348b9800f057631c4767800500164984765932f2a723b5207cc56d0aa103960538ecd001a45cc00782bb18e23b3c09380050016038c76e8d111c62249c15194a10332079c76f80a50c39029e8e3800f8016029c7668c8f0d0e003a053c0050016029c76c84db1dc205bc0718edd08823b7c2b88d111c620f2499a800d0186014c072819b075a282457088bd01f1066e51f8b17082a03e60ee879881cb001400580e31dba029c76c8edf0ae2136c99a8ee1001a030c6888e3100a616cc5d68edb074a077c0f289e4814f00348b380050016038c76e8d111c620efc8cb96b4801f00348b380050016038c76e80b11a2238c46568cab191e16cc3ee84d71db25b3c966400d9dbe00146888e31001600347668c8f0d0e1bcc0718edd018602b407c8cad19560f2409c90cb2b663b2c76b919303420b5c888400d8f861bcc002800b01c63b740618d111c6200341008ecb1da63b7c1e481390ae246d4ad984f700523b5c255932d0b5e3b3c64f82631db210fc8ab88372dc50036002800b01c63b740618d111c623b7c1e4813900c9002e76f8ed1001a3b3412e8d111c62080c00280c3001e0f2476e800b146a1c8c09c85b30e5d003e6888e311da2003476682110e42002e0058ed909b63b8476f8ed11a2238c400280c3027205bc2b581971da60c8c1928ed5059e0c7a005ced1001a3b3412e8d111c62080c00586f322ce45cc05380e5035207a400783a081cb34440728004814f34446c5400b9a2238c4768800d1d9a080c00280c301f204a4005812f02623ed4032400b9a2238c4768800d1d9a080c00280c3015a03e46568cab0d16002c77084d51dbe0f04865806300ca3b2c018823d034a444476b400b84ba34447188203089605bc00280c31a2238c4029800b03523b741df80a6801b03e4094800d238e04ba053ccbd000618a2006c005016232b46558127001a3b6426b84df0fb9003609381311da2001406180b11a2238c400686f32c2e293a006c12702623b4400280c30162344471891671da637648998ecb040a585c19f85b3074611342e38ee2800b001476e81d103363b640538ecd001a344471884db1dbe3b841e4856904221eb493441ab80620f14b5040058c66066c76c84531a2238c400680a71d9a080c0698129000a07bc89d8ecf048a16cc8528ed7006207ac3ce86d723d2017c0d58c7083d707ac0cd8ed908a609142d983b3068607b476d8ee3025200140f7913b1d9e03e441484fd09b63b840b991171d9109160f68edb1dc6066c76c8453025200140f7913b1d9e17cc0538ecd03a2003412e8d111c62080c91791c4800b07b476d8079000a00340538ecd04ba034c0f68edb00f2344471881d103363b6422982031a6216cc51a8ede800b074400680a71d9a09746888e310406034c02980f9025220d4419800505764c7c8bd41ef9daa05d4af741eb833607aa0f6c19b1db207b40cd8ed9075a029c094819b1db2464400682851dc607bc14183590102114c07c8cad1956431426b81b1004e00a40f78ed503363b640e8800d01a6029c766825d09b63b8435f817509ae0d642298d111c62080c0298cad1956172411e887922f508f607c8129026204bc1658ed283df066c76c84531a2238c400680a71d9a080c094913b1d9e0f4c6f285b3293e471476b917300621bcc88496dc83db0f4c6f241d183363b6426d8ee10882113cb708edc83570aec07c8129263d06a62da96e0833734447188c9703363b7400680a71d9a09746888e310406034c37296e083370e6c00680a71d9a344471881292caa4594771819b1d9e01fc748419b814e3b340cf8077087e344471883bf001a097410180d300a632f421f8d111c620efc00680a71d9a0974101819b03ce1ccc8b986f32dba001c6a3419b801a029c766825d01a609ba053c00d01a634447188053014e096413f827704fa3b8c7678ed500ee066c76e844303523b641df81ab1d96068440381d10b6618ac31386bf0be63b8476d91312172205476b41d19a2238c400680d3014e09dc767819b1dba06a476c83bf0356074476541a98352066c76e80a704ee3b3c13f8ee3017e00340698d111c6257742e68ed71bca202476d41a9814e09fc771800d03363b7413b8ecf00ee09640698d111c620ed40d58ecb03da06a411e8ed8835306a42d981d1a38e4d4a0d4c1a903a107b600680a704b209dc767819b1dba01dc11e8ed903de07b211ec8992bdd07b6688819b07360f820cdc0a704ee3b3c13f8ee3001a034c6888e3103360ed40d58ecb03da3b4c1e983d91db23b7c76b839f20c107b613b8ecf04fa3b540f6823d0e920fb211ec07701a6344471880532d8107b613f8ee3089a07ae1e98ed8835700bc10280630df61d4414a419b814e09dc767827f1dc600346568cab03363b642e68d3d1bca0d7476d85f303d64d4ca6781ab1da507ae76782851a2238c4765824d040a07aa0cdc19b03da527c76d41ed814e09dc767827f1dc6066c226827d1daa00340698d111c62014c0f682971d9507be6888e31040a3b2c0f6c1a12261066e6888e311dae0eec0cd80a704ee3b3c0068285238e4d4cb698eca8337029c13f8ee3089a09dc00680d31a2238c42d981ef03da3b6ca4f8ed70062) (ReplayFast.packedGroup 6 0x238c85fc5e1294d2e162aa8e0295f32be485f8b85229e43ec3008b19032242fa8a7c55511792e1685f914f170942fe5c286b91e22128c17c8d790a2e150c8a990bf0c022d6c8b2c10d0616459285fcf77217e4596a4e90f8a2a72b4c3008ad6970b0be48a98b7d0c022e128a9cf1122a6180460f8b25021a0ad43a991df2b8a051c0c894e518a1454e35c8e030aaa454a8b1ce1b0e2d454e0c88c5895f30be48358f1122a62fe43008b4f17ba2be408682b50ea6477cae28147032253945f9515385f241ac78886b922a62b2c5a2810d06160ad43a9908123be43e4429854327e1454e356906b0d72453c0c8956f15e14546adf94e4a29f41842a1883f9a5220fc3b19076a2671d4c3af9076a1f7064458a4f118d721ab48a28d8b05f20b9c89986b905f243ec356914f063233ac2519063099255bc70180ff08464c9c7888f770c0245448a99163291a13bc8f85163a96a31b28a9cc5914824e7c62b5151967e0c045e6514f8946594c95d5133a0d60be435c86ad216e55bc07f8d8b228a44cc8985145ac32311a6c5d0b7024e03b46c55133a46648c433d8af8a2632d440c88bf0a1f7128c35c90cd06fa0e1c83190fb07d944266619062a17334545b88189135541ae85c90b709461ae41f6906b21721004264837d21f7530c70150b9a0d6177c85c906b0c0643ec83085e10aaa5b5287dc2f920c2150c2aa85e129524c14a5950e1a93a4aca63dc25b18f542e683590b921c21a6c9f150e18ba60be434a881b1032440c349875f21f542e63018c2721c2180c85c8bcaa1f70ad487d87c3145e30943608105160e049c4cd51078322305a87dc9f316b22d7c08291e312c6049c56650e18bc241aa865c30122f942fe0868b56a1730d9c0f650afa83e307a7bbcf7722ed42ae1ef8646a0d741842aa82f920d542367118c1aa0d7181c3018c4d03222de2830c6b91c0735e470147218cc21964333866d0d11146e390851a9987043c088802690df19f443744a981aa330a1fac3f5095108d63028234996b01dc65a45578a6a155a6f9c5311be5416622292ae9f6b100cb6c4f978da6233a203c6d1080d337e21f8cde9f2b159414a455381be154a771c53f29fd039e8b780e69a87183c6a14ee1818a584a1d3c2a5074d3abe3088eae9dbf126cb1a4edd80f6597276dc0dd2ced12ce30084b29db31844ab14ed785f256aa76ac6112b2d3b4e30094269da31b248a84ecf8c0e5362766c60d28293b2e2988f969d931814a704eb38c124d8a3a1c6090e853ac634c92189d5f0be4ab544798a7a11e2748c601279139962c894929c63148c8e64597855a165a711c5312825377e307938c9bb3073c0e981a32c750f361e6863e9b2f012c87d4d8b8226045c02690cc9b13050cad74d6d80920d4c211839286630cac19886ba9a8f09ec6ef4d3182ea1afc978423384663acc1e083bd07723ac2119c2331a620f1c1e18eba9a6341641e48eac846708cc82d4d2da53a40e2692c27d03f534761a891789a2b062c0c8896c9a230d9407f84cc902b20546234cbd8d0243a2658c611054a1d24ab54cad82220e142664cab8a4e0534a644c978b1e38a2647c49b09c131c6339928c975b0bfc527c15905e528d62758f7093a7161c30390bf241526560a394e4919f14ec2be431f8cea0c7a45ec6cf285d08ce119906a847b0be4368823c834f069c2d48d9a89870434261489f838623a244cc14d189121ce300860914e521be2c5861b0b7114660868b5e81fb03f428c4837810e14cc8468238906b182cb3f483380ee47f2413cd7929c9205e6d8934886b75a641ad469781da5442342c68505c21b2434b48158936418c264804d0726008c1ab835306a213840bf813f238604bc6b680a92435202639a8208900f070479347dfa2061a4c3eec2b50f870564ac6479d9c1643f23cdcb5d0e96258a3c9c61b2a011d2e17091ac8e93073c0e9861124f1171e2e393fe8e6719e48ec472fa20e1ca6910883c84eb116c13a472182a205540bd8514801b112400647119d62102475746e98dd2286c8cd86e906ce282a374d33123351b9608681051329112e225856b073a5a1c27b462b85fe0c2c5a1462787a618fa30ec3bb0809152e223914e88db01e48b1445f80a6080c12e917a88b31b2462344218c0e180c631440785f21844b2043edaca247021d5c0451a3d0e8e0228090874307048e9439f83820b6415c435f808201ba1a7d5090b3d0cfe30786cf21110c7e36788ce85b7180444f42a38d5610e214ac6790cee192461a8c43054630f451d81c105661d643f685a1052a176c5d842d9a39e168214bc1c114750a561b5829705290b5e35686b92cdd0a8e33b86790ba6310a14bc49b18190a561b2836b023a303213bc105217909d61a9934084df008c98c42699306261c272898c848b50742c5946a847b0a9419c42339d660f1475e42118c02070cb2d820f2c5a4d8a0f7c49b2c8d07b6298810d288907ae305941683d3182c04385332831077e1198457056507761bf92fa83a318542d841a9841e58c20cdc5310a5a30520ccc66b0cba0b6a094c423291d03960779116814f034c68a400f81aa34b2006c3472289002e20f8094800b344471896df014e3b34007800b001a00140618d111c62014c76982cf1daa05b4134879900ee0394767400b800a5b3c00540e5814e3b346888e3101ca))) (q (ReplayFast.packedGroup 6 0x25945a984ed09d62da42f28b368a33045c35686d912c6053429381050a322d7427a82b5217a2cd43a9875b08f21f2c38d8b450a1210340b34519820a1ae4356936b0272160c72180e107be1cb227cc03d05f21ab442784f90e9614645af8b8709d2120c5a1451985f200f427c86ad0e96213c0ae851916d22d4c2748483166d146629386ad09f21d2c2a182f90a32123c5ae814d0bde14243de87e51bc220f495a85f316b51ef617c86ad09f21d2c5ae85430e9e0bdc3b98845256a17a45ad474f8be22d6a2f7c2f90d5a13e43a58b5d0a861f543e98773108620b417b92b50bd62d6a28cc6ad09f21d2c2a182f90a322d7433b814d1956141c3e787d510021dcc17b85ef16b5146635684f90e960be401e884f0a86120c23f814d1956141c3e787d50f7a1c7428c84e91ade2d441b384c08a332ccc0868df30822130227cc13102ba150c01e82f90a32327c701856509f22b3c56686d9821a362a27cc68d061645945a988a3114227cc27c8527029a1f143a791e1092e12540df81b70db1386e298814d091e1d3a701c2f905cd37c6086949c993f150c35685190aba0c648a591ad193e2da45a98acf06160434ae44c9f8a4e05347c8951f091e141c0868c9e8a332dac5af85191b17123c291814d0a0e327e70d87ce909f1ae435685828e9f577c179472f829a1cba01ec6b90d5a00f42c142d7821a2c1a0b8c04f0b5e327a080cb6b16be146444e403d82ba0b5c8a5884f1f36057408082d7229600f4124813f25a900f608081270202057416b914b109e3e3c2b282f906323e747cd955504be04c4110874f1b16398c0b88143007a4b526c5c2f905ce0884067962104063e047c285d926a51d3e12f813102da1d3a427c15b1be23c6c080884f1be21ab46c58e028e9f034c148874f032d380e0a281210f3d37c6080815b02b20be4093813f063200147b3824305de3d426c5cd8108f24482446d0d51b21213e35c86ad21da233c96193271db658648d44183818a2232080c1011dbe4344876410182ba1ae43568117107215742ad914b09b6040479b8f7500ea015c2c192d52ba2090c12582491db63de47a88f431eb23dc4222834b04b6067401d80d31ccd04068a5898f029a3e8402b898f029a213c8a5811705f21ae4356858325aa5744121824b0492037406082591f463e3c7c48f8101a600dc0ce8d8b030604042364d8b80ae04340818963030a11b24c7c105021a263a6bec1051c052f4e086889d913a443a481c0c70e6120e635c86ad0af91f0e082968082bb1ab435c956f02b909a683180ff246105763e182f904d220e40ae8bd312064b5c60b49039206441c5af4ad1820a35720aec2f904d21ae441c906301fe362c0ae8b750a5a42f20aec191163a0ad417f90bd0ea6477c0ae82f290731ae42518d790a2e1f0c17c826910722b446be81910a8620fc6c58b1a9afb2dcc29687b521be43c2568c7c305f209a40cd87b521be35f413487c30322066c3da90df26f2305241cc2f904d24184568855f26da1ae42518d790a2e150c13487c305f24184568855f239620e427984e51be2049c4b14ad1a91220e42968269217920e617c90610d7235e4134883925ae2d5241cc4a30a2e150c85b80ff1b162b4415a830b10721d4a830c6b9094635e428b854326091dae959876b2b193c4641591df2b1935f66b782b497a74b5c6154089818e0222461c52d182d1f0e41382f904d2230c35686b90f852e165a4836716711f0e8a294111e4e20ac85e91df0bbe4b5c3e189f303822d5a3e1c7c3220d28060c4899091c70c042af48c385f209a42ec86ad0d722e142f28d7d07ea1a0c25183b3228a13842a18d7923820f8c46188e325ae2d7a471c55f10561a74840875d11c6201c50091470bbe2de2500d37916b1230e6bc8a0125ae0f8c41f83011186451c33e8c130a5a446a461d1ad173e2c043a582cf022e230c7764a01a5ae441a471c9fb1402513c4fe455f8a625a52134d1970bca41842aa854311c63c4483582f90abe432c8988bd3024e09a2865d1312196388c0c88b44a197432c5a44bd389da2f4a865d0cb22ed15862f582148abf465c23d91790d7241842b0855f0aaa150c78884a3273a1ab435b91cd0c0247f48f490b4a3fb31647118c28a39b178423d85430d5a1adc8e691e98c3237f432351cda16a42ba8bcd19720c215542a18f1105f2176c8bc519791c6049c6bc91cd1e2241842aa82f90d5a465c2ef82eca39b0be48308555239a3454300818b032225a28e6caf9031259228e3c601176d47163008ba0a36f303c3008c12a337264c3008996819303243985197822e46b4a5295649187499c20f88c30465464e1b581eca3171804600518996b2186c5ad5179a2f20ad46b7810d032230528bcc753210245e40c88b7f1706513c5c3517998a6315ca278c5aa2ef2fcc7118bdca2d357cc5a25153a752563287dce23144d2cae5958c1ea05b146487e8d6e9c0704344b14af9a72a2dc2471d0fb15f20be435c83191e22380c471830b170a177c2f0902c91af150c46b502d85ce52a481648e38d721a6c5c2851916be177c2f08b872966238a701d0fb15f20be435c83191e220bfc70185430aaa20fc2f085df2966571a87dc2f91e222be487d85650d36454c566810d0bbe178456c94a711c5454e7888af9032243ee35c8b850bbe2bf4086869b1636) (q (ReplayFast.packedGroup 6 0x181c5654103807a057417c968f030e040435c90bd0206126c91d96471666180c59f4103a8020ad43a991df0f9642f45a9814d0205061e01e82f9030e063c59c82f9007a04042eb8b6f0cf248c20c7c187007a04040ae82b50eba20940c7814d174e175c9fa8c2e831f063c080815d0a31063e08082b50ea6477cac6875b0e361f2c0c3803d0d72149c85e816701062eec91d818f081a371460b418f82020ad43a991df2b1a1f2c01e86b9247645dc35c83810b020f8ca4b9230830f040401e815d05f2061c5b68c2d029a0ad43a991df2b1a31420c3c03d05f2061c57c81870c0e1a6c080803d02ba088415a87590ea61d6c3ae923923be1c6c41293f5031e30bc0a68a3f03120bcc0b381c1064a383c105418f82020ad43a991df030e180401e815d031e05342ed8ba6831f563462c41878202057485e92310a4e0a52085c4e5221d040607f86b920c6067401e815d05f207ccb47868d021a2d545a9814d020252a42eb8b590cf21a4440d86930f9a578c081c2f70e9e0b2c284410185f207cc0868b5b03e600f40ae82f92d1e04345aa8b530216040c1ab818f092a192c08082211baa0534081810b1142228c17982f704ca084c16586dd0a121cf43ba87d32132158442192b5030e0c420c7c4950c960be40a688a111462d6c1f38dd505e60bdc10986dd030e063cb5e435785f207cc086815d16a6053401e8b552d1e0d5c40d868d05f240b21abc7cd0a0e0b2e2a28b5e833b04340ce82ca863b04144af42cb85f207cc5ab82cb05af18045ad42cbac9627ca0f9c15d007a03fc35c906328ba04340f98191181e28948db880683e717840f94243829a56320f9c1910d7203fc831803d02ba07cc086814d180907ce086803d0d7203fc83181f322a6305a0f9c6b901fe418c01e815d032259f42748c05029a07cc8f082f30eda207451281c10d22303c33c85d3182107ce35c80ff20c600f434683012965040601e815d05f207ccb47867b01fe1a3435c810120c652a4086869110362d6c3f286010bc22d5a080c15d05f207cc35c8100833b1ae4a45410181fe067418590630201067633d819d0d1d07ce17f831d0bdd067618e881a807b05741ab819d007a0bfc12182d705960b5c17f81f30bdf206c87b42cb85960c763498a4e85af03fc87686ad0d720b5c0868c2a85af0bfc2be85431a5220f4349898f05e5090e01e835705fe06740ae8243056a1d4c3af91df05e641dc44c42cb8d721ab441e95932565090ea3b803c837f5274694403d833a00f41ab815d0d5a1ae416583011072150c12190e11622149c0df424381fe43b40868b0502b21daa0cec03d02ba1ae4356819d04860b2e16b82cb0af90b5e07f90ed05ad0b2e2a18b13029a149c15a87530f96477c28482f7217a17c45974243833a0d5c0ae824314760534ae2876d21be0ad49bc80ff21da28ba121c2ff0bb2177c12187610d82310c62f814d21b9090e17f81f3a2061a4c15a82f301fe0534876888e833b1ae4356959326d61ae4b0c8357107e0d5c180803d06ae4dac0ae81f3033a04fc08b41f3821a2bec0b281bf829a56343b887730fa621149e58506833b00f417c831902ba3da42ae914b1e5a01d41ab86b90d5a053444982b5031a468c3a985832ba2090c1258edb21023d947a58f3d1ec61b1c4f18449068e099c0df819d1ccd00f601e82cb06ae22dc180884f0906122423f84770bde04b409385d905f21ae4356831d0afa03046fe854303e6174c03882ed071e4b743e18f5d1ea63d2472682030dd10c7617c80b5063917be45b884f091211fc07f83ab159d0b2e45b884f091211fc76f90ed1a3e03fc56741378ba6347201ec6b90d5a1adc2be855b007a02c424482a7193d00f6093812b0bde43b435686b9007a04b42be84db0ab6150c6bc835702ba160c83c847f026e22dc655807b2ba2090c125824924ce347c06080291ade0b2c3e187cf0ed50b2e1658b6b1e5e3cc47218f291e663c8c0c682050c3935be9b5863305a20b3c14148b78d721ab4093812b0bde43b42be835702ba22dc093812b0bde43b45684cab824e04ac2f790ed0d5a1ae42be854306ae05741808acf0dca19f4362883d0d261f3cac64acf86ae049c35c8137007a1ab42c1847f20f215f42a18d7902ba08840388127025617bc002830121da2b3c9b582cf1dd92b3e165933916d63cbc7888e43078e10462088e0e85970c0409c8e4f059e393209bc03d0d721ab42c1847f20f2049c09585ef21da15f426a85431af21a2c1ab815d071e064c76d85df19560b2c16a8acf06023e447ad8e97026e2daa567cacf116d32ae1c786b30d4a169c3374c9f8c62191a5b5c7cf029a43844d14acfa53e35724c7c14d021a302a447c10d18190c76009801b016e046c18e888e916f150c0c489a51b16266a3e7c14d131d17be08b8edf022513e6011801902350d5e35282f909f20d5c35686b30d7205748a290ed01fe3b7c2b285ef056a1d4c8ef88b70f9e2da245bc2b50eba20943a987cb06362dac0a6857d0a86141c32592308f9f2e1c0a682f3296a54943e2c12702251ef659d86d98c022cfa1abc6ad0d720be427c914521da1b641ab45ef8a4e17ba36cc0ff116248cc45b435786ae13e22f7cb690a330a549184357a58643b476f86b90d5a0d5c076858320f2381c91144f9907200f40ae82f90a8615748a584f90a32) (ReplayFast.packedGroup 6 0x2bac5718ac91c9619dc367853b1c1e15f456d85430c0e14cc88d4f8f9f823e3c8199041295259a40c88b9b0a62471c3f28fbca0834104830ce0f20c22e2483fc6072bc14186707853126f6181c830910ca0d7207487b5061828e0534a728b8aa0833cf47c2cf8510a53cf60a394e51e79383e3678e0ea0673e3c7e08b43296640c4ae28f858eda20747c25031828e0534a728bb09f1f3f043158aeb15c62b74aa585311f1e2b7c3978543117a468456d502d83222eea7e0cfc10c5646fa7e0c62b15d62b8c5648add0cee45f429885431bb606443038fc115c14046b2c8a06a01b1804ada4f9195d63e445714fc1917a2b6a7dec81b1f092f4e2768bd29f472ba47cd875302ca0ad27cdc30b2102477c87c85431f360bca7cec54525293e6e0a393289f1305342938f889f331b4c1a04f91acb227727c7c827294d3e2641591df10a53e16348831b0cf62baa7c0c5310a4e2e62315cf810c562b227c0c2ff06022baa7bcc253034a15827bac1b104393da60c88a089c87390c59e4f658552439a7b1c51f23e93d761798f5b85fa4c8a7a9ca7f0c0a2efa7a8c2fd06793d2e296923e9e8f0d9407f909e9e7b05345d44f3b8c022f2a79bc20f29d11dde3f3877729d1165624d85949e67149c2998b8a9e3314b45704f178a6614b45c64e419e32390420484031e253906818840f1e2d1c463888e3f9c82100c2078e3e9e333c64820840b20653cc6a9183929e5f070c4e34f2d834a4e6a794c0db01293c8e8e784949e3718240e185189e23181c3008b929de7185c46c4e67a2064de2731c1b51d5d393e0e08587287e4e82726c76d21be4de2725c19115c1390e0c88bb49c7723a45064e0f8a7a11fc2c14e038c12180454047d1829a1f426f0c36f0a5e51526eac2fd05e5362e17c83409adf04342f180049a6b2e8ca818bc09a3b183c8594cf586f256f2388c7111c7532ae1a28370993f0d14ae14c7f836a50d262cc60f090930be27695f2980b19ecad64bd3821247c25c3c1ff18f92e16082923096d73d1c72582011e752cde299923e95f314dc8584acfa2e61bccb6e4a4f8c0648fa500c587073d27de30b825693db3ef42da8fc0931f1b3c2418646917f081473f48b78a7641e2451c6790cf627a2317c62f0bcd226663f82c4912737dc2fa4891807e01b2421c8432175223e0ad81590009213e2f990109087058c0ac8ee4907f1a9c35983409073021c00247cfa31e02a23dec7bd2046099c80147bd84b60984806456d80e601e4779450b8ada142a006c40100191dd629d84d08ed7533c45f474f9986133237fc43f088610f4834461d888611c20e9c04103a517c607993488bdf1b248a245e3a69236442d845a3885a368a2b0c04703a515462448646842b067c13182148a3314c408692ec8a1f11741fc450b887a03541d28c9a892b161c0e085a0890b19d467a4413a0fa420c9df440d89d2139453e435782fa34d48b0431180ee096c8dc42d793ca27b427289e085971444993850f09950ade21a9315085d06760ce8bf70c162aea0cec6090c0e2a420c7d4f3030f2aec3028c6082bb0704a2092a68207161c9054101ac8e19a471440898a0a0f94209403d807a04040ae8089056e061c35c818f033a03fc081419d986605340ce8b1b0312049c4d6418f986605349bc875323be063a044c089030f064415b408982ba00f435686b9030e4514a2e82b7044202246178a31180a4de43a9875f0d822c243a581891339022635686b9228a1ab40a6808918220b2c08289910e962bf4ae2876d144a1d8c36042cb8d5a067457e874b140102260a6848f021a4de40c287530eb61f2c8ef871b0f7e3714283958d1be61304223840b006a02242a887d70dfd0ade0c38101007a057417c86b90d5a1adcb4782cb16c22dcc5b7814d228a2d5408682b716da178c9bc810d091e1d4c3ad87cb0e361efc6e28df309820f8c0418365086e2e1215bc58713ee070415b87590fda17942d0836b16710b2e0ae82f9030e040435c86ad05962da45b2914516a6043416b8b6313ea161c0e082b70eb21fb42f285a106d62cda16bc2cb02ba0be408085df16d10b2e08082d705f20b2c5ae86b9062248ec5a08357070e2d44234837d071a061c0a68b7f116205744ff818b12de049c8318ad905ce330c08781e1039205547c18f9903fa4d6468f824c86af040416b82f905962d7435c8d388623040416b82f916f6061c1658b5d0622181c9e88b5086230be408082d705962d740c382f902022dfc2c3849b007a0574b4786b90f6a501c2d142d78d5a1ae417c82cb228a00f40ae968f13e6177c5ab82d7100d0b2e5e9814d26f215aca60875284cb177c9124213ab8a224436041f382f6452a0c3c2f9020217640c3815d16d2053401e8b7329022e1c0f982f91bc220b441587d3090a385c2f98b8283e72e0c30085d316f5067615a90f32b89061e0c3803d020205742ec82b50ea6477c0c7814d032230ca0c7d58d0322316a0c3c03d0202176435c80ff021a0644081d063182904060818101007a057415a87530f96477c0c392332462192c14a8527029a42f417b850b0be231620c3c2b50eba209483f4103820606440c34103830e040401e815d05f25a3c08190bd28021ef40c782d716ad063e080803d02ba0be4b4790bd19d651dc0c7819d0316049c4b4419d8c0e18045a7418f95a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xad407f92ff239213fc3018960a5a7180c4e45237a6b24ffc3234dd1840648da493cdd1063d1c861d785e6854f184405882a70e42093a075c67b0d1e206c88180eb124e489415a49278cf61a3c40d9103056a03fc876933081d703ac49346e18a5a47e2075c67b0d1e206c3f492cf241e1ff430088190ebe1a4c8818ddb0dc203aa493c67b0d1e206c88187e925a6249c96752d3a39225a2493c1c1056a04144935201a5860d94907882725e11b9e302860314d51b86300907d103219ec98d8dda89ff48044b340eb807637742c4867b056a06e496995f7069203ac37086e709fe571299cc6050c0629624a9d0cd12a54cd6302967ea6634f4c9b88b6c8ab314d42ac4f658c1e3d92315c68d0c55154636785508c3b035c30e40f9888203e266ac1a119a9339606a8ce482f305e48a54d1d88fe34721fac53907e915b603a856c9dc7127c771517b80a645ea40ac683102911b602b846c88bf033c22f434f8c120d3a122c61b048907ae29981ea995f03446574ed985f23b62997c0d32d81003e0b7800e81f305bc07c4cd5802e3352672c43f19c94cb6101934e881b1034a994ecf8a5e3b3a206d535081a13bc54b53278c220c7a98fc019011a01349e6531d8a66262a820c3ed07f202f47129040a06702f4819499b89d213d44cd531b8b12423c257864ea63314b460953178a4e5a42982c5310a4e2bea978c527161514a657f852916294bbe2968a5ea5cf58ac57f4be58a4e14cc5f252e58a5a14cc5f752df875a1a1c24d8697213d4b360ac8e30a58b0e0c96152c18a76490a95ac53317f1104e35486ad049d091e30d84128127091c0494557a19a433c24e8557238e0ddc1fc51a18a664682959c6d308f14abe07f8af897a3149c5e8529f8a6250f294ec5330a4e285a94ac53128154a362968b14a50714cc50d52818a662bca93fcb1528262bfa938cc1b24bf388c62649898a66262291bc25d250d439e9fc8c4c9e4b0be430890e7074d3c3e296941316bd2b567878ad497032e0479250998a6242624ddcc2509da26ea62acc2509ca3152580cb1709ca2c02859d2372165490e34383ad09361a5c831523580461294a88522f8a5a14cc578522b8a6214cc5ee52278a625032911c5310a5a2bf2910c5330a5a2862698c44f1a6129869108a610c02298a910c6050c122c82439c87328962de290fc04b004d48663028c62a41753bc54c8605183547f6298853315d94436298910ca3d3181450e51cd8a5a14c460751cb8a6214b451251c787da42da53cd1c714f2180c54051c78c0a182c5c94f539c063d4a8e2c6170909165633a8594a373037476d95bd012146a606e940ea34714cc2938aeea343149c5f051978606284a8bec117000945e60868004a2ef1d4c3af90d693b7276c36151658c0a56528b1c5350a35454e873824ea2a3036c1d1432fa33e0cba7d1c37d1f45451e107965b245617e288dc615218d39766b493e11cb944362998a14865f07dc138824e86530ca41974fa38b1e0e347d145598ab215fa883c5270a662f8a87bc48908ee349a879d4bd09ca2f62878c189032226a2873d40f04a54386a97921aa1bb1a2c24d9030a1ab120423980c0a197180c1f29420a177379490450b3934e13944c950b18a6a1aea84cc53317a9420ea488a32a0c32a647118aaea0834ca422d83eca0672be4b05932887db127429b83ec99630be465850318cea19bc35184caa05b06cc0735011829a421a7dec03f099d3e8e33a84a12a893e462108bf89e2300f412a4cc38a7e2efc26584c906f2330a5dfc53f093e1284661838909a12e3e5c78f11177d1586127856104a53e3e08f9160971f3c443018b8e9f1304ac0894f85951e1f923f0c6770a4215143f04f3d8302030279dc2fd2ab939762aa9436906f182c41b4915856624549294e4d8a5614a45ea4e4b862a0302708c53315b52e9e298853317112ce6881958e900318ac5e78bc115d22ce44008bb90a5a2e9c3948baf080e3e6c541860910551ca618595a9029a1ca25d3c62b17462f0479d92d690031b445e78bc1100214ec5d3956f175d2e9e293814d10a61dc45cec71b159343b496180ff159120065d18801175e4de43a991df22a1200633f814d091e214c3b688010b122f2a291c523091e1f063e082b4967318ac5a08b3903222ee259cc62b17822f3c3678b9d1e762ce25cecba325ae181c7078b94967314ec574830b0cfe3e2436c8fa3175d1b66ac9911a8c5718ac7c886d916722e747088ba720220c2c368814d27323e2430386010c122e343b48a7d05f23162708c30b17664e645d48ba79f3642dc3a990ee973b18ac7c886d916721b441859575119d2e6e29d956e96873d6cad44b398db23e445a18b9b2cd22ce49db8b9c973741845cd4b9da48647143f24b9b973a3cf4726885296871b647c8830b237d2ce6298852d17351b667c8867b0c562f0c36c8b39177614b47de923e96731b4429d90ed20624b0cab780ff1762149c8b18ac99cba059a36cc67b174a2b24a5986d895932e945e18e0f172e1cbe30392d68db3399c708462b8c563e3c5648b431c961cbc59d8b390a5a1b649bd472f8cf606447c285430e5e1b145d3883d1f8342dc88190ee9f0b06447c28147029a4ca45d34e4b8c5614ec36795750af92d0e5e18b431c9640b27dec6011799392e33d8e0f172e181c59b4ac98c56) (ReplayFast.packedGroup 6 0x1934260424780222d3c5bc860712a500464a782470022262470789430cf61a4440c875f0ba6064455886c1139d250e33d86911286206a4c4c247129e00f4307867b0d2220943bf881b0d2626225a4c07f00f60952008c2471c1e00424c4cb3928050046123894f0cf61a4440d9103096a00449bc8988967306d49804989a3ea06448db4011802247324a8d0090bd658c24a7c2471312253c0f785e11c1e1a34a54855f0cf61a3c40d9103256225424c4c2470c1e1a3401e894f0ce6262423f914f117a0cfc1f885e105ce44840554b278cf64faa4c4c94f048e19ec0f786911036440c593900926f22622593cf0f16e926265af85d32311253e1238e0f1312157c33d8691247e206c3009103129d262612384b58a7e249a123c989048e19ec25a8691103620648408b3918fe2c9c29885d316992c9e33d86911036440c9bc8b26967319ec348881b1f0a2ce45a44b4dad2e2f749fd8bd69667162c30d94de93132ccc30a867b096a1a4440d9103048e209c25993790cf61a4440c875f1036440cb4b8bdd13122852259c4b325852cce33d86911036440c5998b4926f2518c8fa4b498022426259bc61123d92cce308867b0d22206c12392c31f8212cea4784b2896b12d4913867b247e180c9f58b4492bb180c5a546e7a7c24eea25acc7f048d12ce01e831f063b0c640544247848e19ec348881b1032440c18e9411096a47d430185d326f212ca18ec67b0d2220643af881b2206126c26591f50c02180c18e8beb1432174c5f685ed83c20b1218ec19128e2091c33d831d0bda293c5a445ed89de48fc3018b4b0bc22cca18ed4710cf60c7225ac67b0d22206c88185ed27f247d400882b5096a303a2f6c4e528c647d40088e4c8bd30644a5e44cb8a3e43bc26544b38ebe25741624247848e41f440d869322062eb415a4247a8e2091c373915a848f51c425986150cf61a34347881b10421fdc6ed8603286a0b9c1239169036a2cdcab985d320862d342f485ed29bd2cde85b90cd06fa4102259c67b09652c9e5ec923e9193226c46449bf8a4e30b24c8c69113175a5c40d4989860613fa4c3caa1292228ba4b6ce9d1d4617cc741495d97ae078450a495ba24235c412b495791ce5a145df964692a714cc8fa4951a6f229b24a7d37916ad12ce347881b28e21f94b4b93fc863b180491f41b9893a554499440eb81d606e418e895b09ea13b42798ae716062c64675853b25864b0457a923b06ca2c9c9f38b20863b06e4075867b170a25b4348881921020c744cb951509ca26ac4df8d290a86511a18ec67b03722e14348881b220603acac7867b0d2220744d584ef12fa33ac18e85e113650c764c58607263a1ed20dcc0eb03720c744a784b312ae254427485e1129912ce18e81b901d6253c4a884b312b9253e0dc831d12a607bc4a786030a664dec4ae495383720c744ab89530cee25724b0c36528a9254e300908f247e0d942938952863b06e407584ed063a0624566431d81d613cc27a81b9063a07bc4b0853b24762bac708945915b525860f78ae1245e2bc41c1860325be48fc33c8b16863b03ac27984f503720c74961836512c22b8cb1b8aea92c34b0c1b28ceb2582528c348908f10365a5c579431d962a2b8418e86010a3e515491f83650cf24b7c58b4959a6f651545924813a16e43342b3c0ff06ca4e1a18ecb1515c218049218d39243a2c5a0dcc67b03720c745c285670d22206c40989438d264bca49ec5431179204e33d86911036440c9bc89428acf2e1418e89630a6206e449e860523e90c760dc867b063a25644b08691103607bc4a091f51026209ca3685672d2e261a4a0c6050c0625024b0c959063a06e433d893d0c0a07bc59b896092b30c740dc867b0d22206c8818959130b43bc95d49598cf62a3c8fa8691103626248478365219a204eb4b852713090c760dc867b01d613d4279831d102614ec0f7923b14f2209c799923e902719ec348881b03de52f440996971719204e7b1923a863b19ec348881b2206563c4ac80ea83732e1418e8c7f132219ec34888250efe206c349910326020ad40da8011244a185401e9402802319ec348881b22060ad4980803710321d7cafb87fd0c0216246ee908f037258ac8fa88132d06149c00849918cf64fac4b1431d970a19ec07586911036440c18e93c126f2264429691f50bc2466a18ec67b0d22206c18e89270a3e14fc8fa86030322261a18ed10312ce0ad4b4b84ef01fe0c740ee896098ff19ec3488c059672206a5c2c67b1709256627989270a3e14fc9fc91f4924f19ec13440eb81d6249c4ad818915ad249e0758c0512da24dc33d868f10321d7c40d910305fe13fa492cc1b254e28aa375d103254d03ae07589270d2a206c8819697129e1bac4ab95f312a214fc1c385d3274647cc4ac46eb8dd624924f8d1f9251a1bac37089e4924f041495146eb83824e9227fc67b05661bac0ff94ac848f5a5c4f840eb81d6091c27f867b0d1e206c88182b501fe249ca4890ed1a1d249e88182b3036a0ad407f91c926f25a5c49692ff1255091e27f868d05d6249c33d868f1036440c15a85d316721b9412391c91ab9249e33d868f1036440c3068c7f007a249a63fcd7d056913fe63f867b0d1e20843fb868d05d6174c27f81171ec21b94b4f81e110de25c227fc5d309fe43c4123897089ff19ec347881b2206)) (q (ReplayFast.packedGroup 6 0x3c3e7878f6118392f5654c860b17a93d8eb4e83012a3d3d861b3836b17ed3c3e1b4836b17b53aae304929896e7062c0c48b729d5326b40c8896e9d471a648584bdf8a4e14b45ef496792ca15144b3496ba1e225aa74aceab077641424d7c4ed135d3a4ea5186909d1b18342d848b9810201ec72088b8848b19fc0f08244970b1a8c34c86a1015258e45c2484f909e480a63dc3bb1f9525b663d896c975b2eb474683c707924062746ce9307863a325d6cbad1d293a0e0b5961492b313a44ac8e829d4315742ad90da9a5b34b49504e578d02078472b4e9d95962942610ce9d18420eec1e2904e9d3b412475283bf208d395e1f28244800b38dc95083bb1dde589c0024e51a52e3dbc1dd8f7299fb394472b4cdd99ba33f47b64e479c8a07fc7234e99aa2e2a7c275894a9d074dec4cd4e7f817a094273ec023072939e673c893909de24c273cc4f509e2290a738d48f015245bc89b940e9c9b342c3864e118c1a164c2d84d5d94062844af08a129a5b210c1008b8098433a9c1db8ea895f72bec6104d1993e22002688c53f086d32be29d90c6930b4bac4c24c7f9cf60ee473c4c7b98f639f41e38ff098f70f241e18e78984340ec8228ea0917f22fc9458e7304063ee245fcfdd117e3eaa5f6ce731fa60efc7e64bd7a57e08041e28fc697a301341ca4bbf84ba017a5d6d01b2049107620e94ae92db39fc7f983c51ffd031e063915c909f213c101896c909f40044279014971b2e3473e83bd1cf52e361e083c91fed2dc65b88e7e80bf033c10182992552017a5c2c43924a12dc67f983bb1ff12d367368e71076e39aa449c893259d065e0668196968f1e843a283b70f1527c669689f125723a7a57dcafb1d3e0ef474d4afb87824ba2579c61309092b5e07080709597287c1f28a38930b261481a4ab1841e47924f8d293076e3a624c4c0bf23b9261675083bb20751da60a6876892b34cdc27a8f80929f381c8704943ad2e2f42473c533150d1f7e2998527168d17d63f487fd241e532c2fa47a38a62149c60346e787ea54ba044c20522f50046008808915ae2cbc27fc31b09671f7c40d44178aaa35a425186e6811302242598011082e1e8c8fe41eb86ca07aa20bc0890966004420b8e0f267213fa294c441195d105e20b860d011219cc346803d05ce14a48a7847f067e22f405583f10acf178489045298022022420b867309661a3417385290ace13fc3018adb102713a4af945678bc2105a294c03d09fe180c576914f067e2bec8ea814d1a3112ce0088417011207bc87680ff104e468c85e85ff09664ce220bc4170d3602240088529164a0c6c40d87e924024b9a294c0110112105c29485670f47453c98245678022022420b91fd0a5343b42b392c2882f004420b84ff0c022bfc9db8b2489ff4dec96b8b06882f00440448e0f00b20b5e98590bc81130b5c20b80890022488c1c3852d219a12d62938b088833239c97f8e29021e044470342d7882e1a6c008868d083212d4294964b05ad12d6296928d0a4e204c58444198d3627c220bc419082e004425a8afd0d1a42fcaf944b58022105c0c88e231599106620b80110d1a10642658601100e0b5a20cc41700221a5440d87e50c0249fa20bc08903de0224008841708322c54a2a836525b5106627784190c0233ac571441781121a5440d910313090226008922f096a004404487a309fe180c008923f0cf2174c5804089802212d43d1894301122bc427790a715b5022685b8603105a48fc85e87a70c96429c84f836501122c241f28417210d0226301882d0f4e13bc0448ade928703fc85e860315e213bc2f08ada924b03fc85347a3802247e43018acb03222bc225ac011245e12d227fcaed09ca2bc2265d44d15fd12d60088059096a47e493f9455100e42f425b89e0896b004402c841992b20f2e24d8d1121790166300860315e500de0868a9c802300449808037037619ec918805901d7043451540598cf648c407f90ed00b100de008867b006e48c407f8059021a03aa123c53126310166008867b0d22206c88182b3036a48c407f8059048e4b9497f93792631091e008803700b219ec348881d246203fc40d87a322060acc0da824723ea17a497f83ca848f29cc5b88e230a5a2d6c97f8b4f237a56c40438b670a6e2be484b836508322cfa02cc67b0d22206c8818037002248c407f8059048e4de48768c1a848f19ec91880ff0d22206c881849926f203ae8768a9c80b3004401b867b246203fc348881b2206016407593792576306a075c4991566388c95d8a9c80b3004401b8059151e091a02cc01116f2004401b849914e500de1108011096a166c02c867b0d2220943bf88190ebe206c3499103260248c401b82ff20f60c9c27f8c7a80b303ac0088059096a255c33d84ca896b004402c867b0d2248c440d9103096a0434492479781fe4aea265d3eb16b5016633d80590d2220643af881b22060044265879726f2174c5158c2128ca30a23cbc67b0d22206c88193791249132e63f801100b2091c33d869110361a4c01e9301036a20943bf85ff2805091e33d86911036440c12383cba6f24e5a123c67b0d22206c881849b099647d202cc059002219ec91880ff021a43b45ad405980222dc43468247169e19ec07586911c4648c44108b5b01fe1e5c853909f167e0d94277846907960b9c02c81448d83) (q (ReplayFast.packedGroup 6 0x1a341768a8903320bf488092dd027642e430d90f0827721444b3810502760174b4f48c9807a198c306838d1ec201fc4ac45e98dda239c18d881b128216442c98943143a25242f48a6b0e9e2a244ea474f89361d3a2f4c8c90bd129ae331895893ab27542f4869b17bd275629985e892930c6c40d947126f646f4539969714d5250637689430bc2287430688e70d1a16c41c6837d1292486c156952f1192049c176876b1281252634f89d5024e53524a1c9432b3a3c1434688e705da1bb43b5c03d0c2a3b5403d8d8101562f640e889490ed52f6601e832f033205f463a9257049d1dae33981d100921daa4a4c2a71b45250e4a18f050d1a25242f094a49293504482791f89287183433988e7217e17844a189492081250e5ec8695128647e285fc2fb20f52f6634d8bd8a09f50448798bd8a083410433b867924564f9461250418d22250c91f4bd9a7c62f626edcfa7206639b2558c61b0b162ac2473c5e10663239c152833092b304ac4a743318dda25641988f051bb62c9c28f86a3109a262c095894f213e3e6607f90bc929f0e341be894e9cbb471c85b90cd06a641026edc95914b31bb450ec12714c5256619886ed0d1a252478289592949239e47386ed1e0a2c9c35586b906821b4459386b913370b3c19e498b94b252f2473c8e70d1a1bb4198898b28224eb4a52840d05ba466417e830c93171bb41988949024e256672e899b26f625645d3433b81520cb4055433193160a94782898b055201c43068a1d0ce6376c4a0851f01560cc4782898b0dda28743688ddb1f320cea6edc6d10c1a19cc19683332c824df405486bb0a3e25064a08677209d25066ed93cf128128764c582a513163c1408b8f291af24b524a0ca1d12814146a5f8e109317174c4c54a89a1c22be24c5c6ed13162a243688f0506823e6635c8b269e0b049c3764a898dda0b744c58a890d721bb4593c49b20c62a36b198f8895131b4419e82cf0dd92506ad68940943b181430594911439298e8768a5f9dbe3e224c5c8e70dda049cace821d0c1a262a4ead12320a1262e36890151e0a343c95148a385ba3e62376c6ed0ba6262ca5b88a323fa2bb45278b029147004445186ed11cf567476c48a38ba61bb44c594b7114644344ea88e691471bb400886d10c1a174cace81f913162f649bd9015145e2f7455088a31849277e0f08c2493171bb459391fd131613a42f093e513232b6c3018ae693171bb459391fd27c5254e08687c0914707840dd80871df51bb62f086ec906b037c12b46ed8bda004417c91630ba61b441528835067a0bf437688a309de2b6c5728ae713164fd2451caf114c6264458c46ed8cf61bb43484835906a00442f68eaf074e0a948909601117d20d64a985d311461a4440d8a5f09de277c41a4a5f94065a5c50749df802217b499182fd237d254e8b189e5143219ec348881b2d2e290241ac9df2d2e27aa2f6d163106a174c2f68a5f12a6275433c867b245e42fa52fc5ed14be1a5440d967f0ba6458c5448a630a66376a52fca5f1069298e33c867b162d297e34a9105292117b62f68a7922c613bca5e4a5989de29e22f6c83514f21a5440d9103292220643af85d322c652f452f8a8d14b219e42f64a5f8c0611a4531867b246203fc85b8aa90fc252624ead1d72921254e4a984ef1e2e47d452b495394be254c5444835a2c6174c4519221247e174c45186911036458c8b4883525a6275241ac83523d145a6aac89cea2c7174c87680ff294648c28aec1bb2361453e30a8256a1c309bc82050bfa3ea2c5c2778ae497bf2f7c3f24183a4b2060a858c26b2649425e0bd80c097eb14cc5fa49af89ca26ba843c68b0cde0b3c054507d9ec20e8c058821e8353278c51b8a3b0352273283dc6cf1d4541466b895992be9405604a95272029413ea4c91f89337266c5d284ed1301252653c84e917b125064a08948a097467c74550498da63a8a25dc4e909753f5e303860913913eee33b831b247e206c4e894570c0e27224e8c9d10c16286a7d8d5a11f753a267eb8fb104023a22559d59d04392abe5598601155d411631982328bd317a48fc5043a35258ea81dc9a307ca263281aca1f010e275a819cfa71cf607fc7474c6197ee30ec1f28c608eef1ddc9674b5196a22e0c1f28b6892ab07844aa4d51834a3542049c04701252c068fc8b01247d0a7e30880b1053e09e48a982530856191a812c5330a4e2f9a23ac1bd27ad0a7614e84750b05406e627819116f54066293853114454056794929b0c8d40060a682129fff02f40a849bf8a5a26fa7fcc52d18ad3fde2988c269fe702b40354ff18a662fea7b7cf6f2c0e458a69acf0f1a693f768dd8c649fa703b4013483ba79a011441d808f085e02cc9de4fcd9f9a19e49834fcd9bb61a3c4a1d2950a62250c40d4629805e18a27c2c08f01b63ee2549ca931f093f2e32493d6918714c44614fc7907610ba580c6790cf62c026e3c6070d390bfe17f83011b8d3f06303860915113ee6a9385509f57513c30d95b710793e165fc860b15793e06303860914d53dce29689ac9d4f2f2c5ca83e5175d3a9626f83e09d2b3a947538e949d4b411c75283c120953a9e1e383b91d4d3dbea4795f920664d9a5bacc271846186c61544cba3ea132a17fcb7505fe2c725ead6692cce4dd2543cbd50c0e18245434f6d889a0e727b0d68d049d) (ReplayFast.packedGroup 6 0x332e0868c1e86830d041294cab8382293264dcaf91829324e0868c2697df14b45214be1821a28b25efc10d153d03f629c80fc97b314b42988a96969f070c0e089229697394467e4b4584de3b8a597cab50316252a1a0c6a90d6e0d0258ecccb0726133258cc58719252bd67e18fc5077e2d32557c1b11ec12a4e29f8fc71a21299e293892e94b359ec6554a5380fe01ec12949d581c210e24d7c36b06d22d1248ec0bb017a18c23cac20d1d211da64d794b08beb11d46cb452f8cb64e3a279c7951c0911d601293928743073c16b42698c1211d20d4c14d1c6103ae0758010823b0dfc08e40eb83520e84075860104d214fc279852f0cf62c742968a588a5f13cc13481a901d618048478365074214fc52c90cd262d13ce1d082690cea03ac279861705f241241d0853f0c02296429785271f2914be2c486010a5e1a4225cc6190be909a607594e7035228bc07582690c024b5cb2589e084d319ec30091f5246212e484740eb874203ac29f948d04d103ae0d48b2f0cf64c0491881c101d513ce0d484f328864c02279c49914cd047617c86d3211604720d4c31b10361fa43b492cf036a18040d482f90742185c3fe88210da20a941d38eaf123a4034106808d0c323724a2f83e3085613cc62c8665237113ce18d881b09e60be434c86390cae146c0108ed8923b0be430b82a508fe27523b4c91d074206a418d881b0d261da498081b513b30e9c4c5c20d2c611da636882f91632388c5818407238a1da4587491d83520e8423f945f0c323d6c84247818f02326a0d4c1a9123a166ca8787df26f618045308aaf15520c2c9cc491d83520c6c40d91031032543c48e962b0fca4bbc7cd852d152d24762cd8a6126f23e6ca7741a98742247430c83f30636206c349859b0352578c0a6885314c106a6b2c81a8923b0e842acc93d21690fce23f8559123a14f43078a1b26420adc1f990da896b14b425a47df8a4e14b4551410ba59a042a279d45d0fc912ee1b584ba87430e840cc81b5285218049808af48797181c0cc81b513150e860cc81b52ad906661d086ed03322fe416b86ed03320e8427f8b4a87430f2c1d087df0dda0664a37937b09e51f7e0cc86ed21da209c07f8a5287430e841e581990dda180c3ef819118991f7e8768c6301fe48ca1e5c1990dda42641e581990dda180c60d93b718c50f2e9bd89d887430b5c376819916f2180caf08b7c86df00f417d432f865e565a0ccc7df07420664b2592210795066630087df06de0b5c0cc47df8fbe0e841b7918b0a762964293882717d1296654494f721791f7e1d0836f05ae0c6c40d91030d2629649bd831b10361a4c88187dd0fbd296630087dd169d1f7e3ef948924650e8652c83a0837b06f411b4a8b810e481a1b7c5330c0e592c54490bd06ca03fc84f860715120dbc9bd8a2e87970f2c544d23f0c920c5a543c0ff029a059a539c4672bc929ae6c08da307c1294e8d090bc837314dc0dc489b8d9e226a2acc6d30ab1286e3688f64893f127c67a49d18c0a451a136c26d1a6125c606a96e892cf0a947924795877637d2265c4cb23f1167627493e283b7076c3ca42d785ae259c376897128da292c5108a530b3a10841e5945492e31bb4279964b0842462a279d46d17f2314421086e123ea13cc4a48b248a5f423c40d881906ca56ea16bca1b12ce25c42978a210c0e0b5a297c52f13a225c216bc53305ad25c650d896707430e842ced22b144228bc2ce8a52874325c45ee8c01021a162430083a09437259c3768bf908424ad416b89d9a7ca307a4b3c9d90636206c349852f0dda0e9c1068967143629642038a890c0e29ca52cca5914d5286e50d84070636206c3499103056a0bdc082925c92cf27644b38a8715134decb259220950f259c29783a7041a0c6c40d86930c0e29ac2038a73acb24f1c50b4a6b8636206c881937914d5259e2978eaf1b020e9c10682a513b20c6c40d86930dda51bc9bd926314e6101c4b393c717c1259e3018967148e0b747454a73a1ce423471194628aaf14ec24e855721c23dbc5444a6bacb2285252cc6072c9644349bd49d993b214ba50dd2252465276644a83a7054a1844369932305fa09e4842861921ee191a4ead45f0c3240324e8c2f90c220a941d38eaf063e498c6c08e4d0e752726b1f94250fc1259e3019631164114be376852f12ce2a4c24c964b13b1262e7e5923e92cf14bc376896692e3181cb254967aa1e41fc4e48a8f2c9514be376852f157a292c0dd8a93256a3c9a4a4c127136d239e94d96108a5f1bb44a4852f0636206c881867711ce48fc94191a10376521a473d49111cd14be376852f0636206c8818677213248fc54381bb26e525265458a8f2bc114be50d8a270a5e3eea4a1c36f06d22e92268d12302861342399c1c10e652506140832091cf3f5c4e848c98da615f245cd2ad1d5649da44dc483109b14d49ae476b93e222e2389c6730d32226c24e90cd0b2e3e8a376c5d3027517a633c8ee8865f011483e413b8d1a239c19785e917fa04ec4a185e10dda049c593884d0d46147c4ac8e11247e0bb43b5898a8bd3239c197813b12861784376849b024e2c9c42686a30a3e256426680ff217a180c85c432f94b2250a0cccb4f03222fba09dc94311ce1bb450e812712e21bb44a185e1024e25042c9860d11ce17a401e88c9065e0c6c4118713143a)))) (q (q (ReplayFast.packedGroup 6 0x90a0ebc6cf0c2200f4751414bab3e1aea042c085165231ac185867f0da2075c1c58a4d0c2a19cc17c82210296310434c90492c8231c46298c230a724de45fd92d70ea6180c840875f23be43e436182c12c62151c0ed414b810a2ca40eb838b18d60c2c30a8673029a1ca40a591e118a6308c0da92c5195e3abc89096148297021459481d707164de43ad871b0ea6477c3e5810d0c2a19cc17c832b0442243c0a6848f0a46052c6e2850705e6059c0b78447060e240a1c5cc5d18ce0e2c65586010b12597c8e9438b98ba075c2038c41029a3d743b690df254e293218ac67f06163e720ebc0851652075c629852d157e319c8ff8c6a851b1efc36041d7850e31047078bfb157e021c0a6828d0a76308c6f981d70e2d0a360a68527010a2ca44648c6b0a860c2c4298e1b0ee22e7461142878a6a1554464421b8c161ed20ebd0df171502160428bfb03ae2afc3058ff10eae075c5c58abe83af075c16e91aa83af02147f88bfb1372041415a87530eb6477c38d814b028e053462094e50316314a0a5cdd5171905262938f26810b119452686b90d6e319c22e8abf041e181410d831503ae08d40dd949122020a1c14693890eb21d4c2c4858d028e05340a4814b07fe1fec8ef8c5d188208dc2fc85e107ea2744041808502be0f8caa9843708da36b41c5924b1e991196633845d157e086c18a8a4d0da2119410781bb22024e242c4814d18ba310434c8f2488cb117455f821b18ce314c5c986d106722934142823488bb086c991432b8a5a149c629904918810c566338619062a2afc11e945f08fe2e4c62943158c0a083c18a81bb14990c56793938905660584232421b86260c540eb8c671226183c86a8bed157e083c10d8a1b26420cb41958d831b0a35d429c8c4122963e1a10dcc67157e083c63589132a4e555c66d845d056e086c29c853d1882452c62985451f152fb618a89130626435417e910b074e517c06081b519b611748f0821b828e05348fd8c4083af319c489820d04360bf418a831303ae0bc486a876d0ede517c86f87fb0c320ad4a7480ff2cbe4adc62e421b8d16183c368926304360a8413d932108fe314c5c983392a5208f435286b31ee92e4e16e818b1371086e991821a971b059c0439323157d2e2ea488a4c970b150c2238cd2920700d44814b478ce616c4350866e95cf465c4ee4adf876a16c4822859124c92b6e2f085d321ce29e491e4ad5833206d45c48b8b17262e44276848f0b1625cc652812715b5281e0868b0491bf302c5f38367175d1c46101871091270434970473f8e7e28b481a91788e7f2fb445f903303762e341de8bdf03fe3d5a36fc0130036235446f811b021a337236dc1a32b71144e28995e88c57115479e4503802e586a1a6d431127107d6a418176833f53c44e04177949206ec55d40e7a4322af2006c019003e00945c2850303ea1c3407380a90f1e06cc18c9137131231d43879645033e11d4892800d0502349a006c2210e1e22cc0bb85af0e7e1d141a6800d12cd039e38686a50d32198c32d869f0032008c01283e321a63c3461f8b472ba2190c31980e71166174436d85b5067a2b520fac6990d3e1a8493181f9227249040fa870f0b661b6c054873b27de02ec13f807707c655348c088b30c8e30fc23f80570ac609b443645038c5600645c286990046009450388010bb207e43868deb15c627745738aeb15ca180430d867d116618d4955873b223207fc37b86df1126140c56f4deb80322e1401281f90e1a37ac5de8a0d29ce2f126f5c1e1141e284c30d830b1bd655c436d4b85a24201b405980e1226e2e12503c6990bbe2ebc0a691628c5700643159163029a18ac34c8adf1762281c8f185d31755458e331869f2c2a426403691478ba6549a88fc67f0582547487c489983c22264a4851018c0a48a2870d0e1047943de1858cbc88af0a2c11ac1bb046a115ca484bed97da59341e483bd1cd93fce0098ff2a1e7180ca0e50f18eba1dcc3ee4837906e2d02873c691063619e45e450e1a6460b9a0e5c1cb0392009a867c30b14c9432e7748938a17f19f4a6250b9819a019284cc5e10c1a42342d891231ae2191a846c8ef1342191a5e3cbc7179e186c5e5508984ba07fc97a507f8cde16a49a246a981da0d546cb42a38d520a8a538c9c52d3606ec538507d87ba569a5b7c13121e2062c5b7504fa8922a62820c04f0092565a797c1c11e5d403631685d0810301ec04084349faf16d49964fcb98822c440f08a389d6f134c2e446bf8d7e3ada7e3c52521953c8e79192a6897311fc367853d0c1e12e43234f258ce63c927e2c20f129518f601e863d04ad069626a84dd03493f0e21e840310613ef695d8da29f7718447b24fa3a3ee580a73ec0151cf93dbe298892c9ecb0fec41a80709e6b01c407085829a0702c46814f258c264222782d2a1111e0efc71b4e9b80a6015c74d413ba5fe04ea77ac05504c53b8e035930f1f793b664ff8a55149a275c88f8a50906f2a0c145883684c7067c1318832911f223c77a8f349d5718549a4832e9ca3185400b81cb011a3b5a718c6150b2607242d844a18cd24e042504dc9834a2aba698c6990a723bca66ac60d2bf633540fb48398a62149c2998c1d1876433c5fb47b99296263408b87c3012a20e20d4c10d03521ee48874ab18c0a2ac267ec4190dd933d61bd838b2a5d) (q (ReplayFast.packedGroup 6 0x1eb43ec846b080210242078fe51fc2153492d41a38056090c36b82fe81f33fb402b824301c63f9c0d1882f0f5a1ea40d587d70c4a03e20d5c24323660c120d1c07301c63f9c1218970801f05e47f180571fd6090c0718fe701b63f640078fe500f2068c7f6826112e1068e7f2834b01b63f6406c8e7500ae038c7f38feb048618640d581a31fc106ae22080311f86100c93687ad0f56142c10287872676096c1b987771f69068e7f2834b02de036c7ec805701c63f9c22082430186068c7ea93110621068e0248fe501b603640718fe7034606ac120932a835739d474586291f49068e1a580e31fce1104121928e801f036c7ec80e31fce110412180c3001e1bcc37e91670f66068c235861d068610042878fec801f038c7f384410486030c00784708347090c0718fe708820e72007c05701c63f9c22082430f5a1ea48d981a326a2003a0d1c0db1fb202cc130825b1fda3f540d183f9004a56e20d1c0db1fb2096c7ea82611fda036473a80e303563f9a0bcc0e31fce3fac220824702f23f941ac81a31e12036406d8e751fb2098412d83071fda3f543d6850f0dae06ae04584231a8e3f8474581aa83473fac0718fe70882068c38287b3060d068e7f5824702f23f941ac80ad06f639d406f8fd904c2096c7f68fd50a1e100486992f902c614e47d28f491dd6068c90f437b82f23f9405280e31fce110412180c306f61bcc37e87d70f66557a1bdc02b04860bfa0bcc0e31fce1104121837b0f5a1eac36b933b02f23f6406d80df1e1239d401582ffa36a3fa20bcc0e31fce097c1308fdf1fda0bfc1f484fd0a0205e47c1437b8486038c7f380c308d6102478480db24d23f62123c0e31fce3fac22082471e1203641838e7501c63f9c12180c306560d3e09c8fe88657014c3d687a90dae003c0018060860f090c0718fe7018611c217fc7391fc1091e7f5816f00e6038c7f384410486030c17f879907b61ea427e846b0802102412342ff8486038c0298e7507ae15ec45d424381c63f9c0598d5f1ac20ed47f483c3077a3f847f1835105fe090c26b85c885ff038c7f38fe9077a0bce26d8fe285233d2412ac0f51fc9090e0718fe71fd20f0c7f083c91cea010c1de8fe306a202b4a97857101be15ec121830d05fe3f7a123d0a91fc9090e05780b1015a54bc19041a58e723f8a07ac15b1f0603bc96440e381c618cc7f640e39fd206947f080e31fb209840708e7500a60374784802b00e6030c1e391b50de603d47f5844f02de1e6207ac0e101ba3c240d28fe11cea00ac1e391b501ea076e0ad8f8281eb1bcc0718fd901c239d402980dd1e1201cc0ed932f1fbe03d48c241db8186038c07080dd1e1206947f081db016602b46af8d61089a11247f18fe506b2491423e81631bca43147a484d30b7e546c6cb41db8df61d4437a87010dae3f641308e7500a63a2c7d2816325f208b47a4840b02b60a447f28f83030a03bc927926f089e3faa0d2c0e31fb209840708e7500a60374784802b00e6030c6af8d6103b63f8c2268fe9078246d437986fb22ce4cbc3cc87511fbe05bc0b58feb1f0606947d2822d030a3a2c14841a581ea038405682431aca1a2c16a81a52221090e07a80ad09ba13541ce83431b2d08e60b18f4883b7136c0708e751fd2038c7ec826100a60374784807301863fac2b5844f02de0f6c0ad84fd274e3e0a0ebc7a9249106ce0dd8fae83375044a2e81db239a1a6428f81b329d6075c0cd41db848e076c2e9929e83b7517434c94110a3e06cca75819b11860e64368861b11c642120ebd693239506ce0d9824303ae4a7c8e5828b0376076c8e6858726b60d3c3f8875d04a9076e0eb929f0472206c0ed4239a396090c0dd828b0d361d04881823904ab058c15c41dba7ea076a121c1d70abe0be48e58bd9253e52443ac875d0fda20949ad93f5239a076e2ef819a83af075c2af82f911862f640ed91cd0baa066c55381bb2395076e5ec8ec9048d075e96c81b3807a2f620b9c10d020a25d2094c105125903a65b7896a819302a48169171015500ce35186990802185411080e924c600cc0e4823b0b5e090463a95b90b0210e494883e321a623bc61f91af0e8a585439d87071166113401a816b019100ce074926323aa344c35286990cce198c32d8665080218541108b4707020dec4ad96150e161c3402a812904ae1c1c0d9803308364ebc40687a1116605cc8584129a4c61c3402a807f0d321004094808b085208fc054878f0f421cec21e80d704ba508c459926519b61e2c436834b0a9605cc6ca40e98cc64e0c35286990c2a075c12a90eb06ea04a46b880e883af1a9435186150b5e075c30a81db0116088417983070ace090a183c6a30b5e10bc18392470c8d0c1e140950c85e7491c8aa88ef01525854387873b0f1e18cc0b580d31166463c2f984491dea1c320edc6150cc64e0c2d780bd015e02ec35195a51a4e076c121d6150daa1c3a0edc0af2d75075e12986430871021604281d703b6314a042cabf010a2dfc526845718cd076e042819116fd075e0eb808516fe0c0463541d783ae076c611861904861d4cac74243a102477c1798147029a310499485430d8e31aa0edd3790ea6477c1798147029a539462041d798d6075c30886cf0c8e11fc5fd8ff1010a2dfc878869d0c06319a0ebc11f010a2dfc635828524a61dec0eb8c410d26) (ReplayFast.packedGroup 6 0x11fc852804d026d001e0038f09005603b47f4800f0aca038c079840108123f948548d23088215547f540f381c63fa41e48ee10dfa1ecc062800f0aca11ac220843d1fd63f9493781da800f3fa40718003227a0e8c76d842308023f9c7f2843d01ea39d406883c901e61eb43d586d72676587c03080651f4a001c923824107d61ce442740f5809a000c1e8806c81e73b6c7f3800307463fa4007856501a20f24200842304aa11aa007c0f5001e000c079841f074503ce08d8e75001e0f7c079411b9e12046c7f080f3001e0f4c7f18345076a038c77086f322ce18cc7b68fec834703b43cf40f59fca046c7f0800f01e60ed41e983df1fd23f8c73a80312bae49cc37e91b4801f3f9c7f485710006048c7f380d5034a3fac0d18fe11fd203cc1da80e31cea06ac7848ee10dfa05fc3d980f51fca10f400741ab81aa038c001807b227a0e8c20084231fca01e421e846b0f5a1eac36b933b236a587c0038fa507d6491c12092031fb2336c0eb8fde834b3f9c7f4856901e60ed400181231cea20bc0b780d501c61eb43d7832b0dae1c8c77080652c3e065c78482891f4a491c7ec41a39fd23f9c0718003034a3fac2b48441024639d4b3886fd0f66068c41841a586ca03cc001812328c1068e0018401081e0e8c78440f9a2ee0ad2079c0ff01e621f47f4819301f210340018817227a3e941188f0881f3046c7f08fe901f239d41e380f310fa5294071822102421e7c2088f088327066c85e41798bce190c0bc41699dc21e7c784411b81e603b46c840f980062242079c0f91fd203cc7f3800302360f0c1e48fe11cea1314263813d1dc5046e7f480f31fce046c7f184ab01c6136c7f5856909ee1f1cb6d411b9fd203cc7f385711fd203cc7f383bd01f212ac071897909ee04f43e487911ce903e607980f91fc633ac1da8fe91fce12ac071800307463c2408d8fe107ba39d43c887c90ae213da08dccdf006a103c52c40f999d60ed47f384ab01c6000c1eb83cf1cea3f8486680312ce242a41d186f51fca39043c2816881e7000c07980f91fc2046c7f28347032618fca968feb1fc612ac0718fe90772112a0c9c0f902363f941da8fe1068e12ac0718d39198a3c2401a840b06e21e0c3c491670dfa575c7708fe307aa39d208dcfe901e6000c228848b01f24334aad90a9099233147848fe3076a3f8407183df0c6639d47f68ee1089a1bcc8b3927a81f30f640798003079a3f8c7f4804d01c6534c68191911fca347c78480f900da39d2079c0031abe358420080f3093e046c7f1845325b610a41bf804d098a109c1c38f09218a121401e8cb900da3e940718e750c863f647458183845a060a0b4c34706e1046e96d8fe901c610a420d8f091fca03ec09e819281f739d407cc3c1069611149478ee081e714fc3568d5f1ac218e2078c117022603cc26440e5a3ce17d2071c34f1cea000c7f4813502463d22007c40908d5000e0728f0901b239d4001813102663d2402290d08007039478480d91cea036c7ec80031fd6038c7f3824301e23f5400782411d1642e40b486fc81e3014c03b825b12e1003e00780b1035e0862072c1631e920394057815b05fd03960728f8301e2056c78440f18006003c07293291f0605647a480f10f3d039600780af01f5030e0b182468007038c7f380c31fc2000c0728e752ce21bcc8b38cdf05e5039617980c31fc2036478480e31fce103c66f81a30f19000e09880c31fc2003c0718fe709b63f8c21f80f71a2e3fa416a93131fbe000c78440c381c63f9c0618443087e06947f640c39fd2030c07c8e750272039207cc0d91e12003c330866d05aa03dc26d9511027a08e2072c0c3001e090c0718fe71cea15c416a80f709b635947f1804d0f221f2427b84ab0235030e7ef80031e12056c6bc8f828007090c0718fe70186036406d8e751fb20c940b68fe901ca000c0eb40e58ae204e467f91b4801f038c7f3800f03563c2407c8fe101ca357c6b08443087e10f47f68fe31fca134c26c8423245903967f480e51cea04e40718fe70ae2348c07c8fe101ca39d400780ad1abe3584016802f1e923e9426e84d50d51075e029932f03ad03e67f480e51cea06ac7848139001e136c07c4255887a3f920d5c0e51cea00ac7f4800f0486038c7f38571236a1bf43d9815b1f060a447f08255080210240d542558486038c7f380c3015e058c2358f49087a0952148c0e51cea3fa40158243236a1bf43d980e31fce15c400780af1f86058c148424781ea3d22072cfe9001e090c0718fe7018602bc06c8f090ae2091c7f0840f02c6056c7a48f8301ea03947f284fd087a1e041f44247848e3f8c00780b31abe35841a883d11d6d091e06c8f091fd2003c0718fe7048e3f84182840108123f941a9851303b50c160718fe71fd2003c67287ab03474cec06c8f0902c63d2405781a302b613f417fc0e51f05091e06c8f0901c63f9c20796d719c906aeb028fe4834702bc0b19059052105e62d78e8a81f3036473a8fe30486030c01880610de6038c7f3916719bd003e0718fe71fd6003c2b48fe8801f3fac0bc8fe3001e3c24039805701c63f9c121897101f2038c7f384410486068c73a80df1fb2096c7ea83070f5a1eac8d987010356575c7f241ab81c63f9c0d592f90db63e920d5c401081e143c1a98fe0834705bc0718fe70882090c06180b30346))) (q (ReplayFast.packedGroup 6 0x528476c8e89217e54da01fc5df0bc2037c286806d227e00fa090c2430c1a1b3c00e801f0ba6177c2ad81cd202a17842ae86471f72555c131854f00e201b4376803f824e048401f911716623bb2131c6cf039a583c2ef801d003e090c2e981cd04c61bb42f0827b29720bfa13dc2430dda1b3c30686470ab618c413f85df202a178413d8ca9111a1cfa13dc60d15bd098e2ad8243003a007c2e986cf039a18342ef90150bc215740da85af258636c48929349069e445c1d98f04839b007400f824329a2183433986cf0c66156c24485750c860dcc17d857681ab4e9c795401f8ab615743068dfd003e174c7dc401f8ab615746fe803d0486183433986cf0182454c183827b0aea191a00ec0b5048653442a1860d0ce6007403f80130036007c03d80ad0bbe178403680d5007a3c44064831f0aee0e442e986df218642d411988c681ab090ca6885df0bc203548f78013003a174c0e686ed1226248446a8919065622c206ac0ad00fe259c03d8013003a073419888f311aa246443b915d111102d606a80b9016a02b4009801d0c32090c30686730d9e177c1b086470ba615d41318307039a1bb21b0c5d30bbe004c00e824304c61bb492680112b16561c01e807b0036007403e8a1d1d563caa131c9131242186c48c40d584c60d741b085df0ab615746fe838106f6174c042824329a215941c584db0c32000c2da9039206e1bfc06a8b508717174c121860d0d9e48dc1388a1d19a9035603c80d51e523c542048bff11a2187c0c292f687030d842ef954086ff09c466a437b8c86098a1b0cea104c50d762f0835d0aba156c6fe435d84861bb44d080931d42174c32185af224a554c00882430d1a5344ac3835c84c7186412194d10c1a1b3c323855108ee15d4131837306c20c362ae86730c1a178436786470aa211dc12194d10aea0dcc2e982310dda16bc846837b061a55fc6e68e8105050dee6d885750c560ca418992c3102e35921b9c60d0c8e19cc33187cf015242640c0902d060e4a6a1b0c6190c1a1b3c2ef864704c615d41218231204a52541b08371836a3c9a1b0c60d0d9e186432385d304c615d411885510486177c04a81f3010a09f430d8bff188a2944561814d010e06ec772427d94aa31245639537029a3eca131c6190c1a1b3c2ef85d304c6004404282e70c8e15d423b85510bc2090c3398bc70aba3734183836f04fa025430c80030b6a403c78a8361206a153c0ff89ec86df0d0c8928d3c86c3261478a81792069098e30c860d0d9e191c2ba84770aa2090c33982630aba0c1e01e814b2276454a131c6190c1a1b3c323857508ee154412194d10ce6098c13e8307024e47da13ec27d06de052a183c09505f61aec816814a84c7186430685510d9e191c23b8306849728a4a488a9a848722f423f853d0c1a19cc367824b0ba6098c83d86bb0a5e1994331866700662d1c13a824284c722f42e9847f0d9e14f401e82430c1a098c120845b011e0064426934084c71b3c23f88bd0c1a21341f8424b849616bc68e424b86c214f4125826286c314f430686730d9e1aec019826286bb39044f88a791e664dec5cb435988ee0d821a7c5e105fe2e9c56d434580aa4bda1a1cd3d214a0d742d8432b8c3619f43018301223902de05b80b90c610c1e2ae80c0852314ec119829085ff0bfc5084291972a2a0c0438ba30c1a0a446b743058a66086a17fc83717290bce9068bae85ab3afc2238eb8856f58344c64291802a008c6d88ecc85131a2cac4426388fe183c2d785d329ea011c7c2425bac46270c0e189e684ab510c52581bb1579091e0fa8d36822b2d3c08a42438c1e10d415b824181b6566211cc7c322f908c6339911a83b74f3404793d51525075e0f08002835f56048b092a4835719a42d584ce834b14f49e14137834a04dc60741a5944a07040cd93d91825068e1af8f64826f177c09b417fa7564ecc9bb89150c36188c0b5828f04c504de60a811b15fa19ec34888210fee066c60b937b182604dc6088b331449046e08d8b55182630540cd8c1726f6438c2f581698602421208dcc15182e046c18d41378ba646da08dc81b0d26440c08d8a9705660ad40da83a7041a0bc417e823d05ba50e208dc22102362894a4887590fda17642ef94671821046e60a8499181e174c60886790d22206c8819491144904564a381bb126503ee29e819881eb396c7bd82031ef903ce4eb8a5103ea55e2071c03d229d030e51789df160d020e2319556801f014c8a091b4800735e47c1800302b23d22003c4fd2139000e003800f00064b0c07680071fc23fa408a8e75078e020a001c0071fc23fa4007856501c61be43e492c3022a39d41e384fb000e003c0018fe32586136c0769349117a0662041c0e302d1000e0078003000e4b0a001c00303463c22001c003001e001c0418d1c80073fa4071800307463c240618fe5022a03ea061c00307463c247f480071fc20ee407181151cea3b8437991672bb63fac0bf80c281df03bc9a4400781e63f9c0038fe31fd2448c73a83c101e63f9c8918e751db63c2402680e31dc21be43e480f509564b4207acfe9001e159407184f681e7001c7f18fe901c6000c1de80f50f5a1b5c0798fe502363c2477081231ce9046e21183a281eb001c7f184a91fd103ce7f483bd1de1001e0268003000e39d41e8813d00d5001e00780071fce) (q (ReplayFast.packedGroup 6 0x140e48c7522a5001628f86ed0b5e177c6d8881702aa4a845c0800514f235749bd8203046a2a12015c6cf003a15f428f857b0c66090c00f86ed0b5e003c0f985d3024217840158a4f07362b5427483b907823a545ee86bf1d6900ae3258bfd20223e5200fc5df048617842e981f3010a007c01a802b00be2f2c6138367188a123ca8287c10bbe090c2f085d303e6021400f80350056324c02fc60300be302c5168e571609017e301950500be237c1b383e514220914574405f80be3f2c4378e670fe5017e301861b0b160f9487994dd00be200c0af9308805717842ef81f3006a090c01581270c06177ca8287c32179017e1f295a322b243ca015cc451796309c1b3802a807f186c5998841277d00d60f982430bbe2f6c5f3848f0ba6021400f8bff0c36162c50f867d021a00d457b81e11b5100d62ef82430bc22e540f98bdb17ce049c4c684eb1139007e2ef82431806007c0f985df18560d9c2ef81f318563124015c10d0a45007e2ef85e1179d003e00e800f003e190c2bd401f803e17842e98de503e6177c090801d0486183433986cf0c8e15441a18d3d0b5200940118019094a0244064802b024e137c158866e805715f435c8de50192129401584df0cdd00ae9e2802b01a9007e00e801e80570ba41639274801f0074121800f0876494402f86331aaa55a421e906c801f0074007801f8c6615ea007c03f0bbe174c01585e1003a090c7a2864300c2003c80e8ea71d3a007c8cf8fa70b5e361a00fd0232042400c2f98c450a024e9c7c6400f80c23d14015800f0ba6177c00e8243003e419c74e820504063f3c7fd903d225e4d4c16e9053064a2d4200fc06100a6048432180351e8a07cc12185df0056174c042800f026217842b2816f003e41a413080931fea080c43a80a514a1024e029919f201632d418887230dae065c31b83251f9244bc826401f810a15947538e9d040a080c00f80bf17fe311461383670125007e7e88ffd207e44bc9a982dd003e2d4205fc07900a60984052c61b0fb5024e28093a71f3e16bc7bf40618242190c7a2802b03e6174c2ef801d04863b0475c8061159617cc742919f018e376a030cebf188a14049d38e60806b03340698e8e8057007401a8093007e18cc02f80cd0055017e02f8447089e41a202fd067089241ca015c2430dda024c01f80cb0c8600d4029800f0262174c00e8565005602fc7fd9021225e414c0b68325265e1c7c0cb402b84861bb4049803f019600d42b2801d001e04c42d786330c8600ac0188061014a05bc810816d00be40f48298323059e0042065c07300f246a478f40618262117c030826b2045018602981310f32117c3798d8700c102fe2b28243003a003c09886ed0b5e00d4049803f0c66190c01585a902421e2c0f985d30ce602fc8cf912d26a61ef405d91a904f60b24169866f0be2054c71b40bf8062014c7fa8fdb1ffa01e40b782611b6e45ec38f819723520a2c6c68f0a8057014c82b905d202e417c03c844701a605bc1308db70e3e065c8d483251e3a411c817802b22e2117c7f7409384861bb40f9801d0c1a1b3c7a2954d07fa49442bf8093004602f4b1e84f91c6d00d612186ed0b5e174c090801d0c1a1b3c75f8ead02de032c7a2954d07fa494475d863524c2024c8ce8025003202fc0598ec11d0a38f473d924d0556099c01a840f00aa088499240cb8242007475f816f04861bb42d78ead0ba6159475c82d500f203bc321863524c2024c8ce8ebb1d823a1471e8e3f1cf6032c133834481df007409082d51d72090c37685af1d5a3afc30686cf0aca3a3c06980ef1d76191c20182bd08de39ec3d4805504ba0e92077c2430dda04840f980c7a35238f40b1815b1ca603bc730400f83e6174c2ef81210bc20074121859b0aca15ec7a286330c8609f437685af235209fc0078eb91d7a3ab471e8263081613a44c1400f819a031c833906920ca407482b8f1f02de113c13083c7006201cc00740c784c626146c380c7078e4e9c68d8eef1ed5031e03c80cd00a6416c790906f20e200c4205816f170a09848bd87310516031a13fc29104fe13d4790815b274e3e8213fc27f00f2014c17f905b1e4241bc838901f00620d1c205816f170a573405342ff89da54545cc83e517110a4675c8ebd1d5a38f427a84ed08162e2213ec27d05223ae475e8ec11d4e13ac5ba429184fe3a9c02e8e9c84ff04e4832427d933225fc4c681cd12720d9c75c901d040a415c2d78fc884f73c5481b8e9b207a401c807902f088e05bc8a6426392ee25f41f2897283e71b3c00e88ce839b40ec4de41218bc218342e981210a9e26847dc4121807e18cc00e86cf2132197430685d30bc20d0c33484e0807f00742bd401f864a415200ec01d0d9e174c01f8ea10242007c04a830c803f007401f8ea10ba6007c090c60d0d9e1ae42ba833d016b020c323401f8d9e007c04ac6330b05007e1218543016a177c00e801f007e3a8430681f30ba602147dc80950aba156c06081cd0b1604841078a910fa22aaa0e6cbff188a2b0c043814d1df10486a4a858b0bee1ffc40290df0fea1dcc13e82b3056a0bc443781b501fe0bf40ec906315660a0a01fc543016a15742ad801d003e073430686cf0486174c2ef901502420d7401f960f0bc2160c13185af0b5244941d9829084c7090c2ef9495204a0214686837f2b3a) (ReplayFast.packedGroup 6 0x4ba1cecd3d0bbe11d21c8c503009a3f4a1a7c34f022d0e2e038806f0166194a1c0d0310b4e2c7209ac8bf026a0d82162c6810ebe0b1219cc33903ad0dfe9a2914886f71ae4264401b8036581a1b9cb7118fe0f1c1e08fee86e3005400c836787f2146a19ccd2526b20ce20edc53f093e4adc1c38613022243340ed4363968a20ea1b0cb6b1c8e08141018f3886bb3efc74f43599d1627c40c6434f89361a5a0ffd0f506064a140ff911e868f180c2928de92125006e010801b198639f21a2cc8305690d0e64b813a866b12743b38e5c86630cc429d85ee86630c1c16381c11da6265c0e082b30eb61efc3ac87ed06d6544c24a85a10d36193426085d90dc90cae298810d051b070415c839f051a1d6a183c30712f90c7e84d8f270d3a0a140da8773200a093a183c3070242539c16343078bbe0c1a186c1010dd90c1e4bf82c713020c6c33b881b09fe257c368830712f2001409086010b1207048484307ad2e25cc7118f4b266a25d4300893f02420b4e17c803315e504a627884eb026d041e0838128858f0b24163851f0bde3dbc16342c992720b1c1648933126e24ec33b908f06ca3dbc16390cd14cd0b1e1638939059224cc16983cb12550b7e83186ab188d0b4e1638939059224cc1698a89217a0d9407f92fb2d650b4e16482df12650b1e2f282c7031a0b4c49642ff8bca063216fc601126d0b4e164893306d6515449b42c9800a177c49882c905a639e40f7818d1256429c29580ff126e180c85e42d392720b2434a881b22060b4c49c90cb23e20b560da80ff25fe1bb2169c679126a163c9f9805e859324e44968e2312610b1e163802b12550b1e2ef89330bb224d42f2818d0d9210043038103102a1fac29b95b1125d0ac63058bf4855719d4657400b81ba002a034c0692a4e176c037429d866a0a7214fc1d917ad0a4634c8e70811300bc044427f85020a7a13ec53112a509de1da8e98831b09dc4f78f69142609dc4f7824510ba217c13e892911d62774573827f140a04349bc80f90ea6440c0c2818d21021dec87c93bf064e113c13591431e36099a13fc27713de091413e892911d62b9c4ee86cb142614ec98582b50ea615f4840888a84fb09f413bc24526d209fc504824521fe277449491c90ea6477c3ac87ed000a17640908a0d0b0e0a4413b8f2f0b3d09de509827713b10a4600281210c02283a13fc18b125109f60c489ee84ef09142ef8245036a0acc3ac87ed04fa281409085ef0a7e09dc3038a0284fb06d428c8a0f048a1804131427b8bbe073a13bc2450bb238ea131c5df0241091650882451406283c30181990a660dc2122c24504c5099e002812084c72844509831b096627ba122ca13142219dc18d881b1032440c1228121000a28247118a0503e714fc1c393a303e50916508831b103619dc24c89c7054a09145048a0f0c023d2a122c4b9141d00ce34f8032848700bc567908883e70acc32781b50b0a017a0e8cbcf1776388c5d241538242054c4a6800515c2177c2e98ae9294657020a9caeb0242001457085df15d23c6418d8e2310362b748818cfd036a0ae407f92b713224dea090c15302422cec0c4897b0d0a2b8c5e18121167643c442281531a52150c50586c903222ecc2be85d90a6a2ef48008ba88243054c09082b30ea61d7c87f815317862b8c50590f70bb22ef2090c12117860744571830b036a0a9475783a714164484106960105e23a2c3b682e321be47244bd41d1836a0b7c50585d9037629fc1528eaf074e4484825415397862f045539233036a03fc0cc92bb26650486a0d8a7e81df4dfc58d40cd82a6177c2e98b1b1486021434081e126460bf416087610d2603342d79005074d033615285d302a6177c58d808514860784090932319d2174c2ef808516361a0452181e105fa0b043b087fd22061b4417c82b526f20acc0668137036a30cc57983a703a22fc4106858501de315a0e4c5af0b463aba0a9c5d3048619e40f986d1054a225430a85e102a6517c133826305ae122c31381c90b5e16a49f7824509420d8c3a7426783e61a3424090e105ae06d4980826682a7090c3468153226e4382133c2fd15c208d42038cfd161206d490641538c66178433c8153054a098c16b940f036a16bc2a7930113ca2b84578904512da2eb46f2871084c71b4417c803315e609169f58136848717845da8b1703e608d459c8cfc846b066c2ce813683e71a3415282f905d208f42e985e11a4a04840af81f3162e2ed44d4867b03f907ce0f98955126107ce33c85e103e628240fec4f52b5907ce0f08ae109ea404a0afc35f1f75054e9a981fd074d048611e8d25000503c60a690e505e903be30185fa81ab1ab402680452b35033607f810d1935032e93380712b4e2752063c0491da902fe24d85af099102961b48607038216949534093a90209da030c1c11271017e71486ec806b34b4491402b8a7e17ba00fc53b102900761c1853b1196012c078400fac0244d41274005848619cc306800520f61b3c4268d69007a0d62002c2430bc2174c0f9801f000a2f9437681b5154e30a45e684e900550016121801f03e6174c002800f000a090c00f86ed036a07cc2e9801d26da00ae9f185e9184900763018bfd1dd1003e34d8fcc800b1b3c00e857d0d72090c00f86ed0af646a43218489001e0e6c0f985d302421784306802b225e))))) (q (q (q (ReplayFast.packedGroup 6 0x126c33a859702561654194823f2b2d0ca601e80d521da069c24d82570092023426781990d5631d419e817285ff01ac171c1a70bcd035630880d4852701347c4427b84f60cba0e5c0ab238602a20d5caf5169a0f1463d40d5807a3e2400b80d4822714fc98f40d5808a565a035c127025601ac8e181a7052501ae063806b2436164c30a803d01aa33ac85385a9065d0356063806b243616440d3803d024e04ac06a853b0a7e044c0e591ab03c9044e30a8013015a02e47f98b491cca122c2d5876a81ab031c24d806b0256486c30a803d01aa133c0d58b49129d0356035803d18e204ac093811300960352035c6a32476198c9c080330d32031c24d84c9291e01aa15fd087015644ac036406b8152126c33a8127057e02ac895806a857f198c84341a7818e126c33a81a7057e0e1c171869f0cc61a64623948f210d0b8e15f8615034e031c01e921b0b562d244ac42bf824e2c9c0d380c70d1600f424d86750d6a1a8c29f84c724360d5415385970bba410458e42a78b32354413dc017155d069e063803d093634e4ade909f0d6a1aac351874b2436140c0d3832e818f09ec063866b2702049c1578113213d0a4e99182ec84f7031c15782ad0cce1a2c01e849b0cea4b6c84f84c901ca1ad419740c7818e0ab4157827b00f6009c333894f08ea0de401e82a7012109ee01e80c7055a449c76a40c7855a00f402780c684df18f421c4269a4ce20d4035426586ee427a0f2c19902e506964ff8191148505ce5b98ea8826b1644a8c412f8c0a4792083c03d2b2d036606c83e081ef161c134408f99de33c435d4035ac024d64127401f806a177c8d282e3058e007c04792bb020e03dc2ec812f1452289c15a87590ea61fb409a89cb0c12227a09ad2bb234a43fc4f08a271452161c431886105c60b1c1918221007a34c430b8a23287e0b141a4849703c607942f2818d03460db415287090dc606943a8812905263d62097c0f7234a0b8c163801f011e4aec083812f1a6204d4519889d11ee13ac51e9507031904d61b582fe825f17948d281cf05c60b1c87f8671031a13ac1b5860f1a0e3d0c4f3889d146614e4194825506163d9a07bd1a505c6007c04782c72576041c07b8cf91ee204bc27582fe825f4aec51392e3139600f430b81a502520bfa07bd1a505c60b1c00f90ff0d06023c95d81070ce20d9483e87090bb204bc07b8a29144e0ad42c392e30eb2272c3f68ef30b4210b473140f785c60b1c29180f6825f55f48ca8d1721b20fa207bca3325c627340f6803d0c2e139c0d28a30811f045c24d95bd071231da00fd1a505c60b1c00f808f09e20bfa047c5d90bbe469434182e321fe023c2f280f6811f1a0c2f282c7011e041c1c786e91ee1023e07b909f011e581c660813481ef09bc1a7401f8bbe007a07ac20d278d007e07b801f1432469417182c7020a0ad43ac87ed01e9007e2f286cd234a0b8c163801f020e443450a8a270c0e42f2081d1cf258d03de8d282e3058e12ac08481170bbe17940c6838f0dd228d207ac5d90bbe179451f8a3d02060632047c49b01ee544201ac5d90069011e1c78395009227da01ac5e5234a0b8c87f827b01fe0d8401a835f008e023c84f86e502e60afc0f0896d073a0dca047c5af009e32c40e74047806a03fc023808f0b5e11d49ab408fa34a00d41ea82e306be0d8407f90ff213e1b940b982bf03c21c344b680dd008e503c047842b11b100d607a82a5006a03fc34191a505c643fc1329063213e168c057812f01ef03dc1c0426586c24694171803501ea43fc372817304ca0afe082962884cb1b3434191a505c60fec01e867103c21a04386833d05fa470c15f84a701ee1d843b2866f0dd61fdc2c292250b76169c1cd837281eb4694171803507f60d8407f90ff04ca03d484f92bb240903d6687957d0376056407a43338d022262132c683234a0b8c1fd80ff21fe19c419980db1e52023c98a92bb002a05cc1e58d1709c208cc3329302806b469401a80ff05c614341b090ff2afa34b209ac3cb2a7900d6757836101fe1b3434191a505c643fcabe838b074a04bc8e18135015e0cf403886b9006a451413243a581fe1a0c1c082651a1d0e062538023002a0e0484f4135825e02bc0388134871719b407b9699074a5442132d4910eb21fb4372935b04c90d868d282e321fe0d8213dd1a505c643fc13d836183f207ec01080bb025d09ee34191a505c643fc338838b069e0f34384827b06c20faca8880f707a10fae023924721fe469417184a707d60be404780af025d0fae8d282e30d9a470c19e436184f643fc8d282e30d060d3c1e6836101b646941998709054a177c321863b12224c5428f823302423d4c403427ba1fe46941718683069e0f3438492350ce209ec1f585df07e200842cc83e887e3544425193a71a590fae2ef83da87d3129ca2943db854a073a13dd0ff234a0b8c341834f079a0d841ed84e10cda09ea1edd1a507aa43fc17183db1b62345a1edc6cd21fe00f4129833d04f2060419043d58b5a18440e7427b8ce21a0c36690ff234a0b8c1a7870907a2129c8e1833d05f209ea1e8d07f2a210f36038806f015e0054097438ba34a0b8c87f826f07160f32137c26f1cfe0eca1e6c68309ae43fc8d282e30e1219c41e6812f017a0d6c1d943cd8e1219c4010802301ee19bc2ef85988797005400c83a5aa62) (q (ReplayFast.packedGroup 6 0x35b46f281ab10960484082874283971a1412841a780e601dc14581bb03bd03c60f2807500f201cc07888f5034e09d447041a784a20a9c07889010d9609940d340f1854e072c0f2823b026e23942938167115201d403c807706020bd4078876d0c961d8c03582c3112d08ee472807500f208fa0e5c2510d96079403a807900ee072c40288030ee61f4c15880050476149c28485431f6e4dbc30188bd119908ee0f2816700ea01dc17a88a68397094436581e50476072c158c07500f223b42938dc50a12236c2a188ce839701e403b81ca8477094403c80770faa1dcc0e5816700ea01dc17a88ac834f14ec0d341e583ca522471741e5847601d403981e511c10a9e11d819102ce22d214ec5df04a108ee0b3807500ee08ec45682f50eda437c0c888fb000a241c9538870847737fc128807900ee08ea128c167115e09440c888fc852314ecb078775267e3b6c84e857d0a2215b20d7c0db035d09ee2ef88aa84cb47546894167803e059c128c265122e37741288804837b01cc03b81bc84eb37143ea871d1be509960028908847f37143ea871d00e637ca0b3c01f123e059c11f801f11e201d403c8e170faa09463b98dfe847f007c47e4167803e059a11dc76f0ff6072e2fe85d90829059e47e852d00ea01cc11d8887047e1a744168ecb0e3a1d1c3d388dd02ce072c957423f910e181448b423b920a101c46e41e59be61c548ef8dfe83970d9403c807300ee3acc48482b1070e234a0adcdf310c5043e33a94a51b9d02ae1898e4a8093183c9094027800a4b0c00d8827117a09d4055401b80d60b9c0138081003651f402480ab80d600f418e932680930204013806b0cea072c02480ab002215bc80d913113a60212055c04d0d0e04f40558f308037009c00d808100d64b0c0e5810f219a01240f2823b203644c472094d3222e0da4789815b1f2508ee035801083cb42a409e8984809304840758bb903222d02013c06b05ce01ac00d80270102427cb0390b7222e3caa013c1252afa0bac795401b80d6006c1d180af04a2006c02483ab1b020204035802728f60d4457d8800804f01ac00d80491b02043c05583a30756011403d8081007a126c33a92c30992433435a90c903ca13846e4835b004d079626f8d18809301ac09f82ea803701ec040806b093643b40f282eb216e427c072801b19820124864802706a24eec2f341e5a1da36040358145039705cc075933083633de412741a7807a47140408c71102903967de909e81030204072806700d60ba48d540c7a4f2095a040c03d01024c9c03380c707064cc4072813500ce05ca09ac06b01d50396063806700d6126c00f868329b61aac83183cf0d2d0366626818b1365035611d9560818f178484f80c700ce207a063cd390d56019c03580c729b6019c67592c303ca031e152803d1a721ad4675909f00d6019c12b83a3015e0942033c08119d600f424d8675195a031c69c909f219a1ad4355810f01aa019c52980d90e9e38c4072825704f633141d18687048103966ec80e51b02331475240d98d6a00f41d4813508ea095c66280d914d5019e152849b195a33acb4480c71a721ad4035803d0f62069c03383ad213e433406a80110bca0b9c0428e41143e075c57b41a787a6019e32180c7213e0f84033812281ab5334854925107c202cc09140c7818e4c8c19a8ceb291e069c06a80c707060d9424d8cad010201ac01e8675039606c43088f60839706643418687039602120d3c377070600f40d38b372211069e06a849b195a33ac01e86b51ec21ad4acb821f0162168a06ac0810706126c6568675198e1a1c3418ceb066a523c03580c7061206d41c1836501aa4fdc04281cb024a069a0e5cb3105ce40a474e8f2318c1069e3438683010a33ac812838306ca01ac01e81a70a7610cc369829d0679069e58c8b23189e30ec18a8c6481ab4c8c00840c799d601ac0be80d51312031a06ac17d19d601ac01e80d51a3644dc4c4831911f2368c89d834081ab0e0c24d8cad19d601ac831913711f2368c6ec40c7a26e23e46d1913b04990206675806b007a126c350865b0cc6199c34c86a3206234e4a4780a9131244dc04083a302fa5822040c699291e02a4148817d11f101ae24d868b018e01ac06a81270102198c40f90308103035433a806b024e0204345849b1e59020684f804b1f11008e03582e301aa008c027804b213d008e24d8675004601ac3458cc701a9008e09380d50102069c06a812709361a8c035835f0156008cb2182cd2c72133a011c0d5024e126c3518081018e01ac11f802306be009433186a10d1600f42e886352b72366c12984cf1ada072a11fc49b0d4651a43318675034e55749a182be834f198c34580b322fe02ac168900c81031a8c24d83af0992126c06a86a328d21a84035803d0726069c040864314a5069e24d8663024e031c34583912061035609380d5034e126c54680d5034e33ac345803d093619d435a86a304f5069e675806b018e1a2c01e849b0cea418c132909f21ba1ad4351838502562d242ca82a681ab03540d382bb007a126c11f86a10d46133c17f832904ae35c4a6a432985760bfc93394d485ff1a841108323054a093c12b926324ce1c34385873b2112097468580d3222508fe308803d01aa08fc788824f01b60bfc01e864123890bfe6d1909e847f00f45a482ff018e) (ReplayFast.packedGroup 6 0x105c0ea8d9f047e2e5c5e68de1174908fe2748bdd1852250ca2a41d5800a01ac96181d5033108ee10d80050d2a0c6c09084f5129108e62ed82378436001436786910cf2192434a831b18be31a43008237024e226c05289bb258611e41b28bfd0a4a0c5a11bc6910cf21a5418d8bc909d21264612806b1581086e34a831b046e01ac11c81ef061a06d411d84ef156e2fcca3694f9043508ee11c86910cf20c6c11d823704720c340da81ef00d60c6c2eb8713172e4c5ca7c821b150908ee2f08bc8847308dc03586950d2219e418d823909de08ec2ed8ac10932317a11dc12109322a1211ccc5109322ada11bc6950d2219e418d868d2966176c62a42318c2655da005c00b053502260058088844f002c13640a78016029a112c00b22bd0866005927c8423002c36e41eb8016450a0f4c00b230d07965ff820f1521077e0e0818c806b4d4c01a41d398ca1ca462741cd839a062c0c48b60839b25940c8899c83473e8c35c81a28397007c76841bf988e007c17241bd858a1d4a0d7c7ed27da28e207ac0f51529069e60380f59c4603d20cfc1cf033105866188e231811056e41293f4825f058411b40a58226312405285e51761044e0898aad025e126461e412f814a2ec4097819f181a249409780a517620ae43ae88250d2219e42eb8c42825f044ca638aac8227044c61e812f181a388c0ad419f821a388c15c829523ad04be05280811761044e14b8113260230340358b12814b04bc51d80a518921a5440d9103033e4a9c61e419f814a312409786951036440c9f980a5189204bc34a881b22061bb4af991c9181a10644d24193a2064fca0b3c1e10dd60704404412f814a312427484ef181a30d487692c301fe0d9409780eb25c601ac55640a59476177c61e8113181a02940158be882b7001461a412f800a30f2089c1130bca2ec41b58a3b254e1d643f685d9092a310a089c10d1892572c07ac29527d503c60788227045a35fa078cd2f044a34ca06dc2d10b9d028e06381d2814314e435e409fa24a36c41b3409788aa425a03bcc1d09d60482030c077131a01cc4d689bd012e26d42c489c100c2268c0e6819f0a56180c41590750a0a1f2c3258e1705de3e72030c073135a025c4da8077131a14ac030809f12de101ca7d894a812f018404f896f012e101c4d189bd00ee26344e08fc701e1025e4de894b1f8a01dc4c680a103d101de0308073137a027c4b789c10da201dc4da85d31ee602142c5861b05a6252c7e2812e80ef26f43008061013e25bc0398f730f6e1a741ff875d0ee608444a582f91e4e101c15281b5134603d41ba4061937a01844a586050f8601cc0cd869d0eba0d32030c0770f8601cc0cd8999137a027c4b782f90c2e01840da82b90eb61d743df869d0c0226d433980330bc21b4435d94a50a72443c4d140618f8601cc0cd89bd012e26d4300869d0eba018415c4097813e25bc17c8077022e1f0c03980330da20e642f083a71d5e174c18394a51f7610ac21682c9233e25b414f8e5880ef26f44c686030f86064c039c15b00e6028c0e6807712960adc08987c3022e1ee411c80b10166025c06d9251002e3d547a0821904463d3a089c077129601cc05181cd131a07ac961407780e6028c0e689a302b6027c4b780770c220aac8ea814d0dee34846c083fd004a3b5a03bc077000a26d203bc99900e6263403b89bc814700144da8061000a26d4039898d013e25bc36989bd1d9e155c4cc40738146056c4de811312963f140d389c102ce06bc3ac875307fe1fec8ef80732cb602140b08c971d6626d20d7c0a30569069e4cc853102cf26f408ec6052179044e051853d02b6027c4b782f90c2e044c08b811d0d3241241188166823b027c4b7815b1346053408e8231218e059e4da806119c504768ea8ce08227185c04f896f05f2028c0ad86d3023a4714b2091d51346053467086f7022609a20adc09f12de1b4c0ad82f902ce422c0d380ff137a00144da81b50f8653f49864167836a4a240b341a7937a00144da85890c0206d48e94167800a26d44de81b522ea0d944c69347258626620adc005039d03c62e98084814703fc87687c2813f027c4e040a1837624e204fc93906023b144a58323013e0c8c4cc817325ae00144de86011369027e013817280ef018476740738c0a1e4a005c0770016027c71680730636246a04fc09f00ef002c716831b00ee243204fc1c1001638b418d887880ef38b403b800a813306d467e40778ba64fd420a40758ba60902039d2cf1bee3772005c00b02ce0a9c45482510016059c42d80f110fe001403985d9115610540de94e326b501ce005816701e221fc128860904f5002e00580f100e606444404073801603c412880990146027c0508005110a062442488eb10f6176442a8415254e07040f086810b0e1d643f692390fee125410485bb0776455a005c07300ee002c0d3819110ce01d438c83ff000a3acc434407590b201d4039815b04a21b2c03a80730a7615f42a181af10ca0a44293947e835f42dc07f81bf10f1002e12885df0016070c0dd886880f31de4929400b84a20a742ec80f1039e094403c807300ee10540058efd1e06467c77d86211e0e16d478085e51bc9002e07881cf0396059c03c8077231a07940058fad233e06247d48847035e39ba005c0f1231a002c0ef41e58bca09420efc07300ee))) (q (ReplayFast.packedGroup 6 0x66c78b90ef256d07460a481d10372048410b81d51036206488187e514f2077433b821b0c0a29f471181f314f5086e0908bb71502388c0c68ba103764d7c95b4217829204840a9867b247e1a4453c881b2206085ca488244842f4de415982b514f606d407f834283bb2f343028a8483a306e401981208373052407581d5103620740dc87b51c061804733806b174106e60dc8148839304840dcd693048906962968a7c82fb06ec1224149829205f45414149834a2ebc0a48005177214840a69165179505260d28baf024218240e18148834b06940028bb90a5a05f4541818d03763c9c3028bca834b05f454186990242069478d8ba329f614b42998bb9172a1b3c17d8c58834b05f45418121038653eca7c852d0a661ffc5dc8b9507e6186479b8bca82fb00cc4008bcb0242180403592d7174505e69bc813682ab06440d1414f81d6066c265414b89d2086a09dc95d16f1041e4a38605136504060cc81b502cd038e11d8605098628aa02fc613192e017c20c853f02760e1c1b140d5a3b60aca023d451008d02ae024819881431a3c40d910305664de40ee904e813f29849c2920a80f714dc24e91251b62027c7ff81b880eb0c0401e831e807f0754749403380ea00cc0da8167007d01d62ef80d5007f177c03680330ba600149a982e70006004405581a4806701d407180210c2a174c01f8e110202041c32080330ce635c401e80a102aa01b42c9807b0bc2177c00285e325aa5294aa08144820f095c12686ad0d72085c32393df0869040601f810681c700fc01e8ed480f701d401986150ce614fc1c3826e807f01d4046807b01c63a34703812b007d038e01e8075085a00fc03d8cf500da177c01985d307321904209919f051205f470a403f80ea00cc339803f007a4c0a01fc5df00da004459883190bc2448403a80330ba61854339803f26b219041248d4b0d761094173902920563ec4813814f1d2d00fe2e98615007e467c2099236807f177c036801100ea174c04280050bc2004408080e32966529ca549549007e5b52071c8bf034901d603a86ed0bbe03560368005024e05ca03ac5df00da0b9c03a40ab810a03bc0f0819115b101d630a80050ba6178406a80750156595c89080e281ab467c2e381fb26b2104cabd40ab8bc2001437685df0ba601d400180ef01aa02aa083c64301c50356001808503c205e45748af708d20d72055c6ed000a177c03681a480eb17842e98e3103f23a342c885df00da0b9c03a9121000a1bb408380d5000603bc04286150156052c323824922a259040e481e115d2281c7af41c9831a2f847af414b8c823a2c0c889fe815717842e98e3103f23a342c885df00da0b9c03a9121000a1bb408380d5000602147e580ab0c82104c745820d14a2287c52a861b068d041e89086431d16069206ac63524ca0d62055ce8d000a01d433186690c2a19cc323824922a21aec266854080eb1854718810680db001430a8673112a0be4368807504a201b40e480d5015607440a540d58c2a0a9406a91472641074603585408393185415280d5264201d40e4910b01164ebc75785af08610726128889500da02ac991406d8c2a0a9406a93210c3209442f085df00ea1b4417c80050ce602cc230826100660b4c72886bb00da072471895b9074e06d40e882cf2645074611e89f105fa0bcc84281d084c3454cadc821f802e024406340d58bc20a9417c80050c2a09a471880d51a060984059821f22a503561348e31054a1b4417c86150ce600cc9818eaf01aa094a130c5e1054a0be4002861509164c8c06ec0dd22d90946991826104f245ac128945f04d238c413080050bc20be430a86731d5e16c433193031a06087a134c5af1db63aba132d1211d5d098615282f90c2a0e9c1298261281e44dc99142618c2a0a9433982f904a600cc981932104a3174c48e8941264501d62f086d10c2a19cc17c86990d76028415282512c76259c130807484a31b4430a867305f21a6435d932304fe101c050825084c30a9482183a684a331d48b5905084330a9436882f90c2a19cc1d381991d5e00cc35d842d085638c4adc932084134efc694844f06061dfc3ae86ef064e0acc86b80d302de0862103ce390411068e0d18b5d16be081c120c1b5154d081e02d813716be081c2a28b530a86068c5ae824116ae1bb46bc9194848309445ad81a316ba016c0cd8b5927ea08fe9ee881a840f068c5ae8b5f04a2462485a41a393e6177c5ab81c104a22d640d18acd05661d4c3af89f30d023d8c87441a382ce2d74364805b047e1e6a0b3ce0b03a9016e4f9805b16ba00145ab82510e662d6202dc241000a2d5c4f9825104d2068c4758b59159a07840e086810442161c45081670dd62d7c02d87350ec21fcc10390e929be0984187862303d1068e13486110bca068c4b189f3166a01740028b5704a22d642c381c104da099413a83b91afa0e7a13ac0051cda0dfc6be8e5284cb00146f2827508ea0d4413242759a7a554c2bd426d800a39cc1bf8d7d1cb109966a1826484d300145ab8a6d04a22d644f9935b0fe21d74a484265935e39aa128c5d316ae09942ec8b5d03aa206c8818251056509962e98b5701d617645ae4251838227ca120c5e5166908fe0c58136847707b44e54239abe62a7211bd23d03a9086e277813683ab086c707823904760c6c11b821b0d2a) (q (ReplayFast.packedGroup 6 0x4fcb5640d781b6035c65040db81ae002c35386af0c8e194432b8daf02a638740ad800b0ce2029c0be83cf1b66389c6e78df508820ba406d8031059e35cc0ba8de282fb194432b84e082eb05d412f8203044905b60058d63040636820a9c0d71c3a002c0938daf01ae05b49aa8153107d05b600586a70d5e191c06b86510cae056e1e28df50e7213820a9ce27088204c409f93651a0a11c490a9542826717142f340d78016054c0998daf01ae32120a9c1530ff234020a9c0ed0cea056ca90815282b704fc6e5415380161ac433986b30ce219d4357914929ae372c6a494f504ae0bb416b81f482671a9c35885790cea04cc651817d0ff231cc08b800b027e20fa099c15302b615a40b687ad0f5e1b5c3918133026205bc0cb41338792029c00586510cea195c270817f1b3a1cacb3980ed229200c40998d3682ff002c35386b30ce20bb44cd82e882b7002c1e486a70d5e191c32886710cea195c6da815b1ba6138417487f901b60aec0958d091aee45241218d4e82b70f2405385db02b6374c098800b1b6a1a9c357813f05ba342491b802d177e35da0adc6712a7e374a0a9c00b0ce20c8c0a98db51ba60b9c16783251bcd054e19186a70d6215e433886750ad204dc0b687ad0dae05f41e480a70bb6054c1e48675026e066c339867100ca587cb38954305720a343ae8c4f02b657f20bec6750ad204dc64496a7027e0434639416d8ad21104339867508e211bc1da83c907861004ae94153826213b40b94149821a2bfa01fd30103ce00fc8829484827304e40a48c79040634aa0a4c205170d04e60058c851a6608046ad40d1801619cc35986af03420342078c00b01e232fc6598223197504ce10295ce8247002c64283c71b49047e0538675029659aa08cc7f919d903160628db8822b324464a8c79193e31f2062c00b1b4a369c6998c9f1ab5028600580cf018a32fa01dc0a1192200ec63c40d18ac2073a027c04f001619cc35986750d5e073c23a8d93072e10a406340a1806200bc69f400b822a002c32a8119023e03440508115025a049c00586b10ce61a9c338867507620eb426d80a7054a15f40e7864321b652946a6886b10ae3b7414f8d72823f0284093800b0d621a9c3388675023e0eb426d850d0afa5294650411f822a002c32a81198c6a4ee208ac0a101a219cc168811507b634da08ac0a105a2045409880d10ce619c408c82a5021e07d470783a08233176c00541158142076406882850ce619c4093811500c20b1c39b81d4822b0a9408a40c18ce619c40e78246814303440058655023e0a8415483090bb618d4321811902464ee41d880a10181048e068832d014e19cc0e7800b0cea49042a985cd002e00941ca81ab1842096c18582548233002c2ed80a70ce6047c0e786710cea34dc0fa80eb209e13a46e740f7966203ac7bb40d181a2047c7c7867105ce19cc0e78d3714e2096ca858255060636f2068cf8f0ca2196433880d104e609c4ac440d1823e562cac096c3024e19cc0e7867101a1037e3398675216612644a2400b8016037c07b811f0d6219cc33886750c8635c431a85e7039e0f5c091872b02820cdc17694f5074202140fa87c31e7d03be0fa8ce281431acc3388125025a0ba41ab400b8142002c338811f0ce6073c068ccc92d4e0bb408a81391b9d002e33880a10ce6047c0e78675001601840fa8c79026650ca005c11f01ee19c433981cf050a0e8420080ef18f234aca3a8d3700a618d42f380d1065a354c1da8d3b04d6002a077c11f0ce6095470f80a1023e19cc08a867717a5002e0b6800a814319cc33885e70ce6047c08c81cf024e03dc14286b10ce241e405081f51a5651d46a6857101dd0286339811f01d60e84a5186730d22206c88182b501fe1fe40504119824e03dc08f82850c860462026c04d190d048663e8c950b6a329a08cc6730ce2073c17396ab0006372c69b825b005e080453893550a524a1412a40f784e207ec0fb801700420b4433a872b024e0462053c149003e05f40bf80f7167a0c0407b8b3d02a605240538ae511d6086a053c0f7167a04845cf817f1182054c2b281490d1a19fc086937903121d4c3ad9103030a42043df877b104e1b1436183271756152488780a70f8e13ea090c0f7031a149c2998bab172242dc24e90cd01fe591c1b28121178a077ca02418d82fe03dc0e4812121e21a743008bc482ff03dc0be8bc882a705242ec80f702a6390a0b5c7e50d3a20f410440f782a606e433e81a501ee05240c685df024207049ed93ab167d03de0a485df024206340dc80f7044216cc30d862310a223140e0867d1e4624549bb817f27660a3c0b5820703120c44018959083a316cc19c41b98292098c5e681a50c021edc3f693ed031903de0a485df034a04840e8818d01ee2a140a486c9042e295c0dc821b83120c1a10bc1c12a9d07763f2876120ed07460a981a514d2072409080f7031907262ef814883731d2c0a441a58292177c090818d0d3605720bec5d90291054e00f81498292054c0be82670b3603ac0ea881b104a1f945c7860108fe2f347338ba12c2243c459f417d829207240028153829206e409081d1033607cc0a9806b1e31054e0dc812103a2066c0a4815303aa206c8818f17034a4adc07f817d0571054e0dc812103a205240a9867b0d22206c88181dc83e74c0416a947683bb) (ReplayFast.packedGroup 6 0x2ac08f402d800600b46e580e1196e000a016c0a700620ef41e18dc3005a370201cc00b0d4e1abc8554031800600a407083df000601c48908dcf0062058c66b40298042002c35386af0c8d008600186af0d6600840148673039e01046c9800b066e031a014c0390ff200a40108003001619cc35986710d5e35340fa833704ad00c60188002807300a401080030282000c00586730d6619c433a86af07f6045c12b80ee805f5a2c00140298cea18640148543005e42d401c8ad0805f008400186b10d4e19d401780a70076050c6828095029500ee00186b10d5e0d7c0658198805f00a42a186750042186400186b10d4e00bc6828039216a0f7c2c18768807300840a080028063050c68240298052000c328865707ae1382017c0030cea050c08b40298052029c3198675029638749b2823480531ac4353857c804300a401080030cea00bc39580ed2bfd00be00183dd1b82373c1ef8dcb0d621acc35386750d5e15c409b84b7027a023a010c6331b9600bc6e180211b9d00be6e580a7005e0edc6e0402f80061ac433986750d5e010c1c7839506a6448421a402d800619cc33a9664805318ccb30402180061ce41eb8dc10786029a001c00b0d4e1abc02680530bb600b400184830169000e026802d030200a4029800b0d6219cc35986a70ce21abc32b802f0c8e1154243847b2276000c1678a7705ce4d2c1b8809122a61d241d081f51085000e0058c891b3a014c0168021076a037c6eb80f7000500be026802d00a6176c041402d805e008432c8671005a0a24087402d801600bc6d080211ac6097464680cf02da014c1da86730cea0c8c14c874d0dae5b746ac8065005a34ec098837f19e500be32880210cb219c4017958900161acc353833c805f1acc00586a7067a0342014c04d2baa00a4029803f01ae0f82014c053007e00a401d8021027200e4026807d01ae0ed4005848708f6025c3198259005e4a6c1109287018900be010813901ae014c1da800b014200bc2028da71a82013c666402980a600c401c8021076a002c33986b324d6073c3a482210052012c0318dd119cd00fe01880530bb6013400586a70d5e00fa017c0210272014c1da800b1b5635ac6a28cd104ba00bc027c22d250d00e601880530bb6013400586a70d5e00e401fc3d9007e191a01cc05301ae00842ed8c99076a0134648803902720454653803f88c6229201cc0d7192a002c64286730d6649ac0e78c6f0e9208846c7840b00961c0c639878700723282018c04d02f61ac433986570062186401f8121009a150c00586b30d5e31e412780da807f0304027803e80c7002c08c8db2809f01f40268053090e025c12c847b02ae120c0bd8021076a002c33986b30ce219d4357804f0ac204e40318c8b01e24a1c4e789cb13ae13946d9403f8d66014c2ed804d0d5e00c4041861902f6150c0058123049e00fc06d8d32807f01340bd8063007e04a2031c02d005e3894671403f84ba002c35986af049e008409c80531b5e051c2ed83b5009a150c339867100c61bcc8b980db007e03ca094c0210272014c1da8d631aae097c695802f04464a1a091c6b10ce6195c090d3450a36445a060c05301ae0f843198031809a05ec03e80530042002c35386af0c8e121c04b828300a6002c35386af0c8e120c026845500420ed42b184fd0182037c0188d7f1b32355c07bc44d1fad00c6029800b0d4e1abc32383d9004200c46f78dab1c32384c6b582032c49037e06b8e052d5e29dc6e1403180161a9c357864700a60f6401083b50696575c3c6927326761bf44148db91bf635ec01896dc8183008406b8c951932320465381210be60fba010c0c100a6048c23d8483009a1ac432b90a10bb607e4010802527d2146a068c6730ce203da060c00b0d661abc02985db233e034412781230906049c1688dcf01be0302091c053009a150c00586b30d4e1abc32385db057a186491b919f049e036c1688d3681b719cc33880da821f0b9c6de40db83ea42d412a40d789b60132029c04d09b6043c02980a701ae0f041e480db08fe3802087c053014e035c1e0804d0ff219d433894a509b633ec09f8dc281af014c06b81530ff231cc09f8c8881af014c053800b0d4e1abc3238c9d077a0f0c64a87391921014e650804d09b6029c339867501ae014a06dc0a70ce619d4029c38f00a5035e05380531c0a19cc33a8e7d014e0efc02686b10cae387423f841b0a364282026c6510cae0134270405389e60f1c1e08dec809b1ac4353857d0246035c06d810f02b618cc026812908a6014c33986710e41014e05386710cea0ecc2d985cd00a60f1ca5287f9027e33da029c0cf00a619c46fa8d731c5600c41138de3059e0ba4173813106462efa0adc10f01ae002c33986b30cea0e3c214835117a2514402383f7023e1c92091c10f014e036c06b8467001619cc35986751b660f040918da7071e0d440b8947508fe011c08f41299c4e002c6da810f014e036c06b86730cea0f1c1e08df91c120e3c214845302e25774200847f19b2353c09c8128821f194432b84e107a6035a026c0d7009a0f4c0be404d814e036c35886730d4e19c433a8dcf0afa0f1c1e0810f1b82370c0268144825304a40c140db81ae036c65081538016321435986710cea1abc3fc8c7301da535c8a48c6f04ae31e41168d6704ee120c05340db9912)))) (q (q (ReplayFast.packedGroup 6 0xdeaf98036807f029c01580050076052c1b282350066528c347881b0f7600140cd8b0101c600dc086938a806f206c881824b006e2c0c99a8a5a806f20843fb881b220607844c39255292221bc01b403b805600ec306803f00960e1c29f92b7227a08c49658d10809700ac01d85ec8087528c774403f80221b44015803b0ba6183400280b1015e0aa4a93864714360dbc37685af00f6432464780110cbe0c841bd833c807700cc015c02b002100c606981ea805700ec14380eb008600ec01f80310a7200ac83180ff24aa2c94530928d26d9010e01d803f01d6029c27790b701fe209ca3c403f8076029c01f8287029500fe01f803b005600c404f80eb0cf61a3c40d9103056a332c804861907e6053a01fc0eb15fe0524af8403b81d6029c01f8043029600ec0258aff0292572a025c0a701d600fc021814b0f4600ac04f915a8087383c018403f8062383c018853f014e418c07f801d01d600fc2778c512bce0534710403f81fe03ac92a949b164900c61d0802b81d6029c0158031033206d401f84ef26022c5201fc199036a03ac01f9435164900fe0cc81b50f3900ee0758b15270a04da018c0eb0056029c018853f0076249c592403b814e00ec0158031007e101c00e403f89de43f440c90810fc229ccb1f403b814e00ac018853f01d6249c58a4031846a000c0a580eb215e185c17c8e2315fe00ec018801c807743f440c9081168500c634c85391c1900ae36982f901d600ac592802d8cf64c0491881b501fe332c01f81988057000c17c802b0c2e412400e853d218e0534b0a8aa7036a0992015c0eb033206d49808b2125020164793401d814a013c0028043005630ec00e88eb00d2176461b868114660784367802d0062012c18180f90a76059436c402b809e00b4018801d008600ec51c88eb13c602940ee901900564a72029c5db014d00ee02980430075014e0e0802d0062007402788eb0bb202940298b0d02d643d449e910680a700c40ae402d8062010c027802d16d200142ec8b6316ca05744fa404b9616301c61b810d03c203e2018c043005a00c45b4806f005a18045b34031808600c4031804a8063177c02780a5003a23ac01880530bb230dc586860703fe24f45f14031814a00c4029ca330c0228da018c04f003a23ac87883010cfa21143628543117a00c4034860715dd00c610981e102b203e200ec043003a013c0398031003a010c02780730bca0cc2026c36b014d010e021804d03aa206c8818053005a4de40d14043809e00140214053809e014c0758c0503a9014e027800500860754412802d16c643c4089401d809e04c402980a700ca017c6758199036a007402192bd03a9017e03e804f00be019203ec06501d6014c05281d51036440c0538c2f020a0ae49cf81b5033233ac511406f8bbe2d8a034c5df1615019602980a70bca00b40324063800a013a02fc00500bd014e029802d00c601960c48b6880c7013c2b2829503f9017e6178c0680a7013c02986cb0262017c52f81be80bf013c87680538262045c082804f0d960ed4016805300ba005427581890345014e2ef8a23146613ac8c940159cb2499c03780711e6a4b5400a80af2c79013e01681cd00a6013c2ef805f032230b202fc04f0d921d2c02f87530ebe0294029907700a60644584405f80be181c02792a726f2288c0158a1680bf014c02f852d254e28c202fc0a5032207745844053805a013c2ef8b632d1e2d9c300869d0eba4a9c4fa404f805a013c5b08b69005a388c0d1801116ce075440d933500d629ba027c02d032230cc008804d83aa12cc052404b809a30ea021c02d004203ac585402d8096013c016801f008607540298aa31036440ca488a30809f014c00f8043005a0294002804f03aa206c881950f2105014e00f8043014a014c120819880a7017c49e805280bf012c016801f0086075440d8e6700d6046a029c01f008602947ad92dc809f2a94b2c89cc8097159400f8043014a00b40258237033601ac3ef804f2a1e26fa025c01f0086029401681d510361a6c025806b009e014c55494571871014e34d940928e5013e00f8043014a19dc8ec81b500be0662025c69b0aca007c02180a502c25024302804b00da388c54a404b803e069c021ca39008601b461d81c1005a012c17c82a51146018408282b50eb21fb49678c448097012c61d804f00c20134049404f824e00b2026c6011889012e036804380860214555804b18760014052948115623112025c043010a2aac30481c3056606bc3ac40439556010c0028c3b0c12070c15987590ea60ffc8ef8c45041e596c0978f26808752042e994fb1875010604080a6807f422c99f402d805a00fc0758b0b008630b40529301063601040da881b074e1a4c4c54043807e00b40758b0b260206d4707819880832a94052867726020c6c7a5881b04521a4cb18403f805a007c61d8a390077539c622402d803e00b4588806d000a2aaca4080a523fe3112016c0a50cee01b400285e1014e00ec98081f3063603d40dd802d103500ee25a8b0914ba2c3c27792fc807313bc2f080a68063177c4cf402fa8be0a94034873a805b273451b8005266a28c2014c42117f24b3c600402185760042005c0d302de07aa001c003004200e401680030052362401783f70d66000c010800b0d5e1a9c890802f04ae00c4339867103ea) (q (ReplayFast.packedGroup 6 0x12e0cc847f0d9e027c9bc805a807300fc01081b50052120c02591a100724dea025c6cf0636208491c8065013a082c14280490c321562014c1b50d9e0c6c410923900421a3423a802900ca02742f3820b050a012430c862d1e764212014c31b10361fa401f91a100523c9a01bc03f006e0c6c40d869322060084b4b8beb0096017c053823505660ad429f87dd036a04145b68eaf134e0be415280ab22420b7488a405f807e5a5c5f5910319d605e2025c03f0056004458a847b2bca402201bc31b10361a4c01f852d006e00ac02584e50102019c57f404b80220a9417c86d10c220c6c40c90811392007434c804f0a72066499182f90da244dc13f916b12cd00de0258037003a1a64308803d0d16128c02f800304f201a202fc2a5025a495a025c037003a1a6425193230a5a01ac18d868d013204041fa807300be0a240d6804b0b3101ce3088699007a040429c804f166e128c34582ad055e01cc37381512082023405d82a300d219142b04099807e12cc8f54073807a1a6418d88230fc6040429c91950dce013c2a19041011a15cc23382a2806f4e6401b82fd007e01ac9918b2a80cf25443f24039807e3e44039813a80532a9c014403789ca43f440d87cd0f76042a010c021007e00dc87d803f006e008452586772b8224cc01c81d500cd00e601f80371496206c259910313f20acc15a81b501fe4aec16b40378bc200e401b807b83aa206c88182b3036a0c3201cc03900f61e740da802121fa209440d8e2321e2068c51593350432272a03dc0211c4628ba01cc039004301ec01081d51036440c05882b5020a0acc04c82c6816301ec01081d51036440c002817880f7008401f8a3d03aa206c881803f26f20ad49858a2680430084058807b139e2794522830b20d61db4ac18a4080f7001403d40b1804202d4002802b256602c205ac021007e033451e40b185ae06d401f930113cd01ee01592b30741008601080798bc200da010c03f0042279a039c6cf013e17fc039403f81d6075440d8193033202c407581d5103602d401f87e9241e0d9403c80a724225a4c03d869922060ad407f8af9033602540d184b3145d02d605a80b180f614e434c80eb03aa206c412803f00d6399c0588c28816b03ac11f81d4816343c405881a280f701ec07581d51036440c15981c10f7601e4053801d097628bc07581d51036440c06082b30382502405a40c181d6075440d91030566070480c807b826a00fa03cc07919d603ac0ea881b0fd2207401f8617038202d4300920f0f6a0d940cd901900f601f205ace671455027e0ea88250efe494ca2d816880f7347412484b8807f166c01f80eb0742075440d910300f24de415a8797287501e60b380ea80ef145400e403f81d6075440d9103056600fc0c889c480e70c04039403f81d60754412803f00ee1804304859b10e643c4562407780ee0bec07581d5103601e434c806480f3578c00e4077820203aa01fc59b01d600fc0ea4073a6f64b7428f939080cf00ac0338ceb033d01be34c94d1067501660378c1d021a14c402c90bc80df01e45bd806f003a101c0398aba80df01bc030810500b24742039c221039e05dc524806f00c2041415a90df013e14ec02c87b5060a20e45fb80a70c1e01cc02e80cb1c8901be03b801d029a01bc55d809f00f22dec7cb82cb2c2214ec83c8e0f0912029c5fb88e7010e3bdc03d8365078e1dd47198111199e179a03dd61108ce4c2c6dd407780de2aec04f807916f6584423390cd238e0d9420d87a517ed01be04f807916f6319448582f908660b7459190ed061603fc71082b5029a1d4c7cd801c80b301e45bd809f0da6242c2ff805900f6061c17c80a500de01da052d6110a760be4155843309a2585203dc09f00b2319460e807b003a053404b830b024e2c8a03dc09f0bfe01e45bd807b05f2063a04fc09f014a018204fc1271646074c00e84a318ca0c2c33f809f016a14dc85b80ff014102d60538c65183a2f5408681ed014214e478740b185f202aa04fc12718ca2c8c33f830b03a6007404f8085149207841a280ff021a42dc60e409f98ca2c8c18584a311ae50b203cc323203602c400e832318ca027c8788527029a2aec34e8079045e4dda058c3231fba128c0c88c4f29ca051c04b8e212bda3072055c60f0da2013a039c07319d6029c524921700ba02ac0bb81cf011e13f4894814d1cb502ae67592170c2e009c36982ab05f201bcb0a8077829a007202cc9b500b2209c00e81050d360ad40a6875b03121c6c5648b7a80b326d408285ff183a01dc34c8535056a1d4c3ad91df0e3653940c4814716f60bdc6f9805904562aea03bc9b5003a307408282b5029a062444e875316f601dc8ef86d308f23d740ce40a58316313a050ce21056a051c3a986f10a2d027e00e8b7b060205340138c1d012f0434710407980f2563204ac6170a7a0162049cb2d061631b2025c5c10b96012a048c27d091e023e413801c810708cc1f080a68007000c0d8407d800641ea03dc003209101be0018ea280d3000c344406580060cfa031c00303e1017e0018eb080b3000c863404f80061aea025c0030cdd00fe40d910301a900ee4ab81da806f00ac0538005007600cc01f858f02961a540cd82352be600dc51592b11395010e29c801c807f00ac2e9802b0076029c002860d007e16c40da814b0085) (ReplayFast.packedGroup 6 0xbe0488a2e80575154013402986d2029a012c601004d008e0dd81d7007500864b08026801f11a405340038da20a9444a8003001e025423f8049264645bc0458cdb0af5003e991806d005200341c780c10c220be405382a50da2003c3238281004602bc6c58021074e094c2f38d81268a17149a4832116960b7405a4021854a1b4430886470c3201b4010805880470a943688611001e191c30c806d00520034060805905f2454c010c20d1d22009a007c00305f20a94308848922a6087c63a400380520084006806d00b20be415286d10c22003c060838f0e8a013c2a080230c8e18642f385c30946009c3ca800280474c8c319802900da179c007800d0da20be4308838f004203043a2804f0a820a9401191532a5a18fc20e802500c631d2012cdbf0a39008e17c82a50c220372007c6110da2008c014802100da0a9400780251d5e06d4006819b00b24f64013402588e60be43688611083e10ac027869923aa02a400e934b1021008e006802905f20a9403686d10c22011c01280190ac232c476d862f0c8d008617c806d0c220084132400f8c8e04cc041400d8052008c20382f900564c9c01380292646003400e82f9054a0c8c308822122de2624007912126821cec386878f04ba01541f380d31d0607a2015c40700520a9403686d10c224c8c01586470bce17149a6802e80570a9401482f90da2101c0159322805f126c9dd402b803a262489b934b091647148ea916f22aa44844084029804e1b44152802b0c2211ec323805b017a377c23180fd117a0074017802880b70a943688611005611ec32385db2aae4c8a015c2a505f21844015945f090e454c106898f0146176c036805905b6021430d94e700e500ae2ed82f9054a1844a938260805300a403c806d00b20be41528611005601ca017c06d29ce0162015c5451f5500a62ed8084804f00ac014802f004e01ea014c02b011a00a4707807c805300ac046805b012601f4299802b011a001402c8dc70e8e2a2c014407b81da01ea017c02b011a00bc03ec19100f500be017802b011a0c04075801d00fa265404b40ed8056064404640eb80fa00bc015808d0602053404b4011802259b202cc01100b1039e00881e481c700445f040618022018206fc01102e5036e0088a0681b3004486740858022021206bc01103e90356008954681a3004459740cd80222fba063c01117bd031600893f68183004469a40bb8022067205ac0110f8502c6008953681570044a4a40a580225202051c0110add028600888d4813f004447f409d80222bda04cc0111521024e0088bfe811b00445c1407d8022309a03dc01118ad01e60088a4280e7004452a4069802221da033c011153d01960088ab480bf004453a405b80222b0a029c011158d012e0088b1a8083004462d403f802230aa01dc01114c900e60088a1e806f00444eb402f802231b2016c011145900ae016801d005600bc008802d003a00dc62b802b18da1ca4649806b165900de008802b0c2200b400e8919029a00bc6498105014a0182017c14d1eb63882016c011005a3fdc613869900560be4368806d0c22013c29c93f727c900b6203802b80222b0c0158059031e070c01686d3005e00745cd8011158600ac0c7805903860acc3ac87ed184e224c474836b00a60212017c011158600ac02c81c305661d740c791a6805b00447fc8f26805700440159495005a4b5c613402b800a00440168c9318da315c0158b2d012619fc394801d094614e4050402b824e00aa016c011005600b400285e118ae029c0f7801115862ffca4a808708d21a743d2871d06ca397484f8a87003900b6008853300762ffa015c01100c20044002818b18ad00a60088a50804344844d080a280230084008807b00510046008802180f200a2008c1d51036440c01094910052004403681d51036440c015868d0bc2103411c85d326f2075440c908110421fdc5508a9b0cee162ca27861b23e616dc2a1848d07364822008c029004200cc00881d51036440c01694911036440c9bc81a309662a82016c07b002100ae00280298052067c01c8037005a00a4675802f005500e601b802d00524dec547853f0072522c0148a8f0636206c88182b91c1e476a01cca8f19d600ac01f818b024e041a01bc03f0a5a149c00e80370636206c8818029104e035201bc82718a100be0ea881d007e039c3da402d805e0084014802d008200dc0e7805a805b00fc60f802d063500de0cd803f26f642ba017c029005e00fc830860524e100be7078a8e805b00fc40d910329222a62014c029007e00bc60f8041006e00e401640419026029a01cc1d51036440c01f8ccb057206d402d402d805200dc00886d3007e2c9401e803f005900de01f8c51007200dc2778040806f00fc01c8c510dc23e446758036807300fc8574037804600aa017c06b010200aa014c03f005200bc01b8c1b007e31340c88b79080e007439480d9024e2c8201bc029007e497c017c03f005200bc9db8c1a805f00a401788b7014d00be01f83b50056204c0358c1a805300dc30880290056004424182f9054a00ba014c03d0c2200dc01c82a5114600a4241802f931e176c30c8fb9216a09842a1853d212900a6308807d0042057c0148199074e3abc032847f24c60234726802e8073184401b807d0636206c881803900d6012a02dc0fb20f1))) (q (ReplayFast.packedGroup 6 0x16cc30c800103c2009c0988009060607fca3287610ec605bc88186930efa0acc19381b7050a0a3c02d801d008200cc01f86110c8e004473b803d00690106441883305e1002600e803a8003000400e80388003189433e830300820004004809b2bee553c3b181c70efa1c9cb17832680830c0c31186250cfa002e83b86ef0ec621143be86c500160c9a018c587060619f4160911f02de1d843b2876322061fdc3be92a70b760c9c02b8030801b01040064027804e0032027c007006d006e00d80988097006c07440038662000a024c01b2661011e00d89da808b006c68a404380363dda020c2e1000500fe36480028077006c5bc4039803627e201bc01b034500ce00d8318805f006c4b4402d803627f2015c01b16ed00a600d8ad2804f006c1724023803627ea010c01b16f9004e0108003004629142ef8a4b0bca022c0094023804e288400e80231495009e001800f004e11fc68e85d91a8644846f28082804f0d94003802e804b043444e808e80471cbc010c007145d00160028049033500160028021003a008c00d8003183e068c57f83030bb230640f08cbd01f21d840ac86932b19008e001801b0d92068c3a5818913250086002801f8006177c5134005803e04dc010800311d6006c0d18e0f000a201c3038189130500160018a150bca17640028a288043008400f81370036068c01186071c1e2bb410b8a148047006c0d181dd100e2782010c0030bb22c1c5178c25018606f4953401f8036055200ec5df0005006e00f8002803317640014017809a0a32009c04d03d900460238002801f1794001400d90fa000a002c6070009000e0038002800b00a4b3a4003800600140cd80132179000e00680e30006031c00281bb001d0016006802d000a000c06b80130035003e0cd80131e4d003600681a3002601049f2400d801a0644008400d801e003400280d70082043400992ec8023010400980112179003e0068191026e019c0208005001d00363088041002601ec03a800c8027004c055804f0027004c0128058802700cc2f080170026010c013860500ce399c41e80190ba6021200cc61b0b6601e4a2791830a86036485d80768027005c2f080050026019c032840d0351005e02980138c0a009a007d4fb00b10036086803e800f00340038041001e016401092da801b001c0078017001a016402080950052001c007802b00b1003e0098017003243b495b85d320c61aac01b801d0d7200cc003802306ca0b9c007805300761ca4032400f8072012c04e800f0f4900e601c808503c252443ac875324721d7ca9d8cbd050a3d4201bc01920c6007435c86ab0066005c00392b7004648142d783650ba602148768013007200dc0228053007615140ff81d100bd011619981bb010e3bfa01bc04b06660192011d09f0033008c00c80be8047001c01180330089008e00385d3010a1834020801901fe005c00983870832384403082e90066009c06581f9006e01740118e68808b03fc053403981aa00e200cc0070a7e00cc28f80ff015642f200bc5e1000e33ac04080bb00b2035c02080a4800f1794022801920c6007484f90ed0bb2049400390a301124ed2003c5df008a0b7c00c812520c6001c00e92bb213e581c72f81410166039400b4007808a418c00e85df2576427cb0380190bb2049472f90ed214a001c9da845500a1006600c804580261a0c02281ca80a3022400e8062808b04fc22c4019803e004c17282de802f4b54950808d111d004e05185df024e004c051806b00c2005c1c1838706fa569c5319205008a006403991d50dee01f440580c900de3b0a022c07f015a02e42e9809f014201a405b848b010a003c02e80a8803325640514017a13e3e2405185e11dbe028c1c68019002e0184009806b093601c4028918d008a01b4267407180d6005c00c8061093651a41af880f00db14fc00e8041004e087403e8105006e01740138e49012e3952028c041071a005c0308027043a01b456b864300a203fc01b805d1c6a034201bc11d006d01b61c685d30c1a010403680ab00e23e6402840a9804e3b1c743861b016101c6286956700e1029e055807a8027028c053838d0026005c00c874f1dbe037a053c127014e43b406f40a782561f12051c06b01461aac28f853b0a7e029c00f874b015202bc05a819523b63f0479340b59f0229c479340af969e22e479340a9814e028c355874b003e14ec99840a780d6035c051853f00d602ec02c851f014b4bb47a390c08147418c69c8127052502666318ab916f206cc523409787ca039a043c03b010e027203dc041217900b6985801f016a025c03d930b003e028c06d810d029a026401691e1061600fa04bd079012d028e04b86d308f203fc16e81451af236047734099803e000a04bd30b003e0014001805901ae031c3048e0f0182544a016c067037600b200dc04125d90036006801a807300e43d28036812b53ec04c405d80ba029a049c4eb014d02461dc80a6811b0f24053408b89c6029a044c4fd0ac501f627e83fc803b14dc00e407b8a6a007203cc4a3003901ce34c801c80db14fc1184063a382158a02dc0cf0111013e01980c480830104024c8270a4e0072020c049014a028c0cd8027093a42b407f80410d36174c1f6808507c64ec4a0e404980b20334a738026808314b4020404787be1b24070872d2359) (q (ReplayFast.packedGroup 4 0x1efc00380370042000400781e10d0200b200ac007007e007c01b8011004e0074014810d001a00bc08b801b001e017400a8048805b16e42de864d097a0244260401f800e00140868011004e007400f802d001a2c9434081e100860d12016c01f003a009c0c489b6803f001c002810d0eaa000433e883d06021b0a008c027003e004c00e802d13ce003400882c6805b007401c80011be24efa00fc007003e009e004810d004e003c2c3804d073d009e01682c70212006c018869b001e013496387ef0f7e009a018c02d058e003c084804d01265112016c013000219f40068e67107a011a013c04d097e009ca22401b801e024a008c1890071002e89982b48007006458f4001801e007430d8001000627ac5908007160601340868a008013001c0024003801e007430d8009000600ec2c381c105661d643f680110b41000e006801d031226cc001804513550026006802d03120b1a000c6230c4a19f4000800900360c0c018805503c2002a00dc0010036393c30d802c8037013c00480010c36006c16287e700221254016401b8b0e078c007804d00aa1244249801b038a084439e821503da12b415a875323be58c2013c69b096212bc08182b480370b641594011800e003c0268036801350ac000c01d0002088430d801a80030aec30d86230c4a) (ReplayFast.packedGroup 3 0x7801d002200040098003000a003400480190016001c9834005800e000c009838f022e0014298810d009a005c1638007000a04340498f708007000c000801503120042001c007000a0034001801100024de43a9875f003241dc62f4015803226c2009c0130002004400a80190322312a001c00100050056003800100260014012808b0032383c62540138022006470780070336001400a800d0017002c08680168017001c0008005002627a4086800a802b00040254011800e00dc0088015001e01341954015800200640114011800200640154001803a001c00a8011003e00dc0138531021a4de43ac875b0fee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40165 : (runProg 6 (evenMask 217) (s40165,get4 s40165 0) p40165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s40165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3806,(R Z7633 u28 28),(R u1 Z3 1)⟩,⟨Z973,(R (R Z5126 u84 84) u127 127),Z973,Z973⟩,⟨Z1924,(R (R Z5749 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u62 Z2777 62),Z6634,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4227,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5254 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2072 120),Z5982,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3033 57),Z6818,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u14 Z441 14),(R Z4671 u127 127),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R u29 Z1557 29),Z5468,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2310,Z6150,Z2310,Z2310⟩,⟨Z3373,Z6952,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),(R Z4848 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1750,(R Z5646 u127 127),Z1750,Z1750⟩,⟨(R (R Z2505 u80 80) u108 108),Z6452,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3620,(R Z7316 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,Z7715,(R u65 Z31 65)⟩,⟨Z1076,(R (R Z5147 u84 84) u127 127),Z1076,Z1076⟩,⟨Z1955,(R Z5779 u117 117),Z1955,Z1955⟩,⟨Z2839,Z6680,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z309 7),Z4429,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1217 120),(R Z5276 u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2119 121),(R Z6014 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3197 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z4732 u127 127),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5495 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2351 62),Z6272,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3471,(R Z7018 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z840 65),(R Z4879 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u43 43),(R Z5668 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6498,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3670,(R Z7379 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R Z7754 u28 28),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z5174 u84 84) u117 117),Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z5830,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6726,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4493,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5306 u127 127),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R Z2161 u58 58),Z6060,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6868,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u75 Z580 75),Z4773,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R Z1658 u80 80),Z5596,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2396 u78 78),Z6374,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3528,Z7089,Z3528,Z3528⟩⟩,⟨⟨(R u26 Z879 26),(R Z4903 u127 127),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1827,Z5696,Z1827,Z1827⟩,⟨(R u116 Z2643 116),(R Z6538 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3715,(R Z7530 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z163,(R Z4149 u84 84),(R Z7808 u108 108),Z163⟩,⟨(R u7 Z1139 7),Z5216,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R Z5858 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6772,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4587 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1430,Z5447,Z1430,Z1430⟩,⟨(R (R u107 Z2236 107) u108 108),Z6108,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3323,Z6898,Z3323,Z3323⟩⟩,⟨⟨(R u14 Z661 14),Z4827,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u65 Z1704 65),Z5625,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2440 107),(R Z6412 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3574,(R (R Z7133 u28 28) u108 108),Z3574,Z3574⟩⟩,⟨⟨Z926,(R Z5092 u84 84),Z926,Z926⟩,⟨(R Z1866 u108 108),Z5726,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6584,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3760,(R Z7589 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R (R Z7648 u28 28) u108 108),(R u1 Z10 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5131 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1928,(R Z5764 u117 117),Z1928,Z1928⟩,⟨(R u62 Z2790 62),Z6642,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,Z4248,Z270,Z270⟩,⟨Z1187,Z5261,Z1187,Z1187⟩,⟨(R u120 Z2076 120),(R Z5990 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3059 121),Z6828,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4687,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u29 Z1565 29),Z5481,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2319 u61 61),Z6158,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3384,(R Z6961 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4853,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1756,Z5653,Z1756,Z1756⟩,⟨(R u57 Z2512 57),Z6462,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,(R Z7339 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R Z7735 u28 28),Z35⟩,⟨Z1083,(R Z5152 u84 84),Z1083,Z1083⟩,⟨Z1963,(R (R Z5785 u117 117) u127 127),Z1963,Z1963⟩,⟨(R Z2849 u56 56),(R Z6692 u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4443,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1228 120),(R Z5288 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2126 121),Z6028,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),Z6851,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u75 Z531 75),(R Z4756 u84 84),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1633,Z5501,Z1633,Z1633⟩,⟨(R u62 Z2360 62),Z6292,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3498,Z7057,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),Z4884,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1793 107),Z5681,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2590 116),Z6508,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3689,Z7495,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,Z7771,(R u65 Z68 65)⟩,⟨Z1116,(R Z5181 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1993 7),(R Z5837 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6736,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4524,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,Z5431,Z1369,Z1369⟩,⟨(R Z2183 u108 108),Z6070,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6885,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u29 (R u14 Z602 14) 29),(R Z4780 u117 117),(R u29 (R u14 Z602 14) 29),(R u29 (R u14 Z602 14) 29)⟩,⟨(R u1 Z1668 1),Z5601,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2415,Z6382,Z2415,Z2415⟩,⟨Z3545,(R Z7097 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z897,(R Z5062 u84 84),Z897,Z897⟩,⟨Z1836,(R Z5701 u127 127),Z1836,Z1836⟩,⟨(R u116 Z2647 116),(R Z6548 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3729,Z7546,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4167 u84 84),Z7822,(R (R Z188 u67 67) u84 84)⟩,⟨(R u7 Z1146 7),Z5235,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,(R (R Z5865 u117 117) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2961 121),(R Z6796 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4631,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5452,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2256,Z6120,Z2256,Z2256⟩,⟨Z3328,Z6920,Z3328,Z3328⟩⟩,⟨⟨Z705,Z4832,Z705,Z705⟩,⟨Z1724,Z5630,Z1724,Z1724⟩,⟨Z2459,Z6424,Z2459,Z2459⟩,⟨Z3589,Z7142,Z3589,Z3589⟩⟩,⟨⟨Z940,(R Z5097 u84 84),Z940,Z940⟩,⟨Z1893,(R Z5731 u127 127),Z1893,Z1893⟩,⟨Z2722,Z6592,Z2722,Z2722⟩,⟨Z3776,(R (R Z7593 u28 28) u108 108),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R Z7691 u28 28),(R u1 Z18 1)⟩,⟨(R u29 Z1038 29),(R Z5136 u84 84),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1943,Z5769,Z1943,Z1943⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6656,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4332,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1203,Z5266,Z1203,Z1203⟩,⟨(R u57 Z2091 57),Z5998,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6833,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z481,Z4703,Z481,Z481⟩,⟨Z1578,Z5486,Z1578,Z1578⟩,⟨Z2334,Z6240,Z2334,Z2334⟩,⟨Z3390,(R Z6992 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4861,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1760,Z5658,Z1760,Z1760⟩,⟨(R u121 Z2541 121),Z6474,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R Z7353 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R Z7742 u28 28),(R u1 Z39 1)⟩,⟨Z1095,(R Z5165 u84 84),Z1095,Z1095⟩,⟨Z1972,(R Z5819 u117 117),Z1972,Z1972⟩,⟨(R (R Z2877 u117 117) u127 127),Z6713,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4464,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5293,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2143,Z6040,Z2143,Z2143⟩,⟨(R u126 Z3205 126),Z6858,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z546,(R Z4761 u84 84),Z546,Z546⟩,⟨Z1641,(R Z5508 u127 127),Z1641,Z1641⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6356,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3505,Z7061,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z856 65),Z4889,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1808 107),(R Z5686 u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2611,Z6516,Z2611,Z2611⟩,⟨Z3694,Z7511,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z87,Z4024,(R Z7778 u108 108),Z87⟩,⟨Z1125,(R (R Z5188 u84 84) u117 117),Z1125,Z1125⟩,⟨(R u71 Z2007 71),(R Z5842 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),Z6740,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4545,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u75 Z1375 75),Z5436,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z2188 u108 108),Z6078,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6890,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4803,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1689 65),Z5606,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2426 u43 43),Z6392,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3550,(R Z7114 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R Z913 u84 84),(R Z5067 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1848,Z5709,Z1848,Z1848⟩,⟨Z2665,(R (R Z6556 u28 28) u108 108),Z2665,Z2665⟩,⟨Z3738,Z7551,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z4175 u84 84) u117 117),(R Z7829 u108 108),(R (R Z192 u67 67) u84 84)⟩,⟨(R u71 Z1161 71),Z5241,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u56 56),Z5956,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6801,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4643,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5457,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2260,(R Z6132 u28 28),Z2260,Z2260⟩,⟨Z3341,Z6925,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),(R Z4837 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R Z5634 u117 117),Z1734,Z1734⟩,⟨(R u16 Z2472 16),Z6432,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3595,(R Z7148 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z958,(R Z5116 u84 84),Z958,Z958⟩,⟨Z1898,Z5736,Z1898,Z1898⟩,⟨Z2729,Z6610,Z2729,Z2729⟩,⟨Z3783,Z7607,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z7707,(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),(R Z5141 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1950,Z5774,Z1950,Z1950⟩,⟨Z2825,Z6670,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),Z4344,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1207 u56 56),Z5271,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2105 u43 43),Z6006,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6840 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4716 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5490 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2345,(R Z6256 u28 28),Z2345,Z2345⟩,⟨Z3455,(R Z6996 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z811,Z4866,Z811,Z811⟩,⟨Z1764,Z5664,Z1764,Z1764⟩,⟨(R Z2556 u117 117),Z6490,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3661,(R Z7357 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R Z7749 u28 28),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),(R Z5170 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1976,(R Z5824 u117 117),Z1976,Z1976⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6720,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4472,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5299 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2154,Z6052,Z2154,Z2154⟩,⟨(R u126 Z3209 126),Z6863,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 Z564 16),(R Z4766 u84 84),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1654,Z5591,Z1654,Z1654⟩,⟨(R u126 Z2382 126),(R Z6364 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3517,Z7082,Z3517,Z3517⟩⟩,⟨⟨(R u26 Z873 26),Z4896,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1820,Z5691,Z1820,Z1820⟩,⟨(R Z2635 u52 52),Z6530,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3707,(R Z7518 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,(R Z4131 u84 84),Z7798,Z141⟩,⟨Z1129,Z5211,Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R (R Z5849 u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),(R Z6744 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4571,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u75 Z1384 75),Z5441,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u107 Z2232 107),Z6090,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4808,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u65 Z1698 65),Z5612,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2431,Z6404,Z2431,Z2431⟩,⟨Z3568,(R Z7124 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z917,(R (R Z5072 u84 84) u127 127),Z917,Z917⟩,⟨(R u116 Z1856 116),(R Z5713 u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6568 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3753,(R Z7578 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4187 u84 84) u127 127),(R Z7839 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),Z5247,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2067,Z5974,Z2067,Z2067⟩,⟨(R u57 Z3020 57),Z6810,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4655,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u126 Z1541 126),(R Z5463 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2265 u43 43),Z6140,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3355,Z6931,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4842,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,(R Z5639 u117 117),Z1743,Z1743⟩,⟨(R Z2501 u108 108),Z6440,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3614,(R Z7159 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5121 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1920 u117 117),(R Z5742 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2743 u61 61),Z6618,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3792,(R Z7614 u108 108),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,Z7636,(R u1 Z4 1)⟩,⟨Z976,(R Z5127 u84 84),Z976,Z976⟩,⟨Z1925,(R Z5752 u127 127),Z1925,Z1925⟩,⟨(R u62 Z2780 62),Z6636,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z247,Z4229,Z247,Z247⟩,⟨Z1177,Z5256,Z1177,Z1177⟩,⟨(R u120 Z2073 120),Z5984,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6819 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4672 u127 127),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1560,(R Z5469 u117 117),Z1560,Z1560⟩,⟨Z2313,Z6152,Z2313,Z2313⟩,⟨Z3375,Z6953,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z4849,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1752,(R Z5648 u117 117),Z1752,Z1752⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6454 u28 28),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3632,(R Z7322 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,Z7717,(R u65 Z32 65)⟩,⟨Z1077,(R Z5149 u84 84),Z1077,Z1077⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨Z2842,Z6686,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z310 7),Z4431,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1222,Z5285,Z1222,Z1222⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6018,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3198 126),(R Z6847 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u75 Z525 75),(R Z4751 u84 84),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1606,Z5497,Z1606,Z1606⟩,⟨(R u62 Z2354 62),Z6276,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3472,Z7054,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z843 65),Z4881,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u43 43),Z5670,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2585 u58 58),Z6500,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3672,(R Z7384 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R (R Z7755 u28 28) u108 108),(R u65 Z65 65)⟩,⟨Z1110,(R Z5176 u84 84),Z1110,Z1110⟩,⟨(R u7 Z1987 7),(R Z5831 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6732,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z334,Z4495,Z334,Z334⟩,⟨(R (R (R Z1364 u11 11) u25 25) u28 28),(R Z5308 u117 117),(R (R (R Z1364 u11 11) u25 25) u28 28),(R (R (R Z1364 u11 11) u25 25) u28 28)⟩,⟨(R Z2162 u58 58),(R Z6062 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6869,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z586,Z4774,Z586,Z586⟩,⟨Z1659,(R Z5597 u127 127),Z1659,Z1659⟩,⟨Z2401,Z6376,Z2401,Z2401⟩,⟨Z3530,(R Z7091 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u26 Z882 26),(R Z5058 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1829,(R Z5697 u127 127),Z1829,Z1829⟩,⟨(R u116 Z2644 116),(R Z6542 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3725,Z7539,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z164,(R Z4151 u84 84),Z7818,Z164⟩,⟨(R u7 Z1141 7),(R Z5218 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R (R Z5859 u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),(R Z6775 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4588 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1439,Z5448,Z1439,Z1439⟩,⟨Z2253,Z6114,Z2253,Z2253⟩,⟨Z3325,Z6900,Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4828,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1706,Z5626,Z1706,Z1706⟩,⟨(R Z2451 u127 127),Z6414,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3575,Z7137,Z3575,Z3575⟩⟩,⟨⟨Z932,(R Z5094 u84 84),Z932,Z932⟩,⟨Z1871,Z5727,Z1871,Z1871⟩,⟨(R u116 Z2706 116),(R Z6586 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3762,(R Z7590 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,Z7667,(R u1 Z13 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5132 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1931,Z5766,Z1931,Z1931⟩,⟨(R u62 Z2792 62),Z6644,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z289,(R Z4252 u127 127),Z289,Z289⟩,⟨Z1193,Z5262,Z1193,Z1193⟩,⟨Z2078,(R Z5992 u28 28),Z2078,Z2078⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6829 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4688,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R u29 Z1566 29),Z5482,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2320 u61 61),Z6160,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3385,Z6964,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z4855 u117 117),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1757,Z5655,Z1757,Z1757⟩,⟨(R u57 Z2518 57),Z6464,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z7340,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R Z7736 u28 28),(R u1 Z36 1)⟩,⟨Z1086,(R (R Z5153 u84 84) u117 117),Z1086,Z1086⟩,⟨Z1965,(R Z5788 u127 127),Z1965,Z1965⟩,⟨(R Z2850 u56 56),(R Z6698 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4447,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),Z5290,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨(R u126 Z3202 126),(R Z6852 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z4757 u84 84),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1634,(R Z5502 u127 127),Z1634,Z1634⟩,⟨(R u62 Z2362 62),Z6350,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3500,(R Z7058 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),(R Z4885 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1796 107),Z5682,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2596,Z6510,Z2596,Z2596⟩,⟨Z3690,(R Z7497 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4003,(R Z7772 u108 108),(R u65 Z69 65)⟩,⟨Z1119,(R (R Z5182 u84 84) u127 127),Z1119,Z1119⟩,⟨(R u7 Z1995 7),Z5838,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z6737,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4528,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u75 Z1370 75),Z5432,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R Z2185 u108 108),Z6072,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3302 126),Z6887,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u29 (R u14 Z605 14) 29),Z4782,(R u29 (R u14 Z605 14) 29),(R u29 (R u14 Z605 14) 29)⟩,⟨(R u1 Z1672 1),Z5602,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2417,Z6384,Z2417,Z2417⟩,⟨Z3546,Z7109,Z3546,Z3546⟩⟩,⟨⟨Z909,(R Z5063 u84 84),Z909,Z909⟩,⟨(R Z1844 u52 52),(R Z5703 u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2648 116),(R Z6550 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3733,Z7547,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4168 u84 84),(R Z7823 u108 108),(R Z189 u67 67)⟩,⟨(R u7 Z1148 7),Z5236,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z5868 u127 127),Z2052,Z2052⟩,⟨(R u121 Z2962 121),Z6798,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4632,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1445 u84 84),(R Z5453 u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2257,Z6124,Z2257,Z2257⟩,⟨Z3333,(R Z6922 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4833,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1726,(R Z5631 u127 127),Z1726,Z1726⟩,⟨(R u16 Z2461 16),Z6426,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3591,Z7145,Z3591,Z3591⟩⟩,⟨⟨Z942,(R (R Z5098 u84 84) u117 117),Z942,Z942⟩,⟨Z1894,Z5732,Z1894,Z1894⟩,⟨Z2723,Z6600,Z2723,Z2723⟩,⟨Z3778,(R Z7594 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R (R Z7693 u28 28) u108 108),(R u65 Z20 65)⟩,⟨(R u29 Z1041 29),(R (R Z5137 u84 84) u127 127),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1945,(R Z5770 u117 117),Z1945,Z1945⟩,⟨(R u126 Z2815 126),(R Z6658 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,Z4337,Z296,Z296⟩,⟨(R Z1204 u56 56),(R Z5267 u127 127),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u57 Z2093 57),Z6000,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6834,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4704,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1584,(R Z5487 u127 127),Z1584,Z1584⟩,⟨Z2336,Z6244,Z2336,Z2336⟩,⟨Z3437,(R Z6993 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u16 Z775 16),Z4862,(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1761,(R Z5659 u117 117),Z1761,Z1761⟩,⟨(R u121 Z2542 121),Z6476,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R Z7354 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R Z7743 u28 28),(R u1 Z41 1)⟩,⟨(R Z1097 u30 30),(R Z5166 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1973,Z5821,Z1973,Z1973⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6715,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4465 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5294 u117 117),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2147,Z6046,Z2147,Z2147⟩,⟨(R u126 Z3206 126),(R Z6859 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 Z557 16),(R Z4762 u84 84),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1643,Z5587,Z1643,Z1643⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6358,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3506,Z7062,Z3506,Z3506⟩⟩,⟨⟨Z859,(R Z4890 u117 117),Z859,Z859⟩,⟨(R Z1814 u67 67),Z5687,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2613,(R Z6518 u108 108),Z2613,Z2613⟩,⟨Z3696,(R Z7512 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4121 u84 84),Z7779,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1126,Z1126⟩,⟨(R u71 Z2010 71),Z5845,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2950 121),Z6741,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4547,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1376,Z5437,Z1376,Z1376⟩,⟨(R u107 Z2226 107),Z6080,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3306 126),(R Z6891 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4805,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1692 65),Z5609,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2427 u43 43),Z6398,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3563,(R Z7118 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5068 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1850 116),Z5710,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6558 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3739,(R Z7557 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4176 u84 84) u117 117),Z7831,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5243 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2059 120),Z5958,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6802 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4644,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5458,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2261,Z6134,Z2261,Z2261⟩,⟨Z3351,Z6926,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),Z4838,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,Z5636,Z1735,Z1735⟩,⟨(R Z2475 u64 64),(R Z6434 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3596,Z7153,Z3596,Z3596⟩⟩,⟨⟨Z961,(R Z5117 u84 84),Z961,Z961⟩,⟨Z1899,(R Z5737 u127 127),Z1899,Z1899⟩,⟨Z2735,Z6612,Z2735,Z2735⟩,⟨Z3786,(R Z7608 u108 108),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R Z7708 u108 108),(R u65 Z28 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5142 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1951,(R Z5775 u117 117),Z1951,Z1951⟩,⟨Z2836,Z6672,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z303 7),(R Z4356 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1208 u56 56),Z5272,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6008,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3191 62),(R Z6841 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4719 u117 117) u127 127),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5492,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2346,Z6260,Z2346,Z2346⟩,⟨Z3456,(R (R Z6997 u28 28) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z814 1),(R Z4867 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5665,Z1765,Z1765⟩,⟨Z2560,Z6492,Z2560,Z2560⟩,⟨Z3663,(R (R Z7358 u28 28) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R (R Z7750 u28 28) u108 108),(R u1 Z45 1)⟩,⟨Z1103,(R (R Z5171 u84 84) u127 127),Z1103,Z1103⟩,⟨Z1977,Z5826,Z1977,Z1977⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6723,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4485,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨(R Z2157 u58 58),Z6054,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3210 126),Z6864,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),(R (R Z4767 u84 84) u127 127),(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨(R Z1655 u80 80),Z5592,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u126 Z2386 126),Z6366,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,Z7084,Z3519,Z3519⟩⟩,⟨⟨(R u26 Z875 26),(R Z4897 u127 127),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1822,(R Z5692 u127 127),Z1822,Z1822⟩,⟨(R Z2637 u52 52),Z6532,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3708,(R Z7522 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z160,(R Z4139 u84 84),(R Z7799 u108 108),Z160⟩,⟨(R u7 Z1132 7),Z5212,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z5852 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),Z6765,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4575 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,Z5443,Z1389,Z1389⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6092,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3320,Z6895,Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4809 u117 117),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u65 Z1700 65),(R Z5613 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2432 107),Z6406,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3569,(R Z7128 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z919,(R Z5089 u84 84),Z919,Z919⟩,⟨Z1857,Z5715,Z1857,Z1857⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6572,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3754,Z7581,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4195,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),Z5248,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2068 120),Z5976,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3022 57),Z6811,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4659 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5465,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R Z2267 u43 43),Z6142,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3357,Z6946,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),Z4843,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,Z5641,Z1744,Z1744⟩,⟨(R (R Z2502 u80 80) u108 108),Z6446,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3615,Z7307,Z3615,Z3615⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5122 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1921 u117 117),Z5745,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2744 u61 61),Z6626,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3801,Z7615,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3809,(R Z7639 u108 108),(R u1 Z6 1)⟩,⟨Z982,(R Z5128 u84 84),Z982,Z982⟩,⟨Z1926,Z5761,Z1926,Z1926⟩,⟨(R u62 Z2781 62),(R Z6638 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u14 Z264 14),Z4231,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1182,(R Z5257 u127 127),Z1182,Z1182⟩,⟨Z2074,Z5986,Z2074,Z2074⟩,⟨(R u121 Z3048 121),Z6822,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4675,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1563,Z5471,Z1563,Z1563⟩,⟨(R Z2316 u61 61),(R Z6154 u108 108),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3380,(R Z6955 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4851,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1753,(R (R Z5649 u117 117) u127 127),Z1753,Z1753⟩,⟨Z2507,(R Z6456 u28 28),Z2507,Z2507⟩,⟨Z3633,(R Z7328 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R Z7723 u108 108),(R u65 Z33 65)⟩,⟨Z1079,(R Z5150 u84 84),Z1079,Z1079⟩,⟨Z1959,(R Z5782 u127 127),Z1959,Z1959⟩,⟨Z2843,Z6688,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z314 7),Z4437,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1223 120),Z5286,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6020,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3199 126),Z6848,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z4753 u84 84),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u16 Z1614 16),(R Z5498 u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u62 Z2356 62),(R Z6280 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3489,Z7055,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z845 65),(R Z4882 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),(R Z5671 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6502,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3675,(R Z7491 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R (R Z7759 u28 28) u108 108),(R u65 Z66 65)⟩,⟨Z1113,(R (R Z5177 u84 84) u127 127),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R Z5833 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2924 120),Z6734,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4497 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1365 u11 11) u25 25) u28 28),(R (R Z5309 u117 117) u127 127),(R (R (R Z1365 u11 11) u25 25) u28 28),(R (R (R Z1365 u11 11) u25 25) u28 28)⟩,⟨Z2171,(R Z6064 u28 28),Z2171,Z2171⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6874 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4777,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u1 Z1663 1),Z5598,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2404,Z6378,Z2404,Z2404⟩,⟨Z3531,Z7094,Z3531,Z3531⟩⟩,⟨⟨(R u26 Z884 26),(R Z5060 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1831,(R Z5698 u117 117),Z1831,Z1831⟩,⟨(R u116 Z2645 116),(R Z6544 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3726,Z7541,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z166,(R Z4159 u84 84),(R Z7819 u108 108),Z166⟩,⟨(R u7 Z1143 7),Z5220,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2024,(R Z5862 u127 127),Z2024,Z2024⟩,⟨(R u121 Z2959 121),Z6794,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4623,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5449,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2254,Z6116,Z2254,Z2254⟩,⟨Z3326,Z6918,Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4830,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1712,Z5627,Z1712,Z1712⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨Z3577,Z7139,Z3577,Z3577⟩⟩,⟨⟨Z935,(R Z5095 u84 84),Z935,Z935⟩,⟨Z1879,(R Z5728 u117 117),Z1879,Z1879⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6588 u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3763,(R Z7591 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,Z7672,(R u1 Z14 1)⟩,⟨Z1023,(R Z5133 u84 84),Z1023,Z1023⟩,⟨Z1934,(R Z5767 u127 127),Z1934,Z1934⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6652,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z292,Z4320,Z292,Z292⟩,⟨Z1194,Z5263,Z1194,Z1194⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨Z3071,Z6831,Z3071,Z3071⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4691 u127 127),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u29 Z1568 29),Z5483,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2323,Z6168,Z2323,Z2323⟩,⟨Z3386,(R Z6978 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4857,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1758,Z5656,Z1758,Z1758⟩,⟨(R u57 Z2525 57),Z6468,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3644,Z7346,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R (R Z7737 u28 28) u108 108),(R u1 Z37 1)⟩,⟨Z1088,(R Z5155 u84 84),Z1088,Z1088⟩,⟨Z1968,Z5817,Z1968,Z1968⟩,⟨(R u120 Z2857 120),(R Z6700 u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4455 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5291 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2140,Z6032,Z2140,Z2140⟩,⟨(R u126 Z3203 126),Z6856,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z4758 u84 84),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1637,(R Z5504 u117 117),Z1637,Z1637⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6352,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3501,Z7059,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z853 65),Z4887,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1799 107),(R Z5683 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2599 116),Z6512,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3691,Z7506,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,Z7776,(R u65 Z70 65)⟩,⟨Z1123,(R Z5185 u84 84),Z1123,Z1123⟩,⟨(R u7 Z1996 7),(R Z5839 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z6738 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4531,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1372,Z5433,Z1372,Z1372⟩,⟨(R Z2186 u108 108),Z6074,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3303 126),Z6888,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u29 (R u14 Z609 14) 29),Z4801,(R u29 (R u14 Z609 14) 29),(R u29 (R u14 Z609 14) 29)⟩,⟨(R u1 Z1677 1),Z5603,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2423 u43 43),(R Z6386 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3547,Z7111,Z3547,Z3547⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5065 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1845,(R (R Z5704 u117 117) u127 127),Z1845,Z1845⟩,⟨(R u116 Z2649 116),(R Z6552 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3735,(R Z7548 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4171 u84 84),Z7824,(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1149 7),Z5237,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u56 56),(R (R Z5871 u117 117) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2963 121),Z6799,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4635 u117 117),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5454,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2258,Z6126,Z2258,Z2258⟩,⟨Z3337,Z6923,Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4834 u117 117),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1728,Z5632,Z1728,Z1728⟩,⟨(R u16 Z2463 16),Z6428,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3593,Z7146,Z3593,Z3593⟩⟩,⟨⟨Z943,(R Z5100 u84 84),Z943,Z943⟩,⟨Z1895,Z5733,Z1895,Z1895⟩,⟨Z2725,Z6602,Z2725,Z2725⟩,⟨Z3780,(R Z7596 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R Z7696 u28 28),(R u65 Z21 65)⟩,⟨Z1046,(R Z5138 u84 84),Z1046,Z1046⟩,⟨Z1948,Z5772,Z1948,Z1948⟩,⟨(R u126 Z2816 126),(R Z6660 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z297 u78 78),Z4340,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1205 u56 56),Z5269,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2100 57),Z6002,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6835 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4707 u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1585,Z5488,Z1585,Z1585⟩,⟨Z2342,Z6248,Z2342,Z2342⟩,⟨Z3451,(R Z6994 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u16 Z777 16),Z4863,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1762,Z5661,Z1762,Z1762⟩,⟨(R u121 Z2547 121),(R Z6480 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,(R Z7355 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R (R Z7744 u28 28) u108 108),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R Z5167 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1974,(R Z5822 u127 127),Z1974,Z1974⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6717,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4467 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5296,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2149,Z6048,Z2149,Z2149⟩,⟨(R u126 Z3207 126),Z6860,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u16 Z559 16),(R Z4763 u84 84),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1650,Z5588,Z1650,Z1650⟩,⟨(R u126 Z2377 126),Z6360,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3509,Z7063,Z3509,Z3509⟩⟩,⟨⟨Z864,Z4892,Z864,Z864⟩,⟨Z1818,Z5688,Z1818,Z1818⟩,⟨Z2632,Z6522,Z2632,Z2632⟩,⟨Z3703,Z7515,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4123 u84 84),Z7781,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R (R Z5192 u84 84) u127 127),Z1127,Z1127⟩,⟨(R u71 Z2012 71),(R Z5846 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),Z6742,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4548,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u75 Z1379 75),Z5438,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6082,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨Z3317,Z6892,Z3317,Z3317⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4806,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1694 65),Z5610,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2428 107),Z6400,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3564,Z7122,Z3564,Z3564⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5069 u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1851,Z5711,Z1851,Z1851⟩,⟨(R u116 Z2694 116),(R Z6560 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3741,(R Z7568 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4183 u84 84),Z7834,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),Z5245,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2061,Z5960,Z2061,Z2061⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4647 u127 127),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5460 u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2262,Z6136,Z2262,Z2262⟩,⟨Z3352,Z6927,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),Z4839,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1739,(R Z5637 u127 127),Z1739,Z1739⟩,⟨Z2482,(R Z6436 u108 108),Z2482,Z2482⟩,⟨Z3609,(R Z7154 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5119 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1902,(R Z5739 u117 117),Z1902,Z1902⟩,⟨(R Z2740 u61 61),(R Z6614 u108 108),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3787,Z7612,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,Z7712,(R u65 Z29 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5144 u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1952,Z5777,Z1952,Z1952⟩,⟨Z2837,(R Z6674 u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z304 7),Z4364,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R Z5273 u117 117),Z1210,Z1210⟩,⟨(R u121 Z2115 121),Z6010,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z6842 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4720 u117 117) u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5493 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2347,Z6264,Z2347,Z2347⟩,⟨Z3458,Z7009,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z817 1),Z4876,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u43 43),Z5666,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6494 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3665,(R Z7366 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R Z7751 u28 28),(R u65 Z62 65)⟩,⟨Z1104,(R Z5172 u84 84),Z1104,Z1104⟩,⟨(R u7 Z1981 7),(R Z5827 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2920 120),Z6724,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4487,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1359,(R Z5302 u127 127),Z1359,Z1359⟩,⟨(R Z2159 u58 58),Z6056,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3228,(R Z6865 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u75 Z574 75),Z4771,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R Z1656 u80 80),Z5593,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u126 Z2388 126),Z6368,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,Z7086,Z3521,Z3521⟩⟩,⟨⟨Z877,(R Z4899 u117 117),Z877,Z877⟩,⟨Z1823,Z5693,Z1823,Z1823⟩,⟨(R Z2638 u52 52),(R Z6534 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3710,(R Z7524 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z161,(R Z4141 u84 84),Z7800,Z161⟩,⟨(R u7 Z1135 7),Z5214,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5855,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R Z6769 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4583,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1426,Z5444,Z1426,Z1426⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6098,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨Z3321,Z6896,Z3321,Z3321⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z4812 u127 127),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨(R u65 Z1701 65),Z5615,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2434 107),Z6408,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3570,(R Z7129 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z922,(R Z5090 u84 84),Z922,Z922⟩,⟨(R u116 Z1860 116),(R Z5716 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2700 116),Z6576,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3756,(R Z7584 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4196,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),Z5251,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,Z5978,Z2069,Z2069⟩,⟨(R u57 Z3029 57),Z6813,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4667,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,Z5466,Z1553,Z1553⟩,⟨Z2295,Z6146,Z2295,Z2295⟩,⟨Z3359,Z6947,Z3359,Z3359⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4845 u117 117),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1746,(R Z5642 u127 127),Z1746,Z1746⟩,⟨(R (R Z2503 u80 80) u108 108),Z6448,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3616,Z7309,Z3616,Z3616⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5123 u84 84) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1922 u117 117),(R Z5746 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2745 u61 61),Z6628,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3803,Z7617,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R Z7645 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5130 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1927,Z5762,Z1927,Z1927⟩,⟨(R u62 Z2789 62),(R Z6640 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u14 Z267 14),Z4247,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1183,Z5258,Z1183,Z1183⟩,⟨(R u120 Z2075 120),Z5988,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6824,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4679 u117 117),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u29 Z1564 29),(R Z5472 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2318 u61 61),(R Z6156 u108 108),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3382,Z6958,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4852,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1755,(R Z5652 u127 127),Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z6460,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,(R Z7333 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3866,(R Z7733 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1082,(R Z5151 u84 84),Z1082,Z1082⟩,⟨Z1962,(R Z5784 u117 117),Z1962,Z1962⟩,⟨(R Z2848 u56 56),(R Z6690 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4439,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1224 120),Z5287,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6026,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3200 126),Z6849,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z4755 u84 84),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5499 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6284,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3491,Z7056,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z847 65),Z4883,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1792,Z5680,Z1792,Z1792⟩,⟨(R u116 Z2589 116),Z6506,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3677,Z7494,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3979 u84 84),Z7769,(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5179 u84 84) u117 117),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2928 120),Z6735,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4512 u127 127),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1368,(R Z5312 u127 127),Z1368,Z1368⟩,⟨Z2180,Z6068,Z2180,Z2180⟩,⟨(R (R Z3235 u61 61) u64 64),Z6877,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4778,Z599,Z599⟩,⟨(R u1 Z1666 1),Z5600,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2409,Z6380,Z2409,Z2409⟩,⟨Z3534,Z7096,Z3534,Z3534⟩⟩,⟨⟨Z887,(R Z5061 u84 84),Z887,Z887⟩,⟨Z1833,Z5700,Z1833,Z1833⟩,⟨(R u116 Z2646 116),(R Z6546 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3727,(R Z7542 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z185,(R Z4163 u84 84),Z7820,Z185⟩,⟨(R u7 Z1145 7),(R Z5221 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R Z5864 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2960 121),Z6795,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z387,Z4624,Z387,Z387⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5450 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2255,Z6118,Z2255,Z2255⟩,⟨Z3327,Z6919,Z3327,Z3327⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4831,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1723,(R Z5628 u117 117),Z1723,Z1723⟩,⟨(R u16 Z2458 16),Z6418,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3579,(R Z7141 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z938,(R Z5096 u84 84),Z938,Z938⟩,⟨Z1885,Z5730,Z1885,Z1885⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6590,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3775,(R Z7592 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R Z7690 u28 28),(R u1 Z17 1)⟩,⟨(R u29 Z1032 29),(R (R Z5134 u84 84) u117 117),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1937,Z5768,Z1937,Z1937⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6654,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4324,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1199,(R Z5264 u117 117),Z1199,Z1199⟩,⟨(R u57 Z2089 57),Z5996,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6832,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z470,Z4701,Z470,Z470⟩,⟨Z1572,(R Z5484 u117 117),Z1572,Z1572⟩,⟨Z2325,Z6238,Z2325,Z2325⟩,⟨Z3388,(R Z6988 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4860,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1759,Z5657,Z1759,Z1759⟩,⟨(R u121 Z2535 121),Z6472,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R Z7349 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R Z7741 u28 28),(R u1 Z38 1)⟩,⟨Z1089,(R (R Z5156 u84 84) u127 127),Z1089,Z1089⟩,⟨Z1971,Z5818,Z1971,Z1971⟩,⟨(R u120 Z2858 120),Z6708,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4463,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),Z5292,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2141,Z6038,Z2141,Z2141⟩,⟨(R u126 Z3204 126),Z6857,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z4760 u84 84),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1639,(R (R Z5505 u117 117) u127 127),Z1639,Z1639⟩,⟨(R u62 Z2365 62),Z6354,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,Z7060,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z854 65),(R Z4888 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),Z5685,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2602 116),Z6514,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3692,(R Z7508 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4012,Z7777,(R u65 Z71 65)⟩,⟨Z1124,(R (R Z5186 u84 84) u127 127),Z1124,Z1124⟩,⟨(R u7 Z1997 7),Z5841,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6739,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4535,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u75 Z1373 75),Z5435,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2187,Z6076,Z2187,Z2187⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6889,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u29 Z615 29),Z4802,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u1 Z1678 1),(R Z5604 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2425,Z6390,Z2425,Z2425⟩,⟨Z3548,Z7112,Z3548,Z3548⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5066 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),(R Z5707 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2658,(R (R Z6554 u28 28) u108 108),Z2658,Z2658⟩,⟨Z3737,Z7549,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4172 u84 84),(R Z7827 u108 108),(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1158 71),Z5239,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2054 u56 56),Z5954,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2964 121),Z6800,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4636 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1461 29),Z5456,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2259,(R Z6130 u28 28),Z2259,Z2259⟩,⟨Z3339,Z6924,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4836,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1729,Z5633,Z1729,Z1729⟩,⟨(R u16 Z2467 16),Z6430,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3594,Z7147,Z3594,Z3594⟩⟩,⟨⟨Z956,(R Z5115 u84 84),Z956,Z956⟩,⟨Z1897,(R Z5734 u117 117),Z1897,Z1897⟩,⟨Z2726,Z6606,Z2726,Z2726⟩,⟨Z3782,Z7605,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z7705,(R u65 Z22 65)⟩,⟨Z1050,(R Z5140 u84 84),Z1050,Z1050⟩,⟨Z1949,(R Z5773 u127 127),Z1949,Z1949⟩,⟨(R u126 Z2818 126),Z6664,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z298 u78 78),Z4343,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1206 u56 56),Z5270,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2102 57),Z6004,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3120 u108 108),(R Z6839 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4715 u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1600 u93 93),Z5489,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2344,Z6252,Z2344,Z2344⟩,⟨Z3454,(R Z6995 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u16 Z783 16),(R Z4864 u117 117),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1763,(R Z5662 u127 127),Z1763,Z1763⟩,⟨(R u121 Z2548 121),Z6484,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,(R Z7356 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R Z7748 u28 28),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),(R (R Z5168 u84 84) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1975,Z5823,Z1975,Z1975⟩,⟨(R u120 Z2914 120),Z6719,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4468 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5297 u127 127),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨(R u126 Z3208 126),Z6862,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z561,(R (R Z4764 u84 84) u117 117),Z561,Z561⟩,⟨(R Z1653 u80 80),Z5590,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u126 Z2380 126),(R Z6362 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3512,(R Z7064 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u26 Z866 26),(R Z4893 u127 127),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1819,(R Z5689 u117 117),Z1819,Z1819⟩,⟨(R Z2634 u52 52),Z6524,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3706,Z7516,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4124 u84 84),Z7797,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,Z5210,Z1128,Z1128⟩,⟨(R u71 Z2013 71),(R Z5848 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),Z6743,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4564,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u75 Z1381 75),(R Z5439 u117 117),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z6086 u108 108),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩,⟨⟨(R Z651 u93 93),Z4807,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),Z5611,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2429,Z6402,Z2429,Z2429⟩,⟨Z3566,Z7123,Z3566,Z3566⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5071 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1854 116),Z5712,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2695 116),(R Z6566 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3750,Z7577,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4184 u84 84),(R Z7837 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5246 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2064 120),Z5968,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3019 57),Z6809,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4648 u127 127),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5462,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2264 u43 43),Z6138,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3353,(R Z6928 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4841,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1740,Z5638,Z1740,Z1740⟩,⟨Z2488,Z6438,Z2488,Z2488⟩,⟨Z3613,Z7158,Z3613,Z3613⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5120 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1919,Z5741,Z1919,Z1919⟩,⟨(R Z2741 u61 61),(R Z6616 u108 108),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3789,Z7613,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7714 u108 108),(R u65 Z30 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5146 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1954,(R Z5778 u127 127),Z1954,Z1954⟩,⟨Z2838,Z6678,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z308 7),(R Z4368 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1212 120),Z5275,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2117 121),Z6012,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3195 126),(R Z6843 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u75 Z522 75),(R Z4731 u127 127),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R Z1604 u127 127),Z5494,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2348,Z6268,Z2348,Z2348⟩,⟨Z3469,Z7016,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z823 1),Z4877,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z5667,Z1788,Z1788⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6496 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3668,Z7370,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R Z7753 u28 28),(R u65 Z63 65)⟩,⟨Z1105,(R Z5173 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z5828 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6725,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4488,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1362 u11 11) u25 25) u28 28),Z5305,(R (R (R Z1362 u11 11) u25 25) u28 28),(R (R (R Z1362 u11 11) u25 25) u28 28)⟩,⟨(R Z2160 u58 58),Z6058,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3231,Z6866,Z3231,Z3231⟩⟩,⟨⟨(R u75 Z575 75),Z4772,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R Z1657 u80 80),(R Z5594 u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u126 Z2391 126),Z6370,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3525,Z7088,Z3525,Z3525⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z4900 u117 117) u127 127),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1825,(R Z5694 u117 117),Z1825,Z1825⟩,⟨(R u116 Z2642 116),(R Z6536 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3713,(R Z7526 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z162,(R Z4143 u84 84),Z7802,Z162⟩,⟨(R u7 Z1137 7),Z5215,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z5856 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6770,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4584,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,Z5446,Z1427,Z1427⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6100,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3322,(R Z6897 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z657 14),Z4826,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1703 65),(R Z5616 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2438 107),(R Z6410 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3572,(R Z7132 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z924,(R Z5091 u84 84),Z924,Z924⟩,⟨(R u116 Z1863 116),Z5725,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6580,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3757,(R Z7588 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4203,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),Z5252,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2070 120),Z5980,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3031 57),(R Z6814 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z440,Z4668,Z440,Z440⟩,⟨(R u29 Z1554 29),Z5467,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2302,Z6148,Z2302,Z2302⟩,⟨Z3372,(R Z6949 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4847,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1749,Z5645,Z1749,Z1749⟩,⟨(R Z2504 u80 80),Z6450,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3619,Z7313,Z3619,Z3619⟩⟩,⟨⟨Z971,(R Z5125 u84 84),Z971,Z971⟩,⟨(R Z1923 u117 117),(R Z5748 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2772,Z6632,Z2772,Z2772⟩,⟨Z3805,(R Z7623 u108 108),Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40165 ok40165)
