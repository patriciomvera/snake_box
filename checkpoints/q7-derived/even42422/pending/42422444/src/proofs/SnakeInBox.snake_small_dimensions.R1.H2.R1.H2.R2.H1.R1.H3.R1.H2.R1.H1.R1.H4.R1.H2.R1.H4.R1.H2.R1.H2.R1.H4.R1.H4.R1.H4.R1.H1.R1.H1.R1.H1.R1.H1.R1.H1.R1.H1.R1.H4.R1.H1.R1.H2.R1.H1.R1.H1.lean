import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s18259 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13557497930) (lf 155653) (lf 155653)) (lf 16644571321) (lf 15504007363) (lf 3506557)) (node (node (lf 14161240211) (lf 7305703376888051138596) (lf 14161240211) (lf 14161240211)) (lf 15369609417) (lf 7449894987) (lf 136352864600136)) (node (lf 12819095707) (lf 5436465223) (lf 2040055) (lf 136353669906516)) (node (lf 97318390292645) (lf 991321) (lf 3195163) (lf 118757188632596))) (node (node (node (lf 1351813) (lf 127556905664586) (lf 1351813) (lf 1351813)) (lf 17114341567) (lf 9003074085041039229092) (lf 8412580074508629049372)) (node (node (lf 5972959253) (lf 1044939579503476798) (lf 5972959253) (lf 5972959253)) (lf 6912811079) (lf 15906480301) (lf 139652607492186)) (node (lf 1008911880453079196) (lf 53331750395977) (lf 136904835801273) (lf 16845537300)) (node (lf 7449485359) (lf 1794139) (lf 3162443) (lf 127553416003606))) (node (node (node (lf 918828892453707908) (lf 8560081960708442816524) (lf 918828892453707908) (lf 918828892453707908)) (lf 141300197744825) (lf 135805726941383) (lf 9371900838335818137628)) (node (lf 15944730714125) (lf 119311039013063) (lf 811091) (lf 123158187999296)) (node (lf 125905692565667) (lf 6107603027) (lf 2007229) (lf 16846274670)) (node (lf 4362477613) (lf 6510321749) (lf 3375457) (lf 114359947362336))) (node (node (node (lf 11879456909) (lf 891813891356016662) (lf 11879456909) (lf 11879456909)) (lf 5033746499) (lf 7047274569) (lf 139649520484396)) (node (lf 846764701413179532) (lf 119860459299010) (lf 1728691) (lf 136352864600136)) (node (lf 7046832165) (lf 1098997070630109332) (lf 17249067201) (lf 81373255860236)) (node (lf 16577454265) (lf 12986944728738600517712) (lf 3359091) (lf 114360350015526)))) (node (node (node (node (lf 1335443) (lf 15570763880) (lf 1335443) (lf 1335443)) (lf 172627486720026) (lf 13134604257418583777378) (lf 3506559)) (node (node (lf 117108525670547) (lf 101166076379172) (lf 117108525670547) (lf 117108525670547)) (lf 15369576581) (lf 1630363545496207402) (lf 126457528238156)) (node (lf 6509830173) (lf 7449731147) (lf 2039929) (lf 126458870415456)) (node (lf 130304007577765) (lf 8120901717) (lf 3227943) (lf 87970996813846))) (node (node (node (lf 9887797112474236461060) (lf 14496284760) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 17114325151) (lf 131407277777123) (lf 8043681221830785957916)) (node (node (lf 10404368998033204142098) (lf 1071984267011932264) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1035941177416278210) (lf 8523735087) (lf 139653010145376)) (node (lf 11208532131) (lf 123709085556937) (lf 9187586568371679461560) (lf 16845668388)) (node (lf 7449600047) (lf 12765570287955625001034) (lf 3424597) (lf 104463939911706))) (node (node (node (lf 1695889) (lf 828750302298767380) (lf 1695889) (lf 1695889)) (lf 106115557171361) (lf 9076870068535266394310) (lf 9371954881531346681884)) (node (lf 103914654638235) (lf 15638143177) (lf 2007267) (lf 139650862661696)) (node (lf 125355399856260) (lf 14295916691) (lf 69826975096895) (lf 1130491477735243802)) (node (lf 105564995961004) (lf 6241820701) (lf 3514795) (lf 91270471270436))) (node (node (node (lf 14027202705) (lf 909828290133966874) (lf 14027202705) (lf 14027202705)) (lf 1859779) (lf 8121032777) (lf 109962706092076)) (node (lf 4228128799) (lf 51132458688525) (lf 958549) (lf 116561923440716)) (node (lf 96218878664867) (lf 6375923735) (lf 3219847) (lf 12349177868)) (node (lf 12819259559) (lf 141302345375905) (lf 3424633) (lf 96768432144426)))) (node (node (node (node (lf 1089541) (lf 127556100358206) (lf 1089541) (lf 1089541)) (lf 12684992669) (lf 15638241507) (lf 8043555121041219354652)) (node (node (lf 116558702747794) (lf 7969786166841337839658) (lf 116558702747794) (lf 116558702747794)) (lf 15369674885) (lf 893029) (lf 125358553464916)) (node (lf 106113677910173) (lf 14027448523) (lf 1693419988130267224) (lf 139653278580836)) (node (lf 6936768500368374268044) (lf 136904298930389) (lf 3277119) (lf 96767089967126))) (node (node (node (lf 112711552868493) (lf 15972810846) (lf 112711552868493) (lf 112711552868493)) (lf 175926223028272) (lf 131407277777095) (lf 8043699236229295472668)) (node (lf 86871888846994) (lf 1646665) (lf 139654017630414) (lf 1884262)) (node (lf 11476983971) (lf 1008921229322191048) (lf 893021) (lf 2056376)) (node (lf 16040468655) (lf 137453652033738) (lf 3359067) (lf 10335535130))) (node (node (node (lf 113261375897744) (lf 828759098391920660) (lf 113261375897744) (lf 113261375897744)) (lf 141300197695649) (lf 9076870068535266164902) (lf 139648446742556)) (node (lf 88521223348365) (lf 50033081294923) (lf 2023651) (lf 9150503904843137646664)) (node (lf 11745419427) (lf 12544308438262711230546) (lf 1720444884563509310) (lf 1130500274633703462)) (node (lf 1466419) (lf 8523620447) (lf 3506533) (lf 108862657576996))) (node (node (node (lf 10134659219) (lf 8560262115688654241824) (lf 10134659219) (lf 10134659219)) (lf 14161633475) (lf 136904835899593) (lf 119858310889516)) (node (lf 6375596059) (lf 13758980237) (lf 8523817079) (lf 123158993305676)) (node (lf 11544125602) (lf 6510288981) (lf 3178765) (lf 90169885884436)) (node (lf 16577454231) (lf 1153045214162190496) (lf 3539321) (lf 11409276970)))) (node (node (node (node (lf 11074117765) (lf 13288325190) (lf 11074117765) (lf 11074117765)) (lf 8523341871) (lf 15906709733) (lf 125354795368476)) (node (node (lf 10604437650) (lf 1044936280431722544) (lf 10604437650) (lf 10604437650)) (lf 1026937276696379524) (lf 7315693613) (lf 139652204838996)) (node (lf 123705863938193) (lf 16040714443) (lf 136905775456441) (lf 139654620758136)) (node (lf 8707709974640019669132) (lf 136354476007636) (lf 3440961) (lf 111060741341206))) (node (node (node (lf 774704907479523460) (lf 7969759128750899150860) (lf 774704907479523460) (lf 774704907479523460)) (lf 106115691421873) (lf 128108608413863) (lf 9371864809538799108124)) (node (lf 119857371898002) (lf 57730333810761) (lf 1144045712428351662) (lf 112163071557696)) (node (lf 15235113123) (lf 1008921229322158224) (lf 2056381) (lf 16846028880)) (node (lf 12819226791) (lf 6510321755) (lf 3162463) (lf 96767761055776))) (node (node (node (lf 3288604689) (lf 1044916484390502420) (lf 3288604689) (lf 3288604689)) (lf 9445602264933595545760) (lf 57731273498697) (lf 116559775957036)) (node (lf 720662262378037388) (lf 120410416439491) (lf 2056403) (lf 8486529204579442917448)) (node (lf 126455515504802) (lf 14564368595) (lf 1153061709118619838) (lf 138001460740158)) (node (lf 12416606375) (lf 1843297) (lf 3441003) (lf 127554355527716))) (node (node (node (lf 10403111059) (lf 828753601907441700) (lf 10403111059) (lf 10403111059)) (lf 14295867587) (lf 136355080093896) (lf 139649520484396)) (node (lf 10805829787) (lf 15906480269) (lf 1040503) (lf 139651667968076)) (node (lf 26941055131661) (lf 8120967257) (lf 3244303) (lf 104463537258516)) (node (lf 1107986675349635222) (lf 843875) (lf 3391869) (lf 118759067680816))))) (node (node (node (node (node (lf 1204357) (lf 13960151120) (lf 1204357) (lf 1204357)) (lf 4228276267) (lf 15504007331) (lf 3359103)) (node (node (lf 7748434236364146507923) (lf 7969786163542802956324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 13758963845) (lf 7449698347) (lf 116561923440716)) (node (lf 12819095703) (lf 7449747535) (lf 17114783975) (lf 139652204838996)) (node (lf 97318390292621) (lf 66526963769429) (lf 3326235) (lf 9932881940))) (node (node (node (lf 1155085) (lf 118761215164496) (lf 1155085) (lf 1155085)) (lf 140200686117039) (lf 1892455) (lf 105563585773596)) (node (node (lf 153937533730836) (lf 972886383511928902) (lf 153937533730836) (lf 153937533730836)) (lf 12027736546106405347394) (lf 130307430383788) (lf 125359358771296)) (node (lf 1008911880453079184) (lf 114912858317001) (lf 9445854497302812360920) (lf 16845553686)) (node (lf 4228243499) (lf 52233044189259) (lf 3195211) (lf 130851950936086))) (node (node (node (lf 1216014783430770704) (lf 936849886958714892) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 106115691323553) (lf 135805726941351) (lf 119857237147676)) (node (lf 18143888187405) (lf 128107132035271) (lf 811059) (lf 9371954901322555981888)) (node (lf 125905692565637) (lf 745555) (lf 1941693) (lf 1130488178931875862)) (node (lf 106114751783085) (lf 6510321741) (lf 3408225) (lf 118757993938976))) (node (node (node (lf 14026940557) (lf 909828289865531414) (lf 14026940557) (lf 14026940557)) (lf 1630403) (lf 66527500738633) (lf 8043645201829859950636)) (node (lf 1302559) (lf 119860593516738) (lf 9224480056518695862450) (lf 139651399532616)) (node (lf 1400875) (lf 6376071239) (lf 17249018081) (lf 90169349013516)) (node (lf 12416508055) (lf 12986944728738600517664) (lf 3252619) (lf 118758396592166)))) (node (node (node (node (lf 1597587) (lf 15973417070) (lf 1597587) (lf 1597587)) (lf 172627486654490) (lf 107598678076773038304280612) (lf 3539327)) (node (node (lf 117108525670533) (lf 1044936279626416164) (lf 117108525670533) (lf 117108525670533)) (lf 15369674957) (lf 1630363545496010794) (lf 1671244)) (node (lf 53330676293661) (lf 6375989319) (lf 13872496543863466164312) (lf 139653010145376)) (node (lf 130304007577741) (lf 6510288969) (lf 3391789) (lf 90170020102166))) (node (node (node (lf 9887797121270329483268) (lf 127557845188696) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1144019871287591070) (lf 128108608643271) (lf 8265042150715703230492)) (node (node (lf 87421711769747) (lf 972886377472131142) (lf 87421711769747) (lf 87421711769747)) (lf 126457260597442) (lf 13503584176538181550126) (lf 1867876)) (node (lf 11476967587) (lf 114912724066449) (lf 9445854496202495295672) (lf 16845684774)) (node (lf 11879702699) (lf 12765570287955625000986) (lf 3490133) (lf 108861986488346))) (node (node (node (lf 1433759) (lf 6272631656766815633428) (lf 1433759) (lf 1433759)) (lf 106115557105825) (lf 9076870068535266394278) (lf 125354795368476)) (node (lf 86322065875085) (lf 128107668971721) (lf 2007251) (lf 8043699260418551283784)) (node (lf 1026915284114751620) (lf 14698569923) (lf 69826438225983) (lf 1130507970409906202)) (node (lf 97318457409680) (lf 6241755165) (lf 3391845) (lf 93469494558756))) (node (node (node (lf 1812111379) (lf 1044936279357980704) (lf 1812111379) (lf 1812111379)) (lf 13624729795) (lf 136904835916005) (lf 8043699245025388494892)) (node (lf 6375612447) (lf 14027432139) (lf 2040053) (lf 9371900864724097204300)) (node (lf 95669055742114) (lf 12618104422856315781190) (lf 3252619) (lf 82473304375316)) (node (lf 12819259543) (lf 140752589619408) (lf 3449251) (lf 12349423658)))) (node (node (node (node (lf 1409392645) (lf 111063962566726) (lf 1409392645) (lf 1409392645)) (lf 105565801250972) (lf 128108474425509) (lf 105563585773596)) (node (node (lf 116558232961156) (lf 8560081977201117233194) (lf 116558232961156) (lf 116558232961156)) (lf 1026937276964864194) (lf 893005) (lf 126458065109076)) (node (lf 123705863954589) (lf 14027448519) (lf 141303956300009) (lf 136354877866086)) (node (lf 8707709976289488486564) (lf 136903762026697) (lf 3350935) (lf 12349259798))) (node (node (node (lf 95118293049477) (lf 7969732107153134878732) (lf 95118293049477) (lf 95118293049477)) (lf 175926223028256) (lf 131407277777063) (lf 8265060165114212745244)) (node (lf 981871590655615122) (lf 48933703852103) (lf 139654017630382) (lf 2031736)) (node (lf 12013854883) (lf 8265082710607389065360) (lf 208914994790492) (lf 16845881406)) (node (lf 11745452199) (lf 137453652033690) (lf 3391835) (lf 127553684439066))) (node (node (node (lf 2214731789) (lf 891813891221798932) (lf 2214731789) (lf 2214731789)) (lf 141300197630113) (lf 9076870067985174806694) (lf 105564659515436)) (node (lf 103914654638229) (lf 6107537483) (lf 2023635) (lf 8265096218100487585864)) (node (lf 127005338427555) (lf 102762974726248130400632852) (lf 141304358887615) (lf 1130512369530224682)) (node (lf 1466531) (lf 8523604059) (lf 3539301) (lf 114360215797796))) (node (node (node (lf 10403094675) (lf 8781623044573571514400) (lf 10403094675) (lf 10403094675)) (lf 15235375299) (lf 136355080093924) (lf 123156845821996)) (node (lf 4228112407) (lf 15906513101) (lf 8121147495) (lf 125358016593996)) (node (lf 11678343330) (lf 8120901717) (lf 3195149) (lf 91269397528596)) (node (lf 855785096216887446) (lf 1859683) (lf 3187075) (lf 12349472816)))) (node (node (node (node (lf 1155205) (lf 127556637229126) (lf 1155205) (lf 1155205)) (lf 11732696719620923834398) (lf 130307766132901) (lf 1277980)) (node (node (lf 2214780949) (lf 7969885249331675054128) (lf 2214780949) (lf 2214780949)) (lf 1026937276964814980) (lf 7315497005) (lf 123159932829786)) (node (lf 123708011454621) (lf 16040714439) (lf 141303956185305) (lf 2056309)) (node (lf 8707709976289488437388) (lf 136354006204616) (lf 3522881) (lf 114359276273686))) (node (node (node (lf 918820095555379332) (lf 8560054939110678544396) (lf 918820095555379332) (lf 918820095555379332)) (lf 106115691421857) (lf 131407143526599) (lf 8043735265026314502172)) (node (lf 1286173) (lf 14027399367) (lf 1144045712428351662) (lf 116561118134336)) (node (lf 8338730055520019054755) (lf 1008921229187940496) (lf 2105589) (lf 16846094424)) (node (lf 16040452263) (lf 6241869909) (lf 3277151) (lf 12349341728))) (node (node (node (lf 5436088337) (lf 7305703369191469744150) (lf 5436088337) (lf 5436088337)) (lf 9445602264933595480224) (lf 7047274597) (lf 123156845821996)) (node (lf 846764701413228692) (lf 981897982156300482) (lf 2056371) (lf 125357748158536)) (node (lf 3288653861) (lf 119311307530389) (lf 1148555360443678910) (lf 1130514570432561222)) (node (lf 12416606359) (lf 53332690018385) (lf 3285391) (lf 96768163708966))) (node (node (node (lf 12013723795) (lf 7969759141945038684196) (lf 12013723795) (lf 12013723795)) (lf 15369609411) (lf 136355080077512) (lf 125357211287616)) (node (lf 10805829783) (lf 1062963875027697804) (lf 974951) (lf 8265123246295321624660)) (node (lf 24741897609229) (lf 794713) (lf 3260687) (lf 108861583835156)) (node (lf 1107989974287171734) (lf 15504023779) (lf 3416479) (lf 127555160834096))))) (node (node (node (node (node (lf 1335429) (lf 14497022040) (lf 1335429) (lf 1335429)) (lf 4228210715) (lf 1035953273856082082) (lf 3383707)) (node (node (lf 1220629) (lf 8560081973902582349860) (lf 1220629) (lf 1220629)) (lf 15369674953) (lf 6644391979) (lf 119860458373196)) (node (lf 1318945) (lf 5302214727) (lf 2089207) (lf 9371981937213971415130)) (node (lf 95119232770189) (lf 6510288981) (lf 3178785) (lf 127553281785876))) (node (node (node (lf 42334217805837) (lf 13959413840) (lf 42334217805837) (lf 42334217805837)) (lf 140200686117023) (lf 61029808136231) (lf 9371810766343270563868)) (node (node (lf 1269787) (lf 1044953873154637912) (lf 1269787) (lf 1269787)) (lf 127007083520195) (lf 1957999) (lf 126458870415456)) (node (lf 1008911880453062800) (lf 123709085573325) (lf 9445854497302812360888) (lf 16845586458)) (node (lf 4228243495) (lf 52232909905995) (lf 3375445) (lf 87971265249306))) (node (node (node (lf 1302673) (lf 1044936278015803404) (lf 1302673) (lf 1302673)) (lf 141300197744817) (lf 131407143297191) (lf 9371927859933582409756)) (node (lf 88521223397525) (lf 14564335817) (lf 13651122103079349665842) (lf 125357211287616)) (node (lf 94569074278532) (lf 14698586323) (lf 1153058959936815292) (lf 1130491477466808342)) (node (lf 106114751766673) (lf 6510321693) (lf 3440993) (lf 10738188320))) (node (node (node (lf 11879587985) (lf 7969903249436533407766) (lf 11879587985) (lf 11879587985)) (lf 1663171) (lf 8121032805) (lf 105564659515436)) (node (lf 2214846491) (lf 1679437) (lf 991349) (lf 8043735291414593568844)) (node (lf 3154485291) (lf 6376071191) (lf 17249018049) (lf 93467883945996)) (node (lf 16577405095) (lf 12986944728738600452128) (lf 3375481) (lf 11140841510)))) (node (node (node (node (lf 1597603) (lf 118760007204926) (lf 1597603) (lf 1597603)) (lf 12953559213) (lf 13134604257418382426148) (lf 94568469331996)) (node (node (lf 85771907383428) (lf 828759099599880230) (lf 85771907383428) (lf 85771907383428)) (lf 14295867525) (lf 1630362445313294378) (lf 136353133035596)) (node (lf 6510092321) (lf 7449731143) (lf 1693419988264583272) (lf 126459138850916)) (node (lf 103915460010125) (lf 8120967257) (lf 3359035) (lf 91269531746326))) (node (node (node (lf 95118293082253) (lf 130856380121176) (lf 95118293082253) (lf 95118293082253)) (lf 1581121) (lf 128108608643239) (lf 109961632350236)) (node (node (lf 120407194837147) (lf 8781695132953935151192) (lf 120407194837147) (lf 120407194837147)) (lf 126457663258823) (lf 140203773452495) (lf 136354743648356)) (node (lf 12013838499) (lf 123709085556881) (lf 2089211) (lf 16845717546)) (node (lf 11879702695) (lf 12765561280206010400794) (lf 3424599) (lf 111061009776666))) (node (node (node (lf 1695903) (lf 6493992585651732906004) (lf 1695903) (lf 1695903)) (lf 106115288670369) (lf 8781695141208057757862) (lf 126454307012636)) (node (lf 103914386186389) (lf 1044953874766045382) (lf 2007219) (lf 8265060189303468556360)) (node (lf 125355869642884) (lf 14698569875) (lf 1720444884563640414) (lf 137999044821018)) (node (lf 105564995960976) (lf 6510338139) (lf 3424613) (lf 96768029491236))) (node (node (node (lf 3422724115) (lf 8560181050895361425440) (lf 3422724115) (lf 3422724115)) (lf 14161600707) (lf 128108608659657) (lf 112161729380396)) (node (lf 2080595991) (lf 114912724082829) (lf 2007269) (lf 8265123241897275113548)) (node (lf 95669055742114) (lf 12618104422856315781142) (lf 3514795) (lf 84672327663636)) (node (lf 12013854871) (lf 140752589619360) (lf 3473785) (lf 111062083518506)))) (node (node (node (node (lf 2483134469) (lf 114362497499206) (lf 2483134469) (lf 2483134469)) (lf 1564735) (lf 15906676963) (lf 112160655638556)) (node (node (lf 116558702747780) (lf 936849889374634032) (lf 116558702747780) (lf 116558702747780)) (lf 954875284611940484) (lf 892973) (lf 1736788)) (node (lf 123708011454623) (lf 16040730831) (lf 141303956299961) (lf 139653412798566)) (node (lf 8707655931444491223180) (lf 136904298930377) (lf 3375425) (lf 104463671476246))) (node (node (node (lf 112711552835717) (lf 8560027917512914272268) (lf 112711552835717) (lf 112711552835717)) (lf 175926222913568) (lf 135805324288199) (lf 112160655638556)) (node (lf 119857371906203) (lf 57729796874311) (lf 131407076245678) (lf 2080894)) (node (lf 15235080355) (lf 941365585509941392) (lf 2105595) (lf 16845946950)) (node (lf 12819226795) (lf 137453651968154) (lf 3440987) (lf 90170691190816))) (node (node (node (lf 3288473613) (lf 8560181044298291658772) (lf 3288473613) (lf 3288473613)) (lf 7121298999747529801888) (lf 1908841) (lf 109962706092076)) (node (lf 103914654638221) (lf 12175256455500821782594) (lf 2023603) (lf 116561655005256)) (node (lf 15503515811) (lf 12544308436063486623764) (lf 1153061709118619886) (lf 1130514568553513002)) (node (lf 1466515) (lf 8523603999) (lf 3457383) (lf 118758262374436))) (node (node (node (lf 12013707411) (lf 1044923081460269088) (lf 12013707411) (lf 12013707411)) (lf 14295834819) (lf 128108541542600) (lf 125355869110316)) (node (lf 6375596055) (lf 14027432077) (lf 991351) (lf 126457528238156)) (node (lf 1417261) (lf 729173) (lf 3162383) (lf 96766955749396)) (node (lf 1107989974287270054) (lf 6913040483) (lf 3219847) (lf 108863462883376)))) (node (node (node (node (lf 11074183301) (lf 114362765934666) (lf 11074183301) (lf 11074183301)) (lf 12953575599) (lf 15638241445) (lf 136349911810076)) (node (node (lf 5972877333) (lf 891809489551409200) (lf 5972877333) (lf 5972877333)) (lf 1026937276964864132) (lf 15906676941) (lf 1785946)) (node (lf 864779649745649808) (lf 1071971074416656582) (lf 141303956185273) (lf 16845471756)) (node (lf 1433647) (lf 136354476007624) (lf 3547567) (lf 118757322850326))) (node (node (node (lf 918828891648401540) (lf 828759097855049740) (lf 918828891648401540) (lf 918828891648401540)) (lf 106115691389105) (lf 131407143526567) (lf 8265096193911231774748)) (node (lf 18143888236565) (lf 14564270279) (lf 974947) (lf 9371927879724791709760)) (node (lf 1351717) (lf 1728595) (lf 2105581) (lf 2056286)) (node (lf 16040583343) (lf 6241869901) (lf 3318163) (lf 108862389141536))) (node (node (node (lf 5436219409) (lf 7969786155846221561878) (lf 5436219409) (lf 5436219409)) (lf 9445602264933327044768) (lf 66527500755017) (lf 1409068)) (node (lf 846764701413228684) (lf 113263389532354) (lf 1859795) (lf 9150611991234194735176)) (node (lf 7046750245) (lf 14295916693) (lf 17249067257) (lf 1130517868967493702)) (node (lf 12819308711) (lf 53332689952801) (lf 3309935) (lf 12349390886))) (node (node (node (lf 14161207443) (lf 8560054952304818077732) (lf 14161207443) (lf 14161207443)) (lf 15369674947) (lf 7449976875) (lf 1572928)) (node (lf 12819112095) (lf 1695823) (lf 17114800375) (lf 123159530176596)) (node (lf 26941055082509) (lf 8120901705) (lf 3293455) (lf 111060607123476)) (node (lf 1107989973884518550) (lf 15369789635) (lf 3441021) (lf 12752191550))))) (node (node (node (node (node (lf 1597573) (lf 1507422) (lf 1597573) (lf 1597573)) (lf 172627486720042) (lf 1876069) (lf 3408255)) (node (node (lf 5704491029) (lf 891813892295540772) (lf 5704491029) (lf 5704491029)) (lf 14295834757) (lf 1630363545496207434) (lf 123158993305676)) (node (lf 4362346525) (lf 6375989323) (lf 2023655) (lf 125359358771296)) (node (lf 97318390243469) (lf 5973385289) (lf 3211553) (lf 84672461881366))) (node (node (node (lf 9887652997286160605188) (lf 127557308317776) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 17114325167) (lf 108203214782563847118798918) (lf 7527172387765978988572)) (node (node (lf 6107144219) (lf 127555697705054) (lf 6107144219) (lf 6107144219)) (lf 113263121064130) (lf 8523735143) (lf 1835104)) (node (lf 2886000675) (lf 123709085573321) (lf 9445854497302812229816) (lf 16845635616)) (node (lf 7449468967) (lf 52232909840411) (lf 3391829) (lf 12349292570))) (node (node (node (lf 1433745) (lf 8559964871516177481748) (lf 1433745) (lf 1433745)) (lf 106115557171377) (lf 135805189808295) (lf 8412724189696705167388)) (node (lf 88521223397517) (lf 15638077641) (lf 2023669) (lf 126456722931776)) (node (lf 125355869642914) (lf 14295916739) (lf 2089087) (lf 137998776385558)) (node (lf 864788446912544912) (lf 6241820749) (lf 3490145) (lf 127554087092256))) (node (node (node (lf 14027071633) (lf 8560199059796312801302) (lf 14027071633) (lf 14027071633)) (lf 1728707) (lf 7047258185) (lf 9371810775139363586092)) (node (lf 2214846487) (lf 44535388921869) (lf 958565) (lf 8265096220299510841420)) (node (lf 368683) (lf 5973270551) (lf 17248821441) (lf 96766418878476)) (node (lf 16577405079) (lf 123709622460577) (lf 3408249) (lf 127554489745446)))) (node (node (node (node (lf 106663500726404) (lf 12751454270) (lf 106663500726404) (lf 106663500726404)) (lf 12953559197) (lf 13134604257418583777316) (lf 7527046286976412385308)) (node (node (lf 954848892909928580) (lf 1044936279760633894) (lf 954848892909928580) (lf 954848892909928580)) (lf 15369609349) (lf 1941613) (lf 139651667968076)) (node (lf 87046201075363972919820304) (lf 7449862223) (lf 1693419988264583256) (lf 136354743648356)) (node (lf 130303739076749) (lf 123709622493385) (lf 3391803) (lf 93468555034646))) (node (node (node (lf 112710479126669) (lf 15570108510) (lf 112710479126669) (lf 112710479126669)) (lf 35738356162593) (lf 135805726957799) (lf 7822338307344378200092)) (node (lf 120407060603027) (lf 126457663250626) (lf 140203773452463) (lf 139653278580836)) (node (lf 15235063971) (lf 123709085524113) (lf 2056411) (lf 16845766704)) (node (lf 12819243183) (lf 120410684874907) (lf 3490135) (lf 114359544709146))) (node (node (node (lf 1695919) (lf 6494019607249497178132) (lf 1695919) (lf 1695919)) (lf 141300197695665) (lf 9076843046387410583718) (lf 136349911810076)) (node (lf 103914386186381) (lf 1663051) (lf 2056439) (lf 112163608428616)) (node (lf 1324114368627269666) (lf 981901281160872082) (lf 1720444884563640382) (lf 972865488294707232)) (node (lf 105564995944592) (lf 69825498701915) (lf 3457381) (lf 12349374500))) (node (node (node (lf 3422773267) (lf 972865486751203360) (lf 3422773267) (lf 3422773267)) (lf 15235342531) (lf 136904835915977) (lf 116559775957036)) (node (lf 4228112411) (lf 15906480331) (lf 2007253) (lf 119860458373196)) (node (lf 11678351531) (lf 1777753) (lf 3383707) (lf 87970862596116)) (node (lf 12819161239) (lf 140752589553824) (lf 3506553) (lf 118758665027626)))) (node (node (node (node (lf 10000375941) (lf 118760544075846) (lf 10000375941) (lf 10000375941)) (lf 8523358271) (lf 15369789605) (lf 123155772080156)) (node (node (lf 10671546515) (lf 101166881685552) (lf 10671546515) (lf 10671546515)) (lf 1026932878649868420) (lf 7315693645) (lf 136353669906516)) (node (lf 106113677893777) (lf 13893198023) (lf 136905775456473) (lf 9372063008604333998182)) (node (lf 8707709976289488486540) (lf 123159866671304) (lf 3408193) (lf 108861718052886))) (node (node (node (lf 112711552966797) (lf 7453250294686092181516) (lf 112711552966797) (lf 112711552966797)) (lf 106115691421881) (lf 135805324288167) (lf 9150503880653881835548)) (node (lf 119857237680274) (lf 57730333745223) (lf 139654017433774) (lf 109964048269376)) (node (lf 12013887651) (lf 1008921229322190992) (lf 2056429) (lf 16845979722)) (node (lf 16040452267) (lf 1126020317460381850) (lf 3490139) (lf 91270202834976))) (node (node (node (lf 5435957261) (lf 8560262109091584475156) (lf 5435957261) (lf 5435957261)) (lf 9445602264933595545776) (lf 66527500755045) (lf 112161729380396)) (node (lf 103914386137229) (lf 120410416455883) (lf 2056419) (lf 9150566955237920948296)) (node (lf 15503581351) (lf 12544308438262509879316) (lf 9445881521099734106302) (lf 138001058758704)) (node (lf 12819308723) (lf 105785658228184424664121374) (lf 3391851) (lf 11006623780))) (node (node (node (lf 14161191059) (lf 1071944679627145248) (lf 14161191059) (lf 14161191059)) (lf 15369576643) (lf 1117020816129425608) (lf 126455380754476)) (node (lf 6375858207) (lf 130306155323533) (lf 8523800679) (lf 136353133035596)) (node (lf 26941055131685) (lf 6510288969) (lf 3211535) (lf 12349243412)) (node (lf 1107989974287270038) (lf 827491) (lf 3375485) (lf 114361021104176)))) (node (node (node (node (lf 1220741) (lf 13556760650) (lf 1220741) (lf 1220741)) (lf 12953575583) (lf 15906676901) (lf 139648446742556)) (node (node (lf 5972959255) (lf 972874282844225584) (lf 5972959255) (lf 5972959255)) (lf 5302198343) (lf 15906676909) (lf 136354072559706)) (node (lf 1008894837821505680) (lf 1712209) (lf 141303956054201) (lf 9933070356)) (node (lf 4228259887) (lf 1117015867454554312) (lf 3227975) (lf 10067099670))) (node (node (node (lf 918828892453732493) (lf 7969786150348663422988) (lf 918828892453732493) (lf 918828892453732493)) (lf 106115691389089) (lf 127008828350631) (lf 116558702215196)) (node (lf 18143888236557) (lf 15638012103) (lf 974931) (lf 8412724209487914467392)) (node (lf 6778363941) (lf 696403) (lf 2105533) (lf 16846225512)) (node (lf 1450033) (lf 6241869853) (lf 3342687) (lf 111061412429856))) (node (node (node (lf 10805715085) (lf 792716004097916950) (lf 10805715085) (lf 10805715085)) (lf 9445602263833815416992) (lf 8121032807) (lf 136350985551916)) (node (lf 846763051944411276) (lf 119860593524939) (lf 1859763) (lf 126457259802696)) (node (lf 7046832167) (lf 14564368533) (lf 17249067233) (lf 1130517869235929162)) (node (lf 12819308695) (lf 53332555800657) (lf 3482023) (lf 108862791794726))) (node (node (node (lf 12013756563) (lf 828759099465662500) (lf 12013756563) (lf 12013756563)) (lf 14295867593) (lf 7315480619) (lf 1638472)) (node (lf 10671579287) (lf 5436465227) (lf 16712130791) (lf 126458065109076)) (node (lf 11068532859376786292772) (lf 729161) (lf 3424537) (lf 114359142055956)) (node (lf 16711688377) (lf 15369789603) (lf 3473789) (lf 13289062470))))))
set_option maxRecDepth 524288 in
private def p18259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc243a880ef09b6133c1d3854b03fa03ec186805f023a048c05d80d107b21c841eb806b0b7e02a42c98582861b0c3449480470086048c2bd83d90bb616ec1eb421b8e6e058c18081810e561d04397822d04360614493421b86121cbc3a880ef0e7a24a42a580430af6176c2c8821a8747058c39785350a72058c12d83010a5e14b43a087270ad61cf4117854b0d790c3629c8537123205ba180c163030206dc0b9812b05cf1cbc493872a834b01344b44181840a1cb20b1c7250e661cdc26d84cf03fa058c0c080fb0a721d0439e8727040a1cb44ad80dd12d61c720c0c7250e66058c3a681ab02de05d44ad818101de0b9c18081a50e6d0c06034831300a106963a0830903490b9e0b184cf09ae114c297852d0e561d0439a856b0e0a1cf20b1c74d05ce0c6c0b1873285cf06ac1864163874616f43a681ab02de05d44ad818102c60c0439b81a58e561ce4394871d034a005417380570057167c01543a38eb215f43a542038a92080c1d1474d8e5a1c94102873280b71c9c02d8738874b06c40e643a3874a0e8c461474780c603822eec745121916f618a87548afb03cc07b87470e8a1d32255c0430afa16f42ee854b09551c162a584250e091d6607780f10eb125ae05f896a8b4717d42d14967835601424acc0610eb91d7e29782e28ebb06b4028475b8376259a3aac52d12b11d4e024804f03950c06180875b0ea60bfc4b9875c86030c14180875512e61d7a3a8c19f034a1d424adc1ab12b525de02481cc92eb0c6425b4973862a14b44b8c1b7096d25be1af839692db011402581ca92d714bc296854b074e19124b3c52d12cd15d62ba804292d3012c25b4967888a12ea4b2c099020607d20c0c12b0301258e027833892c301c44ae495f8256065a4aec0fb0131256e0c1816e92b306c425b459f8b3e010a0c2c019030a04ac0a24181830205c24abc1dd04b524c6498873a92ab00840a243ab87720d0c1e683aa9277019449d4953820225460d7822a92771d1426d84cf122a24ec0fe494f8096250a497c4e5125d2536480807301c1252e0e08234929302e407c80e0928f085c1184945835605ca2c7c5fb0b1d250e02281cc928301940e6493f862624f613182a6927706b40e649398bd2166249bc131036605ca49ac50d126714cc2f385fb0bf124c6391809f0e4d15b62b685aa86770cec1f1492f89e214322d9c5fb0b6524b616183349247027439045e98bd617a248fc915122d16be2d785c90c11169e2fd85a6921b136c26781fc91e713e41e885508e9305c40b78009009624023a2c0ff12191d0e2978073019602da301c52d037a162618a84b68af3181430188f281c7038c398456b919a1c92241c31500a1038e0718922861b14b425b41a180e6243a076c049096d038e07181bd122203b40ef89270e4e1c8c00e814d81361c82076c15f124e1cfc20e814c81c7049c07180ed03be068448080090006051449341a18e921d0c072874481db049c3a0890b03be2444027872d0906038c29787230e6e03b4171872500162402093c1bf024d053e13282e2824f1d0418687411246247c02c81a1125a1cb402185790ad6162409381a10906053c492492d836a05bc48b8185124d247e49187410e4e247c186c309061a249248fc911036a068449682cf123e010c2bc856b0b121cb44928127029f10940a7492d8e6e24440da892b89061cb2494c0550e39249e0ad8728924b14bc39b88e70e69248e48e872a8b1b18142c6491f80aa247c176871c8e93039c0768748924317d42b948c3898a14cc46185e08adf15bc2a845e38236097a2cfc5750be615c2176c31105d90a8e02182a30af2178c2cf42ed8a5e0bb248fc05d0e7124760ee87309237031c48945818bea160248bc5390a6e065c0cd81b5122d24660cd8917825605ca2b4c0a90b0215a42bb8042922b03f429681af048608aa489c52f0169244629680fd047e08aa487c10112010bb617682de8baf17ec2eb490d8a5e2422485c1b502dd051e0a380050299242603c80b8920f04a40ac490584c60aaa481c007001a05122b7c6030ade17de2fb8532920314bc05c4135809a08aa099c133026a138a47fc4eb072611bc291456d8ada17ba47ec4ef0a8923ee1e2810907c523ce278855087cb14cc1f288f30bf123e628084eb0aca07fc29348f791b2003a47ac5a711e717ec2e1450f89ca143a2d4c5eb0b5123c629684fd0aad16962d285b18c0a16c2477c4e311db0024005840482d706d40b545c5836605b219dc5e90bd61712198c33100920cea475c55d0a4923a6001800b0529239e18b826b05c52396038808c856f0adc41182b5102d14ae2b1852a856f0ae441382b71029238e046800902912386296856111bf08342a2481b8092013408f42b985720acc40d48dd862e0aa421ac42b086a138a46dc5330b9a17ac2fe48d9825a04bc27148d7862e0a9a46ac077069d16e627f8528824b17cc2dc4121824a011409048d389d613f429348d180ca09340e648cf836212e21f4c3e90a89233639b83a70e79232613288c891970c4c15d826305512326175831105b5231e1088544918b083c2a248c38c0a17da460c1b702dd22fe2f385cb8bf6172a45ec4a10a8922ee193832f00a122e62f288b78c0a180a45ac081016522ce1bc83730df922c61a38349001d22be1dc83cd06860ea2285c4e50a15) (ReplayFast.packedGroup 6 0xe4417f491988b604fc24c891893fb0024001814892fb137c227471789c207e2318c3bb0c611b7624984910de518c61e483c70c6113ee27d84f509f21c5a15cc827057220aa36cc6dd12fa1b62181c345076500ae02b8303005527ee27182690b8b100c00744b382621712258c4b1009e12ca4fcc01b007127de08f88df023927d624b84088f330e9c3cc49f387760d041a849f185f627be1d982e293db0d3c27149eb93be0d824f4c0d50a89178604d8796849f093c2f0456d8ada14424f3c4f50a1d2796488804293c7159c2a2824907d927863ff88050566200a3fdc4fd07691f9e1fd842088a31fec3f3444d88a2134422649df89a613840fe49dd84c20b522e1c33f06aa169c2e183c107c514a627e8528932f14040ff899693b7127c2a249d9867e0d424ebc15b0ff127563c8809d0ee9274e04d879293a31e6c04d877e939f12dc22849cd8462182e2be860a8ff7056c3fd4929842224a24e5c7b702be1ee24e4c3fb089d271e07f8098938b10e448349c3809a0124091427384e6138a4e0c075137f001404649bd84ca007c00749bb803e0a5c14d835f059926e6086874d8e9a14424dbc211136b03740708073017126ce18c827305b926c63a583ee935f00bc17d49ad8abe0eda4d5c14f05f526a6281847e91bf159c46f49a78a0211d41da49a587ee10224c7c5050442263a4d1c52d0e8226860de84b2898313c4285440d898210324cfc211094200dc0cb499d84ee0a2400740e9800603a24cdc01b0081266627f89978aca0c324b5c96b07c526560b384889327059c2454991867e0d5a4c7c561076d263621484e2931715542ac84088b5316a42a448e391c60d420d9c1b3026205624c4c1ad120d17de00d803c8b1b12540b385f70b1a081a29dc53b0a6a04de09b813909c5071e032824d038d0c1e1838574930f01944c2c0fd00a1260e177854493030ecc464497f88c61b7a4bec45d08ae1b6a2bcc5790bc925ee45f850c92f300840f84973803a024a4b5c57b0a6525a6010800e9287157c23f493b880224ae28384e2839f062c030803c8393073c02381c8925300dc07049278d66246e23286aa8e430854390491987ea102a489c33f06e20d4a486c3d111e60f8c2bd860891ff15942a2409580e602c2048c095000602422ecc39111ad0a762c885d885270a4c003829c91d70bac19848e38ae614ca46ec3b907c5235e1a2836091a7085c10543e18b860f82461c3ff001d16a62d48352917b13c4287422f89da08ba3adc3ff07fa003a3acc38306a11d561a283a28ea3134c1d143ad87760eb23a6c93904651d2e08c811300a11d0e1b9872c8e6f085411947339266142a396c9330a1d1c8608282588e370c6425a43ad86820eb2382c05f00a11af600181448ccf098c15e82a68cc7006c01d4605803a0522300c315096917fe07f8079016117f60d781ca8bf701cc07c80c5016117e605880b501020e8a220c1cb009e0cd221dc3e9024109be21d844109c509b6137826d09c517d613482948497094c12585448be701a40e645eb801202322f0c2470a89177e0d881c68bbb06c40e545db809604722eac0690669173e12181af1281173607e811c83e309a414c41eb83e207ac27145c9801a05220c6c18f031a1512120c2410a89171e00682968b7f06f425c45bb84c60aba0cac31b055906460ca85430321154e0de8553045516e600c805f031a035401c45b7883a051a2d6c06305ea00f22d5c263053109a6134826709c516862ae88d283f701c404c41f383e613540fd459f84d6237215bc455056d167600e88e28b3700740a2440d89ce10321aac4e906a90d5e274835686a713a41a9450d89ca1432288c4e50a210d462748350881f139c207440989ce1022205c4e70815164e2f585ac8aff17ac2bf45918bd617322abc5fb0aad162e2fd858a8aeb17cc2ba45838be616822bec59d0b3515ee2e485c68aef17242db45738b9216aa2adc5df0ba915662ef85ce898b181426245338c0214ca2abc5f90a6515562ff85328a9317f429944c58bc21312295c4ff11fd14a627588ea8a4f13ac295452589d616e2210c4ed0841148e296855a890b14b42ab447f8a5a15521dbc52d0ab10ed6275852286c313bc1b043b38a5e0eca1d8c52f07690e8e29783b0861b13ac292430189d614a217fc4eb0a4d0a8e29783b684bb09ac46b42558abe1512117c49d0a89080e2508192829b159c10688bc81e7019c19a40ef84ba14fc12a405b8e62010c0d7852d047a250c115404380b603bc0a687370e6603e448980c50176246c3a2872f0e4624a438e8721033e03cc0098203004e15cc2fa85770085080e0ba81790e921cb20a6c7330e6e016c15189370a6a14e412d80ef0e8a1cbc3918727045e080c0a6404380860c1c39e42038e5a1cbc38d85390a5e14b429b87430e3a065c0bc86630cce11fc24282030e79016e077874509b6133c02d81f7049a24ea02dc05b0e6506060cc816380c20732074c00b0535016e15180ef0e6e016c3a089371255016e39380e9035a24dc297852d02c616f40c0805b084612ec0ac804d001202e2151c5dd01dd086e039800e81df1c94399820501de24dc39641a381f601420c0c1ad0a5a10cc259405b8e5a016c39c87350e7e068c17f8261056a0a8a0b1c31b0eb503be39287330e6e086c1d1830102c61d0439781810e7a)) (q (ReplayFast.packedGroup 6 0x159c1f74b0f80062c3a104c1d104112c4e56e87749623105c5854b0f80160a5a586c56307e11b0e1fd846b0841192653780fb01b5189632486c302121892324c10d020e1922467c1b112ee233a46ec3cd11b92c2e010814a961300845224b078ac60e541da4af786e62bdc45e4b0581f202c2581c0f90e092c0625081c880d701ac07280a895ff08541db460b8c162b0257ec58f04112bee04d87c68fbb137c26881f8884b1f7421287fe95f30f1c4ec4af78bce169c4ec4af589be07f2579c50708a52bc609b817287ef12441fb4a018ace280250ac55d14292b4e24f8ad295df07140e1805095db0ef42a44aeb8abe0fba047c01f11d2023a50ac4fd08fe06f450a4ae98a0612bc2424ae7803e0a52112c2d70745088e112822300a12b960cd8199038605ca571c01b003e0362076c04701d92b8606c804500790ff621083fd05292b7e1dd834095bb026c3c84915922a010a56dc4df09a207da221c44309c52b66107811b01c12b5e283844e95ab0d141a480b895a70ffc0a08420946b28d40b94ad1808e28924e9c0e101ba01cc4b948d382ce234a448c1e709c521ee3dd89d30eed038e071872e907f03f455a8122907314fc07048339066224441f817b110520ce419817702fa20e2419c83302f221ea567c21704112a6e39780e3008502be0578a9a92ab06ac0b7494d8a8a253406e4333808a0cca096c12d12a92b3608080b88d7b002435e41a181ba038456380730342007c52280428f3b1e043ce8acb81361f0a564c1b502e52b1e00680090a5e02e4487804d158b1d7c021496592ca07e2561c1b902b12b0610b8232957f134c5324abd8a0e2aee55884e2955b2ab43e74ab983f22ade03e84e2956b011c022822a95670ad43ff4ab183a62ac22d6c01b0b592ab655687f2956307540074aaf8376056245cc4f111712ab60ad87dc955722c4007808906c12aa601b82fa954f13840fa4aa5842e081a1bbc38506ed2a8e00f809286431b8c19086f8953f140454f4aa180ea01dc2714a9f83aa07d254ec0fd04552a6654c87f287530f3c1d449b7815e0eca016c74b00a200b44db4a9b869a0eca54cc15f0fb92a5e3458a95864219fa549c34b05b9121e1ba8700870f0e1c33f43f787ee121a22cc4590e252a46283844a951f13e41b6854c951b182c2a74a8b89fe158c1ca8a0d88de0ed2196c32d064a01422e2c4e5141916be20085c486db16bc1b645d18ba20eaa2bcc4f10af126961e086948b17162c2cb48bf8a2222fc20745a58b4a1c2a2e8c0a501b50cae24a84910ce90c8e191832a86af0d5c2e889a4951309b41574a8781b60374542c017012529ee23887fa9173143c45c854e866701341994a0f80ce048c026833687c7026c1f143e189ca283a1d4c3b907c20ea236ac00514f50dde1bb86d495070024006834e8de30f1c3784a81925629fe00d80de94fb0f0c374474389ea1d0a376c10d04691b9e37686e69257036c06f805f00791bee002800d05291b9e37383c307721b92373c6e7077a1bea2b6c4ed07f624aa1aac56d06a908c60e0823094f700240494a79813207ca53bc31904e51a861e883cd0d4129d607e80da94e711a433f4a7188be1ac2499c4e5126529be06d80df00be048a536c063067129ae1458a0494d311ac18049cd939a153a533c15514cb113c2258a6386360a9a530c8d90289297e2ab85970469170e1b885c291f70f4447d45b584ca0b822c9c5930b6909ce2ae827294bb141c20184e294b713742698a5a8e5b13943964a5b82aa114a399c4e50e65296645f850a94af099452ac01f052d294e1fc84268c2b185434383cb0c2d18561e183c50c2925ee248897b13490d461dd835091b7236c4d2468587760f1c34245998b2216621a0c34111c51bb61dd83c707821bb201cc05f007129461e8854c884f0a8422e837d0a1e17b42ad842694470fe42538a229187108414788c28aff141c0fc40a38b3215fc05148e389d2238a139c4fd08fd09c61388272949f0fe425384868caf12542498656949b0c64229463d93ea293431783c30c7929361e283cb0dcd27d61e383c1079218ca260c9f5117e1302525c31105b9170e1e885c294930f444b5440b91b6102a523c8b106c20994044800e948b09940074a438212188210dc36104ca086a520c20d11fd28fe039808c947b157450a4a0d89ea28322d9c009001605cc02782e287c316cc1f04a3b8016001c049432b8656014251cc4eb0ac615123acc5e70b4e1d624d4c55f135128de28285228ba315cc2e84a33863206dc5194a35827204ac2104a3382e600341714a3180ce0ce2517c5210f7528b627f84488dff129c36f45a5894e1c221d6c4a70dfd0ae625386b0856f0adc15c435186820eb42d283508b8300840a445b18b621702515c007029128a62638544944f03e412d48ff89d623fa512c04b024515e62bc850e94470a842134a2187a20f8a50fc453089611bc1534a1d81f2014250dc5570bce24ba50cc1ab0399285e023804502e600240584a1589fa0eda509c6b11423129c35a4a0f89e21cb2499c9330a2128361bc872c9417124435549b9871a26e24bfc4911349115e22b897e930f06bc4c34a09836223424e3c079138d244e1e08912940f14bc05b800b016a0134171810100851fee2ae87fa91e315744784a0584ca0b72501c38f07d5280608d83ee93ff) (ReplayFast.packedGroup 6 0x20c2d74b1189be23ca585c1d513392bde106820095cb285c0c849b393660e8a2bcc2170af12b7626a84cd09b613845784abf89be135426d84e1026e24dc0ce844a86d70d0c1e9836a9397019c4e54a5189f229424eec4dd157d0c1618289dc8b8f159c2e345df80d2177a48bc91701c504be0978b1089f7142427d44ad8abe12b201dc0d10075242607f89088b47018c2d1474389d21d0a55cc1d515712b2e1068ae486af12441ab442789ea109a50fc4ff143d2afe1a58abe834314e40d04ab7813a2b2a52ec1d314b924fe12e893f05f52aa602f866291ef007447b4717803609941788296847308e412285448957134c38b40f781ee12aa553c3910ac60faa54cc08b011216ba19dc33b13cd2466095819c8b3324642cc894a951b055409d4a5b87220d8252cc391013201c403e83609437139450d49db89da276a4e5c315110926fe1e38af6931b11ac4cb498581d60cd41f54981894e1c4a4bec315067115d609f86aa83f314140fa857503f11b4e0ce8190836f06dc25c437786ee0dd41bf86d292d3034c124812092cf0d7c2ed493580ca048a490c01f06be23a404948f383ee07e40dc886891b7106423a45278722149a2d4c4e90b51233627289348fcb085c47947d795aa03623dbc2cb06611c3e003840511da26fa256c503095a11fa05bc3a3016d176e00f8a3b053109b613682a688c7011c2ed445d8012003437d877d0531116628183b68077017c00b803a88af115c22c846308ba1c3222cc4590e1d0e0e1c187328f6b1ed43dc815b0f6d1eb646687ad0f6a1f5c1ee87d28f5b1eb40ae87e507ba1f82466c82710831f1c1ee882e9077084406d40078016001c04648358d2a021c30d417982f2210441a81771075231e38483cf0e291e4e4028793013a1dda461c4d309c207da351c4a1066913c627888d706de1a8a449c2c506c122460338b0905f5223e2508aa8911b137c26881f4910b06f44c2487d812221ea36cc2f10b6905ee107825a82f305e4449817b110905e60be817910f9115e36c84570dc1222e00d8a4490f304a43f6414d866a053419c48698266056242cc5070891120e0348482909b01fc0408447887e111c2714443887a110a40fc1d314b629723fcc1b1131e07323f8c1d500fa2242241c1b1090501ee03d8ab68fdb09a44b446598aa60faa217c42f1319183630680870cb11fa6010829a8fb72a6440447cb93961f1a3e4c0870c3d1ec63da87ad82ba1eda3d1c7750f461e123d4c07f01611e8e0af877285d30ba43d487a30f9a1ea6174816102ba1f6a3d1c15f0f911e7e14c800d16151e66002800d05310d4e19f837306a51e5e0bd817910991e3e25088c6814f029c434478789aa137c224476788aa265a3b2c1670fd11d8e3b287870ec605dc3b3478782f205ec3e6478389aa25f23b2c7650f9605f43f4477d893a230a3b6c4930796155a38fc19912ce066a351ca5912fd095629682548cb7085c5468ac08c8b1a8c09f865a8b9300842e482988b8f046c1f645a385ea198a2c6c3f51315161e24888da8b0b141c0fe458189de231a2bac22901311146277836d83ea07e40818ab901310c2e00285c6860f127c21042e988a21f6216ac29b071e0a5a168c5390a6e064c54d42b18a86037214fc1290c0909862978544848f0cfc27c88f307a20dc41b6422d958a0994021422389e225ea10cc07300ee0eca0f3c4d3154d067e1db84b0833b06dc0b9416582ca222c44c815b111d05960b2816102ba22320b2c87f02be21e2087c56104460eda075c3eb00ce0fb2061c56307220ed205fc0bf08be119438640bf8e1e116c38940a988ce1c3a000c1050ace2c7c000406f8f22027c3fc406b8faa027c3c5405382b20794099402795420232011c8d90c09004e10780dc800304142b383ed06b20e3c0008053017e008c56c801307b208b404d81050ace13bc1f7893f00de1e7c391879710f603ac185810f0b0e16142c089210aea009c03587870152030c3ca81a9033e1e8c5898315048d030e08085f8815305d43918311048e2b740cf81790f2a1e3c0f080c280d71e7c052806b13021e62037c38f0ace04141f7893f06b2000402980bf00260f6411684ef138e260403780e5021e161c2c28581124201ac014802702ca15d40548801074e201a0b2c2d1103e0c2c40940a982ea23340ce816501521fc41d387ec815305b40f3813680df014c4e3802315b202fc11683d90f621e9c3d680eb021e161418389c703be263c3d482190c3d0006082856707de159c05f802315b2041400083ed071e18b2000c001138e2c94158893f0ef50006158893f0ef608b402980bf07b21db4072810f0b0e24842d18581053e085438f83030f062324185877d04c20e9c05482d5000201bc174858d004d0a7e1168053017e0f643b680e5021e16140118ad9060623243bc8859053e15d410c898f0c8921663c183a70ef9215642c836910a92c9e1d18b1785d62c5a059c3a101652c6e00f808c962b107458540c3826e05aa05fc567020a0fb458a8b1b06be0ac449f80bf138e030c3bd8b258ed60da43c140bf817e030c3b645d5852e002c0464247848e1752591ca070e4917562a282f30ba92c8615d893e9637159c0828b1b163f0d7c1f64b1b96360d841c7867e963b01140268334963704142b3835907d92c661c888f8962f0c445024b15820a))) (q (q (ReplayFast.packedGroup 6 0xb437389328bbb13842ee83b28f27067422646ef803e0a6a375c4e304d20d74573439987322292352c11b15b201cc009469b8a6e138c550869a8d131a941e186888dd31a241e386928dcb14f429f81928c7712b42af89a9095e26c2318c4930ddd18be318862f07960efc372462f8c6218ec317464b8a5e276a320c3cb0c9518fe3c986e9079618fa31cc2cd054a0a6a187c30f0c820f1c31c430f87920f2c37540f7861e03da25fc4d1097d18b636783cb0c59190e25088fc8c6b26cc31a83bd0c8526ce1e583bf0ddd17762ee89ac906f2acc401402585a6059c0128836923713b424e82548fdb006c56c47e793e61a723c9c3c9078e18d2016c02d12360a1453946df84fa2aaa31bc4ed082e2e0225fc4dd1366250a22fc21113b504b60d986de805b29c43f687e708be04b41148227044212fc282852d123613b4284845507f612b44f38ad317260a04585899d0ada2d04550807d005a18dc3e4872d06de08043c94b9388aa0fec24f8ad300a213b45c881e904d22d042fa82e3065a00c417d49e78a0a14b44818145156204a4100836c8fdb29c422a891b0fda2b4c22f88b30a5a29cc1408b0b08d21f242b6833d17151fb653884bf0fce0514094891b0d7a1d6c481845f0a0a115453282810cae139445984690aae179c4f3412d825a29c23f3c021097d18de3188636825b246c25f845f0a0a14b4276850908aa00844c78201025a2b4c3f3856d0fda2dee03e81f68fcf246c5858a72825b0514096815503e91cb627a872c8033006400e80e0897f29c422a891b08be14b427683fb0fce0c1c247849d14e60a2413b8abd15622dec59f8381097d1a164c78200897f1a5434284be97230fec4e4826314c92e26282819e94fb124c37a49bf84fa2e22462c6b50c5219f2378c567118911a62348a7d0df911a61e086f088bf246c234845f08d2246c48ec3fb0a0e1154142827d05222994558828b02aa2de448e8b8888d3246c234867f0d2a1ad414089bf0d152e3e550807d0f2501de03b8aa288bf0a1422f4b8d808e198a36fc159035a064a0e5c0650395117e234845f0dbd2e2e4718694923b0b8448e4241846e09025c4c3fb05222dca5c3c157096d25f6076897c970b2d6c1f74b83856a1dfa5bbcb7700852e061ac84e2925f040449748ed91da2a825bfc50504520eda5bec27515551c3e38780268c770ef431d4b7b82aa2a44460813a96f313bc297834509c52dde02d89168d531a3c1e186a896eb2db40074b7389de22c455e421b96da086a48ec91d00852dc61468a4496df137454c83609677064c59d819696db007c1b04b6b859e1d525b4c31304d90cee1dc833a91730a1c55842d98746089450082d914951b2e0aa8ad68c53085c45c421f843e0142313c6cb0c4e18a21a9c033052d02f605e835296cf08445b2c03701b92d8e0528302969b2d3401b85fc82f7159c08d817a96c3065c46c8b3a96bf04dc0b84b5d89ce262a242c4ef11890cee1bc833a833f067c24249cb91620d82366c9a90a06272a365c3bf07961b2a313c3bd0c4d18ae31583cb078a1b32315c62b0786189a5adc049009a047246bc01b039d17f646b83610692252212cc5fd04b12d661108a3c96af2d5c1db49499292037a5a6c8d706c20d241a38297169a006c4a44b578eaa2b325aac0b900250f961e683e495d3089c5744b5389fa272c1394b4d8dc20a5a596c211169906060c081928c93271c3244a9389ba13845964a75840220223a3c9b10e961d1c0284867820229d2432c4f5119900fe030803e90c72194433852110c50cee1e6833a90ab0ecc54983b08ea31d444a1484790aa211a2fcc5f907612d460268b1d13612d3e25088e0897f238c25f872c9483128452041b582e606740da8484969b128401b8198969713f41c884899396250a23fc55f07d9081e281845908fe08542528207098612225a4c0f9018a04725a3c03b01a209fc0484a1980ca2862548c15515212d16034875c80f701ec04c45a9867e16a22f1c567041e178a5a1c7e10fa6056c3fb4b35858e0fc253fc4ed093e237a4bfc39511f124ae1ba89d8916b1e340ad878a80d71ed4037809f00d6056c3c647b18f621f1a16dc3a105b5225624f858090bb084401b84a10335210e108849f14710da61b4885c907b0d7c55146e1803e29fa350c34511691a6e040892a87ef0ffc0948420853b25fc14e83f688cb14fc06d40578d422cd434d405580aa210c02e883c80ab015402b8894815302a423284690db502a605486e0913b0a6414a849d0fcd19e633c81c10d910d4616983508c6f18dc31f436586ce0d9444e4b418a5e2d02574c55f15d12d062718b3f869a0d2c0074b1f89ba2c7a31bc63107961ba2317c62f0c6e18c43a14b3d8be6013c4c049cb8abe26b41f689cb07d52cee00c814896731c1c1e887108f53242c0fa45dd82021ea20a6c0690bba0c540a683a4966f01140268338966b0f4c3544661827e19823cbc7970ec1260603483388e33260438c4b3389aa137c2254b318932125c336464f8422193a597c50513592cb613684528b0f139c2c349ab8a8626aa595c46d0fcd08ce10b82329273124c374476b813e1daa497c1bd045508ce1198939125d2ca60ac81b3035a06423e4c4930d151a663e48698964b0fb407d80ea8373230c0dc84aa81d703ac08e83ec8d2f18740438696963f) (ReplayFast.packedGroup 6 0x906000808f0882280208ac001005a0454474824108d21f244994241893e083c276811b0de22dfc0d086d90086243c54341158cae00b408a8469126504560478509000211042b3811b07360fc201fcabf0e0500060478001007e071433181150473127c106819907f6141c276829104fa2ac449b8b790b6a016c11c4115807e127c106808f038a198c0cc81c30df605ca01fc23700020fec0478955049e00fc39889be807f08f43a9822d137d000604785090002127c10681c5038611e433182408003108428480010662195c016862b08f20efa000c25105ba13ec32b808f007e00b4284875308f200041218065022a1d740f985ff060618d43994001805a000216ec567011e093422083ee84af0b743aa4251811e142411b849f041a070c5c98479048328d40cc423f8cae2d5211bc657005a05c631f8932811f13b404783fb0a0e05c41078237093e064c0cd803304ae09f449b8ab116f216d4120823f0e62114211fc251047e010c44a42418a0e2de417384510a0e09043758585121220ea12bc5070df60a541318937033a114a11bc08f046e0a4413e850707f613b45588b790b6a2a6c4f14237931e023c0b8850709da142411b8257073e201212bc17109da023c28382370a1223a432b820f07f600b41cf8aa30e76095c07082510dce098420c882a84af141c2fb801b01da0a542fa826303b2114a11bc8e9041e178c08d817b150e075c551890f01c2006c2fa4171811e0fec0b8849f041a064c0cd8663046e09f449b898f0a0e012407682a708a508de37d8b8082e300b40b88657108905c604782370ace05c44cd8a8d0a72095a546c3fb09da278e0bc8415849e26fa11bc08f09da05c411b853702f2105242bc635126510561fd824f0a6e26fa11bc3fb09da09f41488857046e092420a48578ace13b42a28b7f0b6a2a6a20ac56704b614e44f1424f83a62a320bcc507096605bc4608b5f009e2a4a0b8c0910df6266c0b8824e811f14240478179041e105424f819b0066215a456c937060e2b4c564888c90af09f424f820f08f22b4c5cc8aab0ace0e7220ac42102f214240478415066200b415bc479096209f41ce82ab115a0adc3714415841e159c2f1817b03ae07840ee890b08f22e6429b84ed0522105458f41798a1205e424f820d10ae064a0bcc179005a142423c880882f305e4210c56104422e220bcc50908f2195c0168179066218ac1dfc39d03cb241415b41798a1211e4047802d09da13ec0f285430a720924210899b09ba13445af8179077e02541d985ff145d07960168657172e142423c8567011e2e6413e841505222ac45bc81e505d12e66276842109ae15121dfc3bf0cae23325cbc4fb0c6a23325cac5b50085023e047802d0a120e7c23c882a972711e400d83fc96ab13ec399485788f22b4c5c047ed82361a945aa408f89da23a4047820f0bc6046c0bd8a8703ae0784551890f0fda17d2047c6fb011e127c1068b810325023e01685090df605c44cd808f08f205e41cd860d10ad093e284839b106618343c042398472093c0fa49b7967e26da4f1cabd06b2278a59ac2c916691f9e2f385a70fcd1b7e14886de971b0b1c16483ea8c6324e44f9863091c3127c1ff875b00662b2a3f3c7e70d29211630a8932834f127c27688e0800300044224095800e0252015c1a7005518ae3158932830306cc0a8818097032b2c5c681728597171c1658a008c5318a435d4b7f8ace098247dc37b11f52d4603d89c7009a0b741d84b318be60ebc4474b1f963e138a114c5050452067a58fc13b11611fd619687df844e26b22c5c7df02b61fd20bfc17f0b1608c20dac52d026e06d2589c4df163d2c2e50a84b4961303f41db49ed96261ee2425c7971095261613489ec8e37261402680ea8c531c0c1d686288da32cbc4a2893b044e1c6c2fc458d89ce1632169c6d105a61b5a3c9c9370f25121e1c08486945f28bc3c24559948a0bea2aac949007a011405c43ad875a1c0a206c55511c6156420649a3808e012425c49818ac60bfa205c4e70815208638c89a289372cc433a849b0de51d165788190815311ec05447258ea62602073c6e31151039607280e70e4a1d1439140a981521cfa3b9c3a710411dc63b8815b0ee52bee0058298945f2bec3d049d780420a5a3f1c7e313ae1f52435c01f05311e7e20e879e84af245c12b444180d21102000c00110d520de41b880890370a2c19846ff832a09ca371c6ff0dc50cde03383368f870554228466b903628c2308c7c7145e1f0a307c50509110efe1df83cb077a18421dfc60f077e19aa529c9450a0a250c2fc831905ba215400580b0927714144a14633877e0ef43194647927616bc55e45e989ea294a2d9c85d133e223c0958b09015e16ca1bcc4f506f21cca2a4c50d0bd21522317c33f0c8d14c6298862e95cf0df43674abf878e1be2559c4950cb92a462ee84e294e7041c30b4a719252290e42e8a191659279e522888e936704fc32946bf88c61c12311c04b16a1185e30b86228c4318840838a430d7d0dae27c836a899b133455f477d84f61df22eec4d50bb901de1ae80769363100c54849458abe2dfa448c5390a6e1d660cd89450331191e1e087588a93139c2a4402f805e22421c1c3c107051176002845c8c43188408686468c2f043430b48fd893a108204ac75505ba013404a83028dcf)) (q (ReplayFast.packedGroup 6 0x124c52741418286050400746f38a020802374c365113506ee0dd805303b2110a209c41313f91b9e322810d0d9f26cc33d46178c2e042453986c08d1f11ac18346098042006c3ac43e39002201c1d387a687a3027c3e343c186e20f441e0833f14a22a3c30386090b4e15ec1f18990832b10c40ca468781222122341ca8311b118a644f836586ca217c1b1885a8b1718a4341815b0b160d9c3c646838fa20d9c3c5467581fa28f2334c9c31346289425c40a18f3a19a455b80a10f1119a63b5876e8c5318a41b3879080d701ac3f1465583120722328cb05076519365b483ee82ff07040bf464b929619a2320c00d080604ec4b88a1e8c7f013c4bb463d84e2292a31ac80d0ef202743ca4633926a012c4a0463180062bea316c9c3146118ae0d788f08c53162c440461f93da28bc3d187cb02be026c3c646158a022602300c93d114517b618a82728bab075447743bf89a60efa239c473017e1cfa2e2c46b061916f60e086748b6b066450c819a8b632c2c139456f95862abc478455b8e0a066a2aacad3001e050c3be437d88e2265a0dcc1b906f91266282852d09da104424c453189d614c22a4cb7b09c514c6296855d0f1d143628085630619142e1ce8aea89231404248450982aa2cfa27dc291156113ce24e894c89e305645418868897b09ec1478ab089330a441ac827d1575125e274869087570eac2d888dc8923158c4ff413f827e1952243c91311ea23ea234c3d109f22924390856e88a32694353440d89ce1032220c1c10cb9109e09f865c884313840e981d516da0d845be808c882b10b43ee417d8ec21e5c0be884e87f307ec32443e184e20b821e5c53d0a86097a1e4c50109d60efe26e84e106d90e7e13c828d15550de61bc86a6873b251428287f4873305544b241f5959224dc0fa437d8456230a112c22500a10c3e01b821112520c3c06e405d80ba200a187c07315450b9e12d88f6834b06942418975111d0b762678a28856f01c4543425b801a28aa12bc61b07921a52127c035053108de24c865c812b000404a86f300020254320825b044700b44324095812a088c12d86150b8a1a1a111c223046e025400086dd0d1e14b4016868f0a0a095c31a8864844700b41114237846e18f4016824f04b7000436e42378a12096c15b8237061d0ade04a868309221d0a12dc02d0c7e124450d4251805a13d44bd4095805a0254128861514a618d2128c02d0b0d025624b825110ca0f2c31a861f012a13c212bc4ef068a12fc5484251892e18fc127c4e50a9212f44c5424586c22db42ea42438806093a120c3b90c6506a61088b4c81ef06a407b414d8b7a0532096c98f0d6a00042848927044600043554115837a096a000c001022a1424096829104fa2ac428383fb04021cc43e189be84730844325418189da14bc1a28a5d137d04b608a812d000200b42848201026b11b4404412d800214241c082010736201208ac12d050a04d42848001022a00b4096818104020e6209ac8b3022b04b41428509090e000409a81150a5a157c22f802d0cae2cbc11c8215020a1d3435d8933078e1ae211cc93b165e2bac1138600822b0454142812d80021424016847914e904561c0813504860844000850904820a240c083070eb60c1c268849f09da080411c812d115a223404b811483030b241008804825b06040964243800200b4314865712660f1c34542418702000401685090736090209ac3810f9200b442287c9026a00b45298856848311e410088a4826b04d414281350482090c01684fb119a0df43164243850a124c5734241826a0a1412086f9048204d401685110bce175c12183e10c6a1bd45b58a4e8487090453e83f9094e109c3674241805a14442f384e504821db4328424189f600b428885ed0ab61f241f083cb0c5a288c32642398402023a09ac02d0a1204d411c824112722192120c2370c7908e609a83730a1208e411fc7c90e5908e64fa823794a614c209ac69506e61a5427d802d0a1a179c2d3863f13b104564a881928027013c09a400b8b161f42000c0010016083c00983fb08da0a245958507060e0454485824f04ee13b4558869b1339045629b82770a0e0fec10784ed157a2ac403b869b150215544ce8b51007f05540fe401380020a140058001007e004c459800b007e045400082370026083c122864b005a08e2009c49f09da171c37884d7002508de005803f022a087424f820f0002064c0d98a350592171c45987e2822b04542b08b88822b002c01f849f046e22cc01f800b093e08dc234802d0a22179c2d38114847314442f385a708d218c44994237841e13b43788b7f172905c645d8a00807f10840168509090e13ec28585e70bae08fc01f86570dd219741fc82b91329045627d873313b224e2047c4dd09ae2c42005c38100020a14005401385920c1a005c237093e0004595802d001613cc53e8170801718fc3e4873280030e044c78001041e023c28481150482002c148827d0026060c11c8009048508e6470800f060e093c23c4013893e070c0cc823908f228d2005c5090002090408a808f005a0cc43a9825105be002c03085f6801725b400980b90012000c0058243873a2aaa009c955041e004c06f8915011602243ad824284a31d4c13e82568487105415b4241811e00042b3820f09da090424f88df0c9616d4021823d0e61) (ReplayFast.packedGroup 6 0x14340ee80290a62246c0a382e880530a4c20f82e8802314bc51c893b0a0a1f7c25a8319074613844a2860f0da202bc04c82fd072a1bfc22a852112ca015449b89070322004420c84a280230e8c27080bb072a2d2c275836f0a8e0f6429783a105ca246c0f888070ed2004401485710b0604941eb80f510c60c1443041d1818e1afa0c0c3190ea9016e235805a82ff13f458385291722077451e4167800a1b4a08ec16702fd042e5ad811d128a12ea060c7690f4e03043bb4109851609fc23b40bd8cc21aba036c27916e9016627a81810d2a01641c487e70a1d016602c87c9005a060434a868b078e219202cc1810d2a0dcc016825109da060402c861b04ae1cb4559806d0d4e02f435a82350a0a2d3c085867c817b01b43538181005a144402c861b04ae17bc2bd8109144101b60c0802d0a22179c02c861b04ae1cb455985f10afa169c2c78251093a14bc276869511be19f403686b5118a08cc10b847d017a082a036cb2f05be1cda02cc251022219740b382d5017600b428885e70bae163c24e852f09da060434a833f09ea0e0c35386f10cfa0744140867f06aa016446285e9046a081c358405989ea060434a833f005a14442f8857d0bce163c2f283a109ca129418484811276131435a806d0af208cc4a388d309520f5402c856883a3123424584c3094a2a9449d86b4830300b4171868b03021a9c1e187c906f106061c0823f0d3a08240c081d0864b085c33e41d185c61a2c11f869d03a21ad445e85e70bae1ac43aa82cf0de90746016823f0d3a0d1417184bf07662cbc2828511014a08545bc85e703a22bf2104c6ab047e1a741a282e3005a0c9433e85110bce163c19c86b5097e0ecc5978505014a08541048b78867300b411f869d05c61a2c26084c316c62b3a192c02d0d560b8c36e812d027a22fa11fc2e30d160ef411f42e38516094612886aa85bf041c30d423589ca157c35382df071a00b428885e7046a186c1e285570516282a11ac55f0d4e0b7c1c6802d0a0a08d216fc55f11661a54353802d0c5e144216aca0b02222aca11ac5610cfa08d410a89b8846b158433e810d0ac219f428885f10afa179c2eb833b046a1a740df83450a460e8c2528117059e197455989928217042c57f874c802f005c03980cb01190a3e212880a84f70afc4824259803616aa100c6ab084e051c0e4867d0882080443f42538fbe1d2a126c5430a7a09641e5424b874223220ceca01020205bc0ce86590aa60844002800d13b60b52101c313125906ae038883c834b0e8416f418392061af41a740f188d603c2091c6750245045e42e8919133d03c624e850109d614bc14083fb051e12f42718b4107ee277202dc4ff076900ae5c289aa802b0444503852f002a09ec140802b0db215ac34e402b8a5e135c267852d0e7e2ddc16788e705d60b8c492873906320ad422486e30e81005620e8117126e044429c852f05ca127c0ba8b230e521cac0c1819b0e3a016c00a82eb14661cf439c874101e200aa0c1c9370e56060c0ad872e822f14e4297849f083a066410186d900b504462768211006e045c4948b6500e604443c7823909e62b34026822c8223045c494821116ca01cc0888b2d051625ca088c117125208445b28073034a045c494821116ca01cc088885d049a21740d58211022e2d941258535022213b45988af0849714d408b892904222d9403984ed09a61344147824b0efa144c140827b157a11e2126c94f0171092e08b892904222d9403981a584f6050208bc27b022e00dc108849f09da069419283e9123e2b120d2c037093e0bec08b81a5022218fc2d941a58232044c108849f029e02bc0a0871e822f04444e181a504f6045a0d2c88f00ce0ce208bc1170222270c05782e2822f04440a08a428223044420e803710ba0a2c1878211093e13b41258891158e002455180de822300dc24f8ad3159609ec1088555022224a40398b64822313b45a7849f0222045c4cf81c30496094c1268aef034a133c26b873f0e82245418683170892182a08bc117006e09ec2aa86a502862b4c24f8a35009e0ce44db82e28673223c14083388aef0f341dc853312d615dc08285d082ff085c0bf436b915e164c1b543ab86f60eaa263c2eb11920cc41858293161e26f42ec42258b161f8a0dec4a10abe132c2a084c70766250c1db8101037a08941968031142e2bac03281968107137426f8082892f139c24b417d82fa212a2f5c0050bd519063e387bd056a1f02305c02d0e3108ee2b3823b07dd174e24183ee803300640a245c5811622c22dec96d144d164627f8a68881f13fc2e241538c161f9209fc5bd0d8904ae399846f025604842318b5b0ac60e4455380f3065a0a3459280fd116200fe27084d3007d04ae399846f0e420d6409581a9039104ae1ac873308de1c841a384e109a604fc45882970256103c316811309120cb419281530c81103e1a48345154e270c207412b8256267c0a3440f9356252209fc7210e6611bc1ac8021051a0d140d4810508aa11bc09f840f0d8a26cc1bf87d4881f115424d86ab09ce109c20785d30b2215f411a864b15da0704336464b838219c209fc49b0db604fc20785d30afa192c35b473389a6030c0908359076a14fc2fe472186b20d1c26984dd050a11ac532834909c2136427783b50a7a21e436146f9895a251457480508deb)))) (q (q (q (ReplayFast.packedGroup 6 0x83425082530f1e00dc5b3801f158e05243ac430d8a020c32194c27d09f50c661c5867e862f1404583430789d6045a16fc4a70e21090e043848682ff11ac0bf40a7814e149a10cca970d4d07162b38239002a117a0d8c78517061dea0b5c16b0966277a09ac25b13ad045618a80f2821f06c408a40f1838a043a03ec67f043228bc32082b50bc21dea020c52d14c100b655a822c8033046c10786f101b62b1c00c402588da0fec276850704ee0a2455887310ada00940a58ad7133a055c03e85491542045c4cb8529153a21ea012c507004a1cc413b8289156215b41fd84ed057a2e3c43c836c804b11b41fd84ed0a0e2cac144830704ee14dc5588abd004a0af45c7899d02aa1ea41214025826a2cac29b827709da0fec1448ab108da0c1c16f802d0502141c0a58ad7133a2d0425980f107c2010401243098a0e2b5c5c38448860b135c1168a4d00850bf614688b085cb004c02142e3927a013404c406f80de1ee200ac01517290b7e207853d0d850b4e0808a3c85672bc45418172853b120c139426f856619fa130c5670c461fb2129c03715b10096346861d0d3e009432f42518a860be415880e100e620f211fc909126e05cc56e8009159a07f2013c09109de009a11ac433155d087e10e821e8467098c52a422393c219fa10cc9d10f8108565b081928417257c0cd420995de0f2a103c82b07a21e820f2c95704bd068e0f2867e829f0dd41bd86fc821702444b986bd13fa00543c74109808e258a060c9fd12e502561798330806b0a2c23a402b8a7e150c29c8581041a2d6c01a802b068a00843288755001229ac0a4402b841a14fc2a185390b02048404a8391006a0e3c1f38b5b01820a9c57b802b083a039e41b867e805708340908b5b07ce14fc2dc802b15ee0a9c23d88370dba189c1118680818300d413e825a812b00d429f85430a721604277809506c2134c2708349041a048429f853901d603ec07e887903f9025601a853f0a8614e42c0820d0242030407580950b3a0a2c58e40958a7e150c29c85810129030629f85390a86160410683eb02410256142859c806b14fc2a185390b0208342318b5b040e0c0c01a853f0a8614e42c0820d08c6048404a83e701d603ec07e853f0a8614e42c0820d018224dc4a78190818317cc0c88173000a002404689ea814f1bcc06140958a7e150c29c8581041a0484501820d0a7e150c29c8581006a2d6c23182070242053c0158095127a029c0738af6814f150c29f85390b02083401580e70c9e030405340e787220faa060c9e107220d7c060864e814f0b4c05386d6806b14fc2a185390b0208342318b5b024213bc02f8705034603f41048af7155209fc13c8035054e0a2c2d183eb06b2251456d8abd08ae0424085883701cd0826106853f0a8614e42c081210b462a9a103ca1d16060194572409d813a1f8a100c55f16122baa04ec20113aa027445a42018ee21dd20f5c43104e507460d8862a837b19cc0e086c082cf059c0638b5a833b13fc506411d892a04720c0c01f000e023452a8411154105f629e85b51071054e086815282cf03e40e8408f89a2023a0a5c4030d9504961fd868e822f016435940f584d60c5c3af859e81e3150c34d408f8992023a05dc0210f3d02c62b183ec80ab28bc0ef881080530f9c31640118abe263c00889a9095a1b3422c84a506de085402a811700521d5453582cf05d62bac08280b1005a1aca058c0b1053a1ab2058c74d0cf900a607a883500220154366802901760eca014c125131e157c008802d0d9a0dbc22c821501ea045c28581050e9a251425689a9095e1c1437c80290bf21774078852f075e02c42ff8a170ada0024001814b037a10bc13788468297052c0be8652824b045c07a80f100aa00444d484af0abe1164256898f0a5e04941d9810100a20cb40148aeb0e0a1a5c0b386510426242c0048003045e052c0be865e82cf045c092855f002226a425784590766040425680f500aa1a5c02880290bba03c429781bd085e110c3d1412580aa004436680bb824a0e6c08b834d00220ca41418aeb12ba02ea092c0550d09045e52980f5802218ec07a84e1164d03d6008863b073a03d4008863b01e226a4257855f08b212b4281852f10aa18f408085410e8d03d600886cd0eaa015431d89a9095e157c22c83b1020222ec1cd40f18022086441e86cc8177142425540558a5e004428189a9095a13ac5a586cd072a12bc4a280510052015438282530bba294c07880bb03e225e40b340bb8022140c256805504a6157c52989450bf213ac4c7852f0426260a02ac0110d9a01544d484330a42251429784eb0a0612bc575832d097e01ec5a583c90746292c51d887a80ab00442af89a9095e2514575832d097e1b341ca84eb08b2140c297852903ae0774326844e805301940348aea802300a40088aeb00aa16c2014c01115d600a423f852f128a1414597850b0fbe12fc45d839b09de0d145bc81eb03ae21ea02ac311062a1d42014c01108fe086441e40118022183c1f3893b0a0a1b441298119063206041d880c9018e1fe41d184cb0abe09842978029045e1acc20f800080530ec41d18505165e1f7c49d898f0a5e00a44608117033900a61a58201022e1fa40c840118c1e14143ef83e712761b4425a811906320ec406480c70ff214bc51c860f0da20e545a58b2f0022) (ReplayFast.packedGroup 6 0x45c02c84ff018602d4056829d0532047c17981211332092447f411f80ce0ccc08f429d962e15aa14cc299053a115408b805909fe030c30b429d8ece045a14cc0b5015a092c0d840b588aa045c02c84ff01862cdc05a8455022e016427f80c3166e1a8426380e484ab115408b805909fe030c143828d066102fe0a588b080b3095402c824f04aa0a1405f4295850a206a12ac455132e0a5412a824f04fe0b14142845b141e1fec38386c506f6043459c886e852b115412a8295072608fc198828b0e190a564cb87fb0e2a1c24133c1530d8d09860b8836084ab09541428455062e02fa12ac45504aa029e58c80a684ab093c02c4253856a19fa127c4610cfd08fe233867e847b0dfc33f423b854219fa11cc3a105c102d61d080b481730e8405c423587621a72110c2a30d39087e16b869c843b0d3434e420b8a5e1a72104c0050c1107e6267830483cb0b543e441238022048a016c52d005904be133812e83c30ee41f241c5820216f20e1c1d508b106c63df87a5074e1f120d3c52d03270d3c2e0418988722ab202cc0590e25060e1d9869c815f02bc34e417b85be1c320b8c3450d3904b633b81c10d8d00b6024802c8083008402041278942093c17d410f89b20efa072c3a30d3902b6181869c814b03f44c3855a80af0ca431b401580021cf4297852d00ad00062b3811b014a29fc0d381110472000413081c50e4e039400a81870bc61cbc093821d015902a647c80698a421cc200ac0a514fe127c08880010ace08e40e2820f05ba046c398823d03be064c498821d047e248406d40018ace029411c8111034e29fc24f897f00d22cac0008821002901a60528285034e29fc08d8069030e043a052c0a9014a05ec500832f064e087a087c5e302f6046c2b3820f0e4e03943978127021e02b62c48a00814b02a44bf81c3014a14b426784d708e6171c50082cb0582162422440a58b8e02a40e1811b041e0d540c580dd015a1a74052818912fe094c1b7838f025a1c041a886f6815b02b40b840a9830606c40ff820f0306046c2b381e103ca02a40c6847b05d107860c1818b01520f820d8c5e30e62062c1aa418384a6159c31181830ace046c10783890d4a03744808ad9136a2b5416c820915de05ec0f0821d05ce10920c1c25305250536105819b004227f44f3412f86ba21aa05dc67f08ce1f62018c42d086e0cea008c4fd135a00440ee8b530a4202ec2b18a15029a00c409783ef11a20ba2008c0bb142a09cc5a98391002213f429685290362104405d84df16a60e441ca863103f102ee5a9839509fa26b41398221142a0e4401880110a5a060c29480bb03922ab40d8c4330869060e29081d7067610c40c188e911fa18c20a6cb53072213f4296814d036208061c18aa283632d4c1ca814d072228ec13983150022235443584df0a5a15b42d8414d873a13f45a98273029a00c44d681b107ce004419a80d9121221ec29081dd0c3d053601884fd16a626b413981b107220534294883503ba1e8a0d8c2210bbd053627e8b530a4226b41c88395006206c405d814d052a0a6448d8221042505365a9852104e60e54002814c836309cc0068b15029b053411a8aac82ff104419d403196a600c41398315036205fc2d841b1872200c41ca839d052501a610889d280630e5401886ff095a24f2018c0310a5a004427e839108da0e5433f8563031a06c4108809100d203c20d8c52d0062158c0c6801109fa0e44236839513b603c614980210c6212842ac4069883a06c2018c011006203c4024806900c2080425089ab04a90806100839501e2012449e8201072a19fc01880f1072201a403280450a5a158c14988e9107a117c04c823b036320d40d8423b8a4221f2100c03101e201a40328b0c81e300c40e880f111f20732078c03101e213f42b1804d076e0a7410083ef047608445ad40f183a213f402880f1129d080613984fd135a14b42b1834b072a080444286a315d5080613984fd135a158c02685cf0ba500c600884fd0a5a00c40c88489142a0e44159403196a613f4296856309020ff42508031073a08041b983ee87fb2d4c1ca839100360a4c37d849f024a0ff42b7852115590cd61ca80630bda0cd2240c395072214b42b1845f0a620a4a23fc26914a90fc60c0832d07e10c1e34e852f075d0066183801880830c1c02042b3860e0aca21dc307087511f6183870e88f30c1c476410b860e042a10ac307042903d618380f483030c1c0c041bb860e06ea23bc30716d111b6183868288b30c1c2a443bf860e0efa22bc30712f1111e18385d488870c1c4344435860e13c2173c30705cd05e61838178836b0c1c0da4431860e2612217c3070dd509c61838270884b0c1c3a2441f860e10d2201c3070c8d0fa618387f087c30c1c37843d7860e2d7a03dc30700f50536183814c87ab0c1c57843d1860e23ca136c30704d90f2e183884c87930c1c22343c5860e207a1e1c307085d0ef61838abc84ab0c1c12a4023860e008a029c30700a50ebe183878e87370c1c4f441f1860e07c21c6c30715710e2e18385f487130c1c4a64383860e2a821c0c30715110de61838a5c86e70c1c4fb436d860e27ea1aac30711bd04ce1838132826f0c1c09b418d860e0632134c30704d10d3e18388d886970c1c2a2433b860e138a19cc1d90f050c4e49f831314d9094e183811b0ace)) (q (ReplayFast.packedGroup 6 0x73600081cc824300040904355800219ea1a8c46b022d0d362378116839300040e4434588e2045a19fc521022d0c06180811685ff0bfc08b433580021992199c0010d810cb628f8116830f0e4408b415f822e0074401829f0fa61ce43fb8161104e1464237832d08f2045c23781b3150a064200ec11708e2057c0c387390039061e0008117104e1f4c0b087f7035a07240b18ad3024a2ca20afc11708e2057c0ae87d282bf045c0008471030e07240af41878e72045c1998471030e057e41387e102be1fda199c2850121061e000818710060844379833300ee008a199c285022e000432a8a390c66274a197c117000206b40b181c902aa140400f807704d2003c2b683c913fa26ec580875884ef2c3408b41338266003a00ec29f082e09dc08b8129003a003c2808382865b000422086ce839f000430b40e184220ebc070834b0066073a18bc317022d0c9e08b81df14790c961e983cd0e150b6600082d882bb1f840ae8826862b2954130431385f20e6a176c83d12ce045c28b841107050b9e30a811685cb0ebc37742e1821a1f020c7c001022e13fc0c7819306b604ac07041398272064205dc0bb0d5d090e0ec8268847714f40b8820b032608ea065c11702e20844065853d0a26090c36f841d047714ec11d424382e20844105808b032608ec09b8a4704bd08ee0cc80170305032e08b81710416022c22f83af04762df40c180cb0a0200044e381710416008c09b8133032210844a981fc8477295c12f420f80021c2c08686c883ff000433e418b80020c92005c26f001503be000883505c100560d8801504a60b9a00ac015103101a60a387cf05da201a00ac813074e1eaa000c0150d1603bc34a811711f20dbc000897f067e124c077845111c5000608b81ff022e03bc034809111f20e5c0008776823708ec4294069822e03bc47c8397002a083c08d818b0bc61cc451c892105c9005608b88f900d2045c18a8243002a083c2b2822f0d560c4c32e43158486005410780ef0502125c195811712fe1a9c077845111f20dbc2b281ff16b211a435a4015822e159400a83ae8487045c18a832706fa045c4bf86a701de1a4430c824316b21aba193c315064e1aac4c68116864f1ac408b80ef11f20e5c0008091047624143bd4315822e03bc18a897f0d4e1a5430d824316b21ad218ac23f022e03bc47c83970002095c34a833f06ad0c4e08b88f9047e15d40a387d90a421f3a188c01f11390bde15882f706610c1608b88030a42209a0bfc23f0d5503be08b81ff022e265c07788f907261cc41ac817e86072ac419d417f822e140423a832902fd0bb605e83cf0c8902d605a873e85cf01b43d7406980d2265c08b42e581c2094446b42e18242185c34342df8d4e045c22a85290cfa054c35a4267822e14a4133871485bb045c27f846b17210b66062812085af0b4438542d590da21d41b18870837b045c47c81210c2e045c47c81bd05a30dec1e6886e859708ec45542c18dba2d7215dc28506610ad608b83b509fe068a052c1170ac60e44052802b07d9038e4d38116814b045c1c88b190ac6038c24f828b13b609f416e820b0472030c0588043083a118c5ad80a481c7045c1c885630566136452d82450bd6038c30288908567045c2b18b190722190c38d40b18162045a151c25d04bd0a6620e81a284bf05c4072411d827a0472077cb1908de097c05488f90f6e290439285650a4211ac0a3829901de0d64150c24d15590a663db866b05e6121212fc8f908d61484054825f1482051c3e782958aea197212fc8f916321484401846f043109561f180e4849b07a40184249830627bc1f140a981521cc4296846f038a0974172893c838b148439d84d708d611bc27f873504de1ce4263804303ba180c22941af88d613fc520820d083e00c42e081c50a420d84038802b03fa01ac2378521042214fc22a84ff129e06bc2f983f10c2e088e30887c104de1ef2106c279051a2904250846b08de13fc1a58a390a3a146c10683610492003c03a89fd083e00c45568b3d044509260048137069e0db459689c0841b12841a5851d05fa0d2427084ff073107e659d81290dc9071629f84ff05fe084410683910242185c3dd4127852609745908263024d038e17a83ea81b70c4c19840bf89be1354225831b0f0501b640e83a71049018e3ff826f1005018609086210f6900f613c827f00da2ac41b681551536038c07a81f8803308e40c1400388662ab2000c001017e20d2000c0850ace2b6408d820f0002036c1f78063038a018429b874905da24040218003007a0cb40d7801905a1018604285670236083c56c8061031707fc08b406184be0d2c030818b049906c641787730f65047e3e087bd04a61f1a05fcb19022d02d639a82530e71023622a8059022e13fc061829500b2045c22a8997011a095427f80c3017e02d4590814b001e2aac0a48089072629c458740b580b2095405a8455022e13fc06180bf162e2ac44cb808d0b5a072454d833b15322dbc449802901b2271c4f6823f027d02fe13a8279066102d602c845511622c840a5408d84aa115402c80b5057602fc05a8059022e095416282bb08aa23e427f80c304fe224c507808d06220c540728a2d0b5e01cc08f408d80b2045c27f80b508aa030c13f8255058a224c19b88f9011a2c5c03980e5023f185c0d840b588aa) (ReplayFast.packedGroup 6 0x1fc0d140d7900a0cc41bb828b00b211d44044093900a0df417f853d0126200c06d80d681270df417f853f073a120c39880350126062206bc7ff06c6201a049c25b00420a5c0a3820d0b910116022860081030dfc180407f808a09ec3ff404584de2012016c46903e50036040807f067500161ff800d06fe00b41cd853d07ee299400682ab000900b6006800506a20aaa004c37d06a22722002c04507fe001422e8ad7053100160228005039210740054005808a00b400283ff001a00240a08ab1027605a40e6800a808b011401680050df6127400483f7025204c41a88151039a035c1cc81e301260fac0b78111024202820b7c0450df612741fb8351000a00240168129026205440e680d70126078c1cc83770e760d2c10980a101aa05ba06bc4b106fe0b9c17f87cf0dca202c40287eb075a1fcc0bb83850ce5011620f809f005a0ec420e800b03a2073201ac26f0ffd00b606b80350762068c1f8802d008a002404c81870f3201641034187801a00141bf8ab1073607f429e83f6806b00d40168045001200140498099014100d606b8035000a0034558837f00120c2c3ad8187041610bc1304187800a0024024800d06161d6c558837f005a011405c81a50ad610bc0c340b181620cc206bc005001a2ac406b8351001216bc1be802d008a02a419d812f01520df40c3c07b0141046622a822281af01240068065854e052a016c00d00920a9c033802d0346052c016c05f005a019402380d7023205be2288799083a0014004875b0df600341bf8ab106760cf40908377022205bc419866f03ca238a08cc0450722046407540d780ce116c03380d702ba0c9413085fb01590576412810b903209bc41440d780be00b41d880d706a21e641bc80ed825e04aa06bc3b1083e019c0328049001a0aa423a841d076e0774005cb4300161f8a04fc1dd076d0076401877f021612b406b809f0736057411f818706ba1ce41e181d7076e00740ed827702b603b41d2806a803b200c00e84ad02ba1dfc39c80d7013e061c085839b047e0d741e181db032a09dc0ad84bb11a2089211fc8030efe007439c818702ba12b406b809f02160e6c1ae827706f2007c02d823f04f209c41278af31532048213bc1d9006109c62158b72849f05743bf818701ae1f045798a99039d08fe23f823309be0764579422f821a0b42100c1fb05d1057600e80d7072e05720fdc1d9079105763bf801d030e035c04f815c830f1dfc401801d095a035c04f810b07361ce40e584750736057e03b801f082209f4181410b81ae1dfc00e896e81af200c00e84ad0efe1ce41c8815f030e02440fd89210bb601dc117810b0222035c1eb83050392093c3b1867683f7200c00e815f067e1dfc0c3839102c328ec490810b0621057e00e877f02be200c39c81608397176c208820082c30e4415a8277095a11d400f88db08220ee4069802682bf116c1c8815d80b6176a0adc41d0045027e00e880307320cb404f81a3104e08fc48e87070632208a04fc803065a01b61bb8822803b1dfc0af815d08b609fc036879b003a027c3e0406d8e72200c0ed81fb138e12b402687af015a01b413882da813f0dcc04f8822803b1f8439c801d100612b424a87f702b61f4c1ae802282bb057c3bf87e10e72007440180c1012228ec3e9815d02b60e643fb82e50391057e3bf801d10060a7c3e9815f03961fdc0b08827071e0d3440181d906e6208c39c81e30f360b7c027838106ce205216fc8030e721dfc1ae80528397057c1b98823100606b40f1879b076a027c3e0415f803a057c16f83e7035a0a7c3e980910396084440181d9069a1ce419741cb83961914170843685bf06b436a81588003000416f42678002099a0d7c0010c25045e0d78116841b083408b42238446045a054c0a9022d01860008060838b071408b402d800200b2008c011022d07460e88116825b0004096430d861a045a260c0010dcd029e053811685a70b4c08b40138002004a25fc001125d12f600085cc8877000421d44bb80022b420f5c1eb022d016e02d8116833b067408b417d800205f2014c001005112d6000867882cf00040b34125824a045a257c4c7022d04ae08b80010255048e08b8001024512b600086f2827f000409f44ab800220fa254c001141d127e000862c892b000431941638002058a249c0010c7d12462988116891b0004334448b8b62045a244c675022d121e000894e837300040dc44858922045a241c591022d12060008b3c88f7143408b440f881e045a1fcc00107f111ce0008a4288e30004324446f80021882236c00116b511ae0008b4888d3000454e44679086045a231c00112a103ae00080ea88c30004592445b954e045a22cca59022d112e52d81168893000423143a580020e9221bc0010d9d10d600088ce88631b0c08b40c38186045a212c0010c49107e2d0811687fb2c1c08b43f180022ad21f7ca9f022d0f9e545811687cb29dc08b43e194f6045a1dfc00114dd09ce1398116877328e408b43b7947a045a1dac00112810ece294811687631fec08b43a78002270a1d1c0010aa50e862958116873b149408b42138002084a1cac395022d0e6e1da81168733147408b43938aba045a1c8c563022d0e3e28c81168713145408b437f8a02045a1bec4ff022d0dce1c9811686b7000435d435780021ae2115c0010455))) (q (q (ReplayFast.packedGroup 6 0xb40a48009082e0cec0eb819e808b004422886950f920cf41b788e2808300441bf8041028e0cf41ac839705020044228836f0cae2e2a01ac1cf0f6100c600881ce805b000429681dd037628da001c09102ea20d40ff81c903821dd2000c0010766000c1648034804b0bec1f2848a800700d400083b3000612640124003806a0004001802580220e5a001c0010a5a0dfc01a8359008a0de401282d3138e000c00680b9005a097c5b88a04805b00041c9837f07ca2d5a012c0010a5a00d41ac804506fe069c1d9802509260a841db4025806a0d64012826504a9009601a83590491000e00083b3082a023a000c003000212141c88731004a00b401887cf106a0ebc14a4031890a00d41ca8292805b00d41ca84850b91009600083910e62000c242802508be20d2012c0010722103c0e484b110160ae425a87f2800700d400080030eee0e544b340038006000424283910e62117c04887768007000423d8035072a0e440168003081e1cc41768024805b072420381470f9e10dc22087f2804b072423d8035072a214413d811b0259000e23d8035072a072409f875705da2142000c0010242073c3dd400180d21cc40168003000200940188b3700a20174216830d0a7e0fe2018c37f00fe013404b8031111a0b8c2294031806a0e5c398837f03da09b40738359006101fe398805100ba10b421f80e680bb0dfc03d405186fe0202012c02d006a00040348003004a00a424a84230fe61ff402e880b01ee201a012c37f03ee075401a883d10f500060018069005a0dfc01a834d0002271c0fb82bd0f0d0006016834d061a14fc01a837300d2014400080fb07f1000601a806906e600b41a6830d00a21254082800306fe14fc29e8025092e11441b781f303ee1e1c1528ab10506133436e81f90d4e00044b58899115222842a584b480a314fc1bf8a8700a207540fb4003806a000c162897c800700b403f853f04220c3420781c9028e000a03fc06906fe024c1f781e7111a07cc03f8731005a257403d848701560b740c98aac815700d41b9834d00a20c32049c07f005a1cc4034837f006a10cc0aa8445087a039c0e183730dc22a1c4ae8a451186095203fc02d00d200d403f80f901fe02ac0f98433088a039c1b98aa310f501fe016873100d20dfc03f84290866036a03fc0690e6200b4049815500fd024e1bf81f30103223403d407f861a00b4398806906fe00d4222843d01ce070c012837301322a8c05c88c300fe2914072407f80d2008400d817d0f9e1ff405e8217086d01a6016807f069a0c3429f806907f20c3411583a302ae2ccc2bf4069805a01fc1a6830d0a7e00d41b9802506fe012c07e810110ce2a1c06e86d503aa27f4057816303ea1b94034407f80ea1cc4016803500fe0c34073853f0102024c06b857f017e199a06bc10307f1024e0f483c8810301fc073873106fe1384009826c80ff01fc2558081021e07bc43d4081805a01fc398824d002612ac1a880350cce02044e384bf0fba2bca03fc02d06a2259c01a407582122cdc11540518a7e0adc232402d812600d41b982c9061a14fc01681ab08e203ba016c03501260b24186853f06e600b403b88c301de219c0dc402d812600d439882c9061a0dcc06b802d097601440e981d5107a03bc29f8a87017220e444580e480a30dfc1e8402d806a024c164873106e601fc203837f00ea04a40288265005a0a0c074402d861a1cc41bf829b003620e4221802c8253024c01a837301dd03a655883d080a301d406b803501260b24186853f077e01441d3887a80a300d4049837305920c3429e82c500fe101c02880e5135e03a405c4075806a024c398837f06e62a8c03a83d081af024c01a82c900961cc41bf848708861f6a049c905012601fc203847501cd024e01a839700fe101c1bf81090e620d6423a84810326110c0b2407f806a024c1cb86ab01ae0a2c03f40d78d4e00d404983970d560a2c15d8803152a054c1ab40938d4e1aac1a28267006a0dcc35a815306b6129c1e0408181b2060c38b83e280ff1c2c19883211005018e10884a1006e0532022c475076500d601a8063008a201404083450586051c14a888706c62222031c03506fe0c0415f804506fe0c041a2845505ce0724401806301ae225a031c045028e20141ed864506c6221a022c045083e004c1bf82ff008a124c0278301006a0d1429f85350a7a018c0f383d50429011603f804506fe0c0401a834501260bfc29f85350a7a018c20f85bf036e079c10a404580fe0dfc1808035068a024c17f853d0a7e14d40988137008a05c401a809305ce201420f8129101501160318035012601fc02282e7083e0a3c4638806826f0dfc2238215026e08240074131826200d2022c0350126018c02282ae80ff00d404985bb083e00d4049843500c60a3c01a80930d6100d6173803500fd04c603180458fb62ab41a2825a806b124c2408803008a24f401a406380c604c4243849312b104c6031814106fe0bfc29f853d06020b9c09881f882830dfc18082e70366256c1a6807e80c70dfc17382ff0602201429e853f028206cc1a6843900fe121c2498b4500c505060cc8197090e124c0d68b4513122714401834d006904ee20583f50d6104c61a2807e825316941b883ac81b70e3453c40d7914e0d140a3813f084e2222049c34d073901fe04980d71006) (ReplayFast.packedGroup 6 0x12ac031822d075d00b6016849708a20142031c00d000600bc1b7849708a2041401b80518d4e1b745244037800a1ad2001c02f06fa029c1fe8003024e00341be83fd0006029c01781470f32199c2d581c9009e006c0b6805c80070004006832d005e0df41fe80a7000600dc05a817900020df400680a707fa00bc1968003006e072405a833908ae07c400d81050ec60144252837d07fa004419a8063017a02ea031c4f90cb50146000837d07fa00bc00680a7016a0ce422b81f100360cb41498003006e07243b1832b06de11340ab874b063a087c56f866e800700041be83fd001a029c1968161005e02d419c845700a207c400d814b0892000c3068793076a0642028c77f0f0a094c3bd40378f320a4c1d7803701e22242022c253104900be0068005005e0e9c1fd80418cce0c2201fc001122208b2017c02f001a000419680a70022079434a803f07760f1c10580af08be197434581ff0d6a04743be403f89d214cc2b9892a805f0fec1be812108da00441fe893d06110036017837d07360e4429f8495024212ec01f8041001a11cc08880370b66030406f80f906450036020837d07360e44090803f005e14fc08284a9059a0a9400686390fd21bbc019817c801b00041be839b07220b34152853f0a7a14d4569843107f6050c4ce83bd001a0fa410e8383008a037c43381850d4e18d40a787ef040a0eaa020c001007e0df41cd8391074e048424a802f0a6a14f424f85b3008210c40a1893d06720e2a020c03f06fa0e6c1c8849f005e125409085b3052500fe1be839b07220e9c0908495005e00fc24f85b306fa0e6c5b7853507620144020836080a30df4270826d061100fe1be839b072204845b783a7097614d41d8842106760a1c45884b7136100be1be839b072214fc29a803f02422dbc028827f084200bc03b833a80bf098416c80ac807f01441be839b07220e9c25d853d020a00fc0a582cd00be0c7c254806705d6125c50e82350d4e0cac0f0403f86fa0e6c1c881210a7e14d403183790daa26c4238803f01fa0e8a031c00106fa0e6c0e485350a7a017c0a38201054a01dc1be839b0a7e0e4423881c90a7a017c0a38451052a018c141801b093605ac35387630d560dec206866e80c7125c1be839b072214fc00786a7043a0cac1bd857680bf0a240a2843080a30dfc1cd8391074e127c028837700da20ac129893d102d01461bf839b072204841d38051073e09e4032405186fe0e6c1c883a702422dbc29f8535005e0106000837f085e24f419c402f86c22a04063812a804300bc02083510042051c0e48051007e05ac02ec7630cb90146000802106a2051c0e481dd013900be000802f00420d440a381c904ee0272020c001005e0e64010804100be0c4c4fc403986c20a340958313007101061a68351000e0d841a38297006b006c09540318256112a010c001069a0e6401780310042048401a802b056500d6000834d07320d441498031805e00141d784a1024211241dc8469005618d411e86950f02001434c8087042e06ba017c73b12461c8a010c021004a001a016c0050e050096108834d06a2112c1a380a9041a0d4c0954021869a0d4400283a7092a127c031800704c224f4004c32502b9001e1a68351052500161c9801100120ec4003800506a206740108051014204840d48491052500860e48009072600140ce83b106a2051c0128021005a048c033800a8043002400281eb076100160108007004a00241d88011005a12ec1d3849509121c140028361069217f404c82110b6e0272002c02d0246019c0088495004a0024353800506f6004422883b108aa1f8c411813d04320f8436e813b0d550016010802d0246019c0088495004a00241d883930a5a0ebc01887e3028e1af41a2841b000a00ba018c02d020a0044353800906ee0e1433783e10d220d6c2cc8692805b001c00480510141008600083b703be002400881210142001e003800900420f841c9819d0a5a0dfc23c8aa28043001c00483b10a5a0dfc0e5400780ee00040038009004a0ec400883930a5a0dfc0ad805100420d2c2c089690059008601a837f00120e4c010819d076e089c0038089045202e41d88051006209fc296815b036a128c0208011092a058c1584041804a00240c88b4700d500860188009076214b4003847500420de41cf4021800214b41bf802108fd00d61db8001001200c41d8837f0a5a056c00380890116009422a80110726075c0ef833b08060fcc071827f03061b742fd86a700d606fc0ff86ed0b2e172c20486aa800f001c2f580110242009400483b1072614b41bf8b1b03aa0d241c180710826104420283a100d6060408b81c8806300241d8837f0a5a057a016c1c900d5009604f80008013000419f8009004a01040e48493024a122a012c001067e002402e8025006200d451d80770dde00b418781c905d101760008011092a010201ac001067e002401a83b6806300440908091006101461938000806320d4018876e808b08441df4041813e0ba2012c00100120cfc00883930a5a0d641af802d004900d60008011072614b40ee802585d2072424a80e100690026000852d06fe00241ac81930c6e00860eb83b6801300040208021067e00441c9852d072e0b1415e8009050212840a4814b031a0092004c011072e0af4022800100420e4c296837f069e)) (q (ReplayFast.packedGroup 6 0xd0c1b583a9008a210200cc0390032092c00c800907b200e400f8029007e271c00d808d145d006e044801a807f00341ec8029003200e42b58027042200fc2d680d8807f0d7c004402785ee0d2a00dcb3701710066004835f003600640048039003e00a413182ab054e298c4d8804d0026010c013883b15c605141ac80010f59009e4e380b9079607542c2401b8032002401c801f00520dfc05a835f06b2006c194829106761d6c00a807900f9006e004801f06b20d7c05a8029003200e41bf800d032600543d6802704d200fc00d80cf052e09441a5403f8076036200cc009003e00a412e835f003200ee4e3807c803309941ac835f01b20bc400c40398012007c0148039015a097c4e3825d06be01f201cc3d9006b23ac12f400987b2003400483190e7600d40b8826116da0254056834b019a28fa01ac3d9064a20a2004c319001a0dfc1cd80290e7600e40278049009a004c01d803500b600240e6843908561f8c03d89df032500ee014803a807300e401dc00d06fe0e6c13080850546007408c83dd021500e649e8008806b2414004402987b2000c1d382ad0052017c00483d9093d00a61ec849f003e000c1d382ad09760dfc05a8359005212541748057032500ce03980cd016d008e07c8ad480430c94407400d804a0e44006803304fe0084001849f0345008601c803304fe09e4145853500460a340978ab1032600ec2018073007e00cc13f828b025e008401a403f8a6a009449e83c909260ba2010c03304fe0094006828b0726002425780208077008c012800d00660a2c29a827f007204bc0c9853d0a7e0e4448281a30902016417a87d905aa066c2604039872200cc13f800d04f20094145826106c20bf426e83490072068c59b8059095e0bd43eb80b3036100e6012802314cd00d6019827f001a09e45b68ab1004a0a2c29a8023015a097c03984af06da068a019c033006a00ec0ff40358072072401a853f004600340b88261015a097c11d821a807300cc01c83930722003401f820f05ad00fe01c8391001a0f4c01d833306f620a201dc391001a08bc3534039806a14d40128023001a05c413080ad04be064c5b6807304ca04cc174403387260e441d38032806b14d40128391001a0a1413e82bb006a298c0d1814b137d00d629a80250722003414282bb034626c44df4033804a0e440068003066e16ec02f82cd001100c60a986a68017002c001803100660014246403384c2000c139832504e6284c418403180160d842698391171a0ff2017c4f90a99002e13a800300160abc465845b074d00060fd800080570154000402980a60002013c1d9000100961cc800080470e24000401f867e0002006c32d0001002e000800704fe09d4142800b001a0e641638a030929003600689ba8017001c13f8275050a002c4dd827f001b0dfc1fe84a88017000413f82750076002c142835d003e2584001838f073211e4099800d117207f2006c001004600ec001847d01a6075c1a5833b094604e4202400b841608e40218915122d001e003828b04fa00ec005820b04722dda005c01f0016001c145800d01a60d740018183001e068c1258021811a06c2007c001073210641a5400d88da03cc013400b818a28fa003c0030016001a004c45b0011002e005835d0006019c175808d08d60034110400b86ba000c52b8245018a0884005808d001b11d40d8400b8006001e23a81a2800700041be8003067e0d441a6800d001e001c05481350042060423f8233153207645798a09001500860008003069a0d44007830b067e001c1b080351395001e00780070005003e001834d06a2003c01084d909b600a407a825916ed0086000800f00060d341a88631067e0df40e5895d0041003e000800307320cfc0548025007200ac044808b01520d4413c834d025e0de4007402b801a009e22d8120804b000400180a9073200ac321400d8002000c1a6849f004a0034054806706a20e641be82f505e60a3401880ed0696258413b80d3097a2bd401340258002000c1a6800d01520cfc033839904060cc408a8b1d01d60f145b78af304ee171409580250bed0036590800c805b1ba4314836506d10036001834d00520df40e5800100060d3424f800d02260d4419f863101320082014c1c5000100360008003069a127c1cc833f08c202440104003801a000c1628028800700040068003097600cc1d38121005e0414002803f0a8625a406480d500a201740f1806310b2137420080830b5e00b44f88019002a060a016c32b06de0dcc1418451005a0d040c14063800612ec00283a7096d01761be89ce80a3000c00683a70ccd00fe0008005001a000c25d83a7065a00fc1a584d712222794562826b061100fe000837d0a6e00fc1218401001a000c1d3837d0cce113a01fc03f000200cc0178147000612ec0e382e8807f00040aa848f001a000c09084bb0066071c017836f020a00fc0078051092e11440a380050d4e25ac05783cf096a02f43e64051800205540068003007e003c01984b3005e051c25d81c706e62c3c17c805c807f00cc017803f051a128a01fc033001a000c017803f072d01062208a5e807f0a0c251403380020034001812104220e9c25d802f065a014401f834b000a125425b818f136205cc0c880d102ce00cc2388b1300810146000800d00060e9c090832d000a) (q (ReplayFast.packedGroup 5 0x13e42208595139a22dc25385510d620f4c10581790ec9000e01b80010d2a000427c8007010a00242a78551106a0ae41e9800307ce082c015846702fd00261ba80070c0e169c0048af90d1500260008607072220d42d389f3060d001e0008007000a1ad434a81ff00120e1c0058107021a186c353839103ca16a41e383bb060e1a2a005c0a31581002600286b503fe0dfc1fe8030800f000400280070d4e1ad434a81ff021a170a003c317000a1ad40ff82170002001435a84f903fe19740e481c1139a1dd425386d51476166c18886b08003001400083730016001c006837f00020dcc59a839a800f00041b9800b00020a141b9800700120214006837f07360b1c00e827f07421a9c36e81ff021a004c0078001000e0024042800d06fe0dcc1cd82c7003a1a9c13f81ff021a004c14286dd079a0f6c065874f0081004e353827f06e600341d086a90d120f7c25384b110e5003e353800f09ce155c30386b50d62129c017400f8d5e054c1aa400980020dcc13f836100160a1c1a480a1138e026441d8ae0800f0004006837f06e60e6c22a827f07420a140908007001209841b082410692028404c804b009a12e400786b10dba1632007c12108de1f040bd86a710e60f6c43b4009800200341bf83730736115413f82850b3a10841ae8287147e239400481fd07e2004c0c18663048206940078b77090e0cec03083f30581003e090846300d50026000828711ca28fc0068373050a16742f5812104fe0e840ac81b3008e06b43318191015a06f40374007801a0dfc0008373058e0e6a000c37f0002030c0044001801e0054000801f002e00641b080070036008405286a68043003410883ed053a009a00dc01f003200541b0800f049600340e48a9b003602240e4801f06c2001c058801f16da0dfc006828b007a038a00dc37f0036060200cc01509b2006400180210046029410988db0875008e26c80190042000c00f800d0046119c071402389b20dfc00a84e108ee0064010811308b2003c001801f039200b425a812d07a608f41654021893e005200dc21305e60d2a00cc015003e003c000800d07da1c2c03a8021042e0cca00bc01f001e0054006801700462b541f68b36802f007c006836116da092c2fd8033002e01cc51f81a101720d2c1798b1c801f003c00a837f018600d2007c171003e2db4130820b001a02b412f8a3f019a0994007834b05de0c5200ac00108b61a9a004c6a70003002401c801f000202341e6882e800300241ac835f005200e400c801b003e0054482893d00260c6c02189b1000226fc2e087ac802b00ec00a401b87b2007c1b782cf04ba092c08f8425079a) (ReplayFast.packedGroup 3 0x2000c00483510d610006003800b0d4e0044508800b0d4e00442118001105a2684002880c801700dc0ff84f7094e043432d4001800600240008345070e1a52004c6ab0012002c0e48407028e07fc2208003004a007c14a8883001a06741c3400d8002000c0ff800b080e0a5432e8237004a115423a86b10276166422881051669002e0008003004a1a54005800d04ae0eec183400d800611542c3400b80021a5400184550d160f1c2c3400980021a52003c01f000500160c586b4800700dc0c58001000e001400184510d4e1ad434a8385048e026c4864003800600141bf83fd0392197435a81ff0462))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18259 : (runProg 6 (evenMask 217) (s18259,get4 s18259 0) p18259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h56 h64 h68 h76 h84 h90 h91 h93 h98 h107 h110 h111 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u29 := (R (R (R (R (R Z5337 u26 26) u56 56) u90 90) u93 93) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5412 u26 26) u56 56) u90 90) u117 117) u120 120)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s18259 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u121 Z2547 121),Z3878⟩,⟨⟨(R u65 Z431 65),Z7515,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u98 Z1750 98),(R u53 Z2731 53),(R (R Z5361 u26 26) u90 90)⟩,⟨(R u71 Z745 71),(R u7 Z1984 7),(R u121 (R u91 Z3048 91) 121),(R (R Z5786 u56 56) u120 120)⟩,⟨Z1103,(R u43 (R u12 Z2252 12) 43),Z3443,(R (R Z6744 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z6872 u4 4) u68 68),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u91 Z1586 91),Z2608,Z4985⟩,⟨⟨(R u12 Z559 12),(R Z7739 u28 28),(R u12 Z559 12),(R u12 Z559 12)⟩,(R u43 Z1773 43),(R u126 Z2818 126),(R (R Z5396 u26 26) u90 90)⟩,⟨(R Z807 u76 76),Z2041,Z3117,(R (R Z5960 u4 4) u68 68)⟩,⟨(R u7 Z1139 7),Z2295,Z3661,(R (R Z6762 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6990,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1639,Z2656,Z5020⟩,⟨Z657,Z1849,(R u57 Z2945 57),(R (R Z5635 u56 56) u120 120)⟩,⟨Z897,(R u57 Z2089 57),(R u126 Z3206 126),(R (R Z6028 u4 4) u68 68)⟩,⟨(R u20 Z1193 20),(R u62 Z2360 62),Z3758,(R (R Z6788 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7250 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u1 Z1672 1),(R u20 Z2676 20),(R (R Z5207 u26 26) u90 90)⟩,⟨(R Z704 u110 110),(R (R Z1922 u69 69) u117 117),(R u121 Z2963 121),(R (R Z5705 u56 56) u120 120)⟩,⟨(R u20 Z983 20),(R Z2185 u110 110),(R u126 Z3294 126),(R (R Z6713 u4 4) u68 68)⟩,⟨(R u91 Z1374 91),(R Z2475 u64 64),Z3833,(R (R Z6813 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z2581 u34 34),Z3885⟩,⟨⟨Z473,(R (R Z7528 u28 28) u111 111),Z473,Z473⟩,(R u98 Z1754 98),(R (R u53 Z2741 53) u61 61),(R (R Z5368 u26 26) u90 90)⟩,⟨(R u12 Z771 12),(R u7 Z1993 7),Z3071,(R (R Z5844 u56 56) u120 120)⟩,⟨Z1115,(R u12 Z2258 12),Z3501,(R (R Z6749 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R (R Z6878 u4 4) u68 68) u111 111),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u91 Z1598 91),Z2640,Z4994⟩,⟨⟨(R Z621 u5 5),(R Z7768 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1814 u67 67),(R u53 Z2840 53),(R (R Z5402 u26 26) u90 90)⟩,⟨(R u65 Z840 65),Z2067,Z3121,(R (R Z5976 u4 4) u68 68)⟩,⟨(R u7 Z1149 7),(R Z2316 u61 61),Z3710,(R (R Z6770 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7072 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1644,Z2660,Z5041⟩,⟨Z681,(R u98 Z1858 98),(R u121 Z2951 121),(R (R Z5651 u56 56) u120 120)⟩,⟨(R (R Z914 u84 84) u90 90),(R u121 Z2119 121),Z3230,Z6236⟩,⟨(R (R Z1230 u84 84) u120 120),(R u62 Z2367 62),Z3763,(R (R Z6793 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z7356 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u98 (R u65 Z1695 65) 98),(R u20 Z2686 20),(R (R Z5255 u56 56) u120 120)⟩,⟨(R u7 Z713 7),Z1933,(R u62 (R u57 Z2971 57) 62),(R (R Z5714 u56 56) u120 120)⟩,⟨Z1050,(R u43 Z2207 43),Z3320,(R (R (R Z6721 u4 4) u28 28) u68 68)⟩,⟨(R u91 Z1378 91),Z2500,Z3860,(R (R Z6818 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6854 u4 4) u68 68),Z35,Z35⟩,(R u126 Z1546 126),(R u98 Z2589 98),Z4929⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z7639,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u98 Z1758 98),(R u62 (R u53 Z2777 53) 62),(R (R Z5376 u26 26) u90 90)⟩,⟨Z787,(R u71 Z2007 71),(R (R Z3097 u28 28) u64 64),(R (R Z5861 u56 56) u120 120)⟩,⟨Z1123,Z2280,Z3610,(R (R Z6753 u4 4) u68 68)⟩⟩,⟨⟨⟨Z289,(R (R (R Z6882 u4 4) u68 68) u111 111),Z289,Z289⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2645,Z5004⟩,⟨(R (R Z646 u69 69) u93 93),Z1818,(R (R Z2872 u117 117) u120 120),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u65 Z849 65),(R Z2077 u120 120),(R u62 Z3191 62),(R (R (R Z5992 u4 4) u28 28) u68 68)⟩,⟨(R u71 Z1165 71),(R (R Z2342 u110 110) u111 111),Z3733,(R (R (R Z6776 u4 4) u68 68) u111 111)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7118 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1651,Z2664,(R (R Z5055 u56 56) u120 120)⟩,⟨Z689,Z1873,(R u121 Z2955 121),Z5661⟩,⟨(R u91 Z954 91),(R Z2157 u34 34),(R (R Z3234 u61 61) u64 64),Z6408⟩,⟨Z1235,(R u43 Z2407 43),Z3782,(R (R Z6799 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z7484,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1703 65),Z2706,(R (R Z5289 u56 56) u120 120)⟩,⟨(R u7 Z720 7),(R u98 Z1957 98),(R u57 Z3019 57),(R (R Z5735 u56 56) u120 120)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u43 Z2243 43),Z3372,(R (R Z6734 u4 4) u68 68)⟩,⟨(R u91 Z1386 91),(R Z2506 u110 110),Z3864,(R (R (R Z6826 u4 4) u68 68) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R (R Z6866 u4 4) u68 68) u111 111),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u29 Z1568 29),(R u98 Z2598 98),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z7695 u28 28),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R u98 Z1762 98),(R u62 Z2790 62),(R (R Z5381 u26 26) u90 90)⟩,⟨Z799,(R u71 Z2019 71),Z3106,(R (R Z5872 u56 56) u120 120)⟩,⟨Z1127,(R (R Z2291 u76 76) u107 107),Z3616,(R (R Z6758 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6978,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1634,Z2649,Z5011⟩,⟨(R (R Z651 u69 69) u93 93),Z1835,(R Z2876 u120 120),(R (R Z5605 u56 56) u120 120)⟩,⟨(R u65 Z856 65),(R Z2081 u120 120),(R u126 Z3199 126),(R (R Z6012 u4 4) u68 68)⟩,⟨(R u71 Z1172 71),(R u62 Z2351 62),Z3750,(R (R Z6782 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7170 u111 111),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1655,Z2669,(R (R Z5198 u26 26) u90 90)⟩,⟨(R Z700 u110 110),Z1908,(R u121 Z2959 121),Z5693⟩,⟨(R (R Z966 u67 67) u84 84),(R u98 Z2164 98),(R Z3260 u111 111),(R Z6592 u111 111)⟩,⟨(R u91 Z1369 91),Z2454,Z3805,(R (R Z6804 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z7491 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u98 Z1743 98),(R (R Z2717 u84 84) u120 120),(R (R Z5311 u56 56) u120 120)⟩,⟨(R u71 Z733 71),(R u98 Z1969 98),(R u57 (R u43 Z3030 43) 57),(R (R Z5751 u56 56) u120 120)⟩,⟨Z1079,(R u43 Z2248 43),Z3385,(R (R Z6739 u4 4) u68 68)⟩,⟨(R u91 Z1391 91),(R u57 (R u53 Z2518 53) 57),Z3874,(R (R Z6835 u4 4) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u29 Z1458 29),(R u121 Z2548 121),Z3880⟩,⟨⟨Z436,Z7518,Z436,Z436⟩,(R u98 Z1751 98),(R u53 Z2735 53),(R (R Z5363 u26 26) u90 90)⟩,⟨(R u71 Z748 71),(R u7 Z1987 7),(R u121 Z3055 121),(R (R Z5787 u56 56) u120 120)⟩,⟨Z1105,Z2254,Z3449,(R (R (R Z6745 u4 4) u68 68) u111 111)⟩⟩,⟨⟨⟨Z247,(R (R Z6874 u4 4) u68 68),Z247,Z247⟩,Z1588,Z2613,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R Z7750 u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,(R Z1788 u3 3),(R (R Z2821 u117 117) u120 120),(R (R Z5397 u26 26) u90 90)⟩,⟨(R Z809 u76 76),Z2057,Z3118,(R (R Z5964 u4 4) u68 68)⟩,⟨(R u7 Z1143 7),Z2297,Z3663,(R (R Z6763 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6996 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1640,Z2657,(R (R Z5033 u56 56) u120 120)⟩,⟨Z663,Z1850,(R u57 Z2946 57),Z5637⟩,⟨Z909,(R u57 (R u43 Z2095 43) 57),(R u126 Z3208 126),Z6172⟩,⟨Z1210,(R u62 Z2362 62),Z3759,(R (R Z6789 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z7251 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u98 (R u65 Z1689 65) 98),Z2680,Z5239⟩,⟨Z705,(R (R Z1923 u69 69) u117 117),(R u121 Z2964 121),(R (R Z5706 u56 56) u120 120)⟩,⟨Z1023,(R u43 Z2194 43),(R u126 Z3302 126),(R (R Z6717 u4 4) u68 68)⟩,⟨(R u91 Z1375 91),(R Z2477 u64 64),Z3854,(R (R Z6814 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R u29 Z1471 29) u30 30) u61 61),Z2582,Z3886⟩,⟨⟨Z484,(R Z7529 u28 28),Z484,Z484⟩,(R u98 Z1755 98),(R (R u53 Z2743 53) u61 61),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z774,(R u7 Z1995 7),(R Z3092 u64 64),(R (R Z5851 u56 56) u120 120)⟩,⟨Z1118,(R u12 Z2260 12),Z3528,(R (R Z6750 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z6879 u4 4) u68 68),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1603 u93 93),Z2642,Z4995⟩,⟨⟨Z626,(R Z7827 u111 111),Z626,Z626⟩,(R (R Z1815 u67 67) u107 107),(R Z2850 u56 56),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u65 Z843 65),Z2069,Z3123,(R (R Z5980 u4 4) u68 68)⟩,⟨(R u71 Z1158 71),(R Z2318 u61 61),Z3713,(R (R Z6772 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7083,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1646,Z2661,(R (R Z5044 u56 56) u120 120)⟩,⟨Z683,Z1861,(R u121 Z2952 121),Z5655⟩,⟨(R Z915 u90 90),(R u121 Z2126 121),Z3231,Z6260⟩,⟨(R (R Z1231 u84 84) u120 120),(R u62 Z2368 62),Z3776,(R (R Z6794 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7451 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1698 65),Z2694,Z5260⟩,⟨(R u7 Z714 7),(R u98 Z1951 98),(R u126 (R u121 Z2992 121) 126),Z5716⟩,⟨(R (R Z1070 u69 69) u93 93),(R u43 Z2210 43),Z3322,(R (R Z6731 u4 4) u68 68)⟩,⟨(R u91 Z1379 91),(R (R Z2501 u110 110) u111 111),Z3861,(R (R (R Z6819 u4 4) u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6863 u4 4) u68 68),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1547 u90 90) u93 93),Z2590,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z7641,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u98 Z1759 98),(R u62 (R u53 Z2780 53) 62),(R (R Z5377 u26 26) u90 90)⟩,⟨Z788,(R u71 Z2010 71),Z3102,(R (R Z5866 u56 56) u120 120)⟩,⟨Z1124,Z2282,Z3613,(R (R (R Z6754 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨Z290,Z6955,Z290,Z290⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2646,Z5005⟩,⟨(R Z647 u69 69),Z1823,(R (R Z2873 u117 117) u120 120),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u65 Z851 65),Z2078,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5996 u4 4) u68 68)⟩,⟨(R u71 Z1167 71),(R (R Z2344 u110 110) u111 111),Z3735,(R (R Z6777 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7130 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1652,Z2665,(R (R Z5195 u26 26) u90 90)⟩,⟨Z690,(R u53 Z1879 53),(R u121 Z2956 121),Z5665⟩,⟨Z956,Z2159,Z3246,Z6468⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u43 Z2413 43),Z3783,(R (R Z6801 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z7485,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1704 65),(R (R Z2714 u84 84) u120 120),(R (R Z5295 u56 56) u120 120)⟩,⟨(R u7 Z722 7),(R u98 Z1962 98),(R u57 Z3020 57),(R (R Z5740 u56 56) u120 120)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u43 Z2245 43),Z3373,(R (R Z6735 u4 4) u68 68)⟩,⟨(R u91 Z1388 91),Z2507,Z3866,(R (R (R Z6829 u4 4) u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z6867 u4 4) u68 68),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R Z1578 u27 27),Z2599,(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u12 Z547 12),Z7714,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u98 Z1763 98),(R u62 Z2792 62),(R (R Z5390 u26 26) u90 90)⟩,⟨Z800,(R u71 Z2022 71),Z3114,(R (R Z5874 u4 4) u68 68)⟩,⟨Z1128,(R (R Z2292 u76 76) u107 107),Z3619,(R (R Z6759 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6980,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1635,Z2651,Z5013⟩,⟨Z652,(R u98 Z1845 98),(R Z2877 u117 117),(R (R Z5614 u56 56) u120 120)⟩,⟨Z859,(R Z2082 u120 120),(R u126 Z3200 126),(R (R Z6016 u4 4) u68 68)⟩,⟨(R u71 Z1174 71),(R u62 Z2354 62),Z3754,(R (R (R Z6783 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z7241,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1656,(R u20 Z2670 20),(R (R Z5201 u26 26) u90 90)⟩,⟨(R Z701 u110 110),(R Z1919 u69 69),(R u121 Z2960 121),(R (R Z5695 u56 56) u120 120)⟩,⟨(R u20 Z971 20),Z2166,(R Z3263 u111 111),Z6632⟩,⟨(R u91 Z1370 91),Z2459,Z3823,(R (R Z6807 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z7508,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u98 Z1744 98),(R (R Z2718 u84 84) u120 120),(R (R Z5346 u26 26) u90 90)⟩,⟨(R u71 Z736 71),(R Z1974 u110 110),(R u57 (R u43 Z3032 43) 57),Z5761⟩,⟨Z1082,(R u43 (R u12 Z2249 12) 43),Z3386,(R (R Z6741 u4 4) u68 68)⟩,⟨(R u91 Z1392 91),(R u121 Z2535 121),Z3875,(R (R Z6837 u4 4) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6844 u4 4) u28 28) u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u29 Z1461 29),(R Z2556 u117 117),Z3881⟩,⟨⟨Z440,Z7520,Z440,Z440⟩,(R u98 Z1752 98),(R u53 Z2738 53),(R (R Z5365 u26 26) u90 90)⟩,⟨Z758,(R u7 Z1990 7),(R u121 (R u91 Z3057 91) 121),Z5831⟩,⟨Z1108,(R u12 Z2255 12),Z3469,(R (R Z6746 u4 4) u68 68)⟩⟩,⟨⟨⟨Z267,(R (R (R Z6875 u4 4) u68 68) u111 111),Z267,Z267⟩,Z1589,Z2632,Z4990⟩,⟨⟨Z599,(R Z7764 u28 28),Z599,Z599⟩,Z1794,Z2825,(R (R Z5398 u26 26) u90 90)⟩,⟨(R Z810 u76 76),Z2058,Z3119,(R (R Z5968 u4 4) u68 68)⟩,⟨(R u7 Z1146 7),Z2306,Z3707,(R (R Z6764 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6999 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1641,Z2658,Z5035⟩,⟨Z679,(R u98 Z1855 98),(R (R u57 Z2948 57) u61 61),(R (R Z5640 u56 56) u120 120)⟩,⟨(R (R Z911 u84 84) u90 90),(R u121 Z2115 121),(R u126 (R Z3210 u110 110) 126),Z6176⟩,⟨Z1222,(R u62 Z2364 62),Z3760,(R (R (R Z6790 u4 4) u68 68) u111 111)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z7279,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u98 (R u65 Z1692 65) 98),(R u20 Z2681 20),(R (R Z5244 u56 56) u120 120)⟩,⟨(R u7 Z707 7),Z1924,(R u62 (R u57 Z2966 57) 62),Z5709⟩,⟨(R u29 Z1025 29),(R u43 Z2196 43),(R u126 Z3303 126),(R (R Z6719 u4 4) u68 68)⟩,⟨(R u91 Z1376 91),(R Z2478 u64 64),Z3858,(R (R (R Z6815 u4 4) u68 68) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6852 u4 4) u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u126 Z1541 126),(R Z2585 u34 34),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7578 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u98 Z1756 98),(R (R u53 Z2744 53) u61 61),(R (R Z5371 u26 26) u90 90)⟩,⟨(R u12 Z777 12),(R u7 Z1996 7),(R (R Z3093 u28 28) u64 64),(R (R Z5854 u56 56) u120 120)⟩,⟨Z1119,(R u12 Z2261 12),Z3589,(R (R Z6751 u4 4) u68 68)⟩⟩,⟨⟨⟨Z287,(R (R Z6880 u4 4) u68 68),Z287,Z287⟩,Z1606,Z2643,(R (R Z4999 u56 56) u120 120)⟩,⟨⟨Z629,Z7851,Z629,Z629⟩,(R (R Z1816 u67 67) u107 107),Z2868,(R (R Z5406 u26 26) u90 90)⟩,⟨(R u65 Z845 65),Z2071,(R u126 (R u121 Z3151 121) 126),(R (R Z5984 u4 4) u68 68)⟩,⟨(R u71 Z1161 71),(R Z2320 u61 61),Z3719,(R (R Z6773 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7084,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1649,Z2662,(R (R Z5048 u56 56) u120 120)⟩,⟨Z684,(R Z1869 u68 68),(R u121 Z2953 121),Z5656⟩,⟨(R (R Z916 u84 84) u90 90),(R u121 Z2128 121),(R (R Z3232 u61 61) u64 64),(R Z6284 u111 111)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u43 Z2402 43),Z3778,(R (R Z6795 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z395 1),Z7472,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u65 Z1700 65),Z2695,(R (R Z5265 u56 56) u120 120)⟩,⟨(R u7 Z716 7),Z1954,(R u126 (R u121 Z2996 121) 126),Z5725⟩,⟨(R (R Z1072 u69 69) u117 117),(R u43 Z2212 43),Z3337,(R (R Z6732 u4 4) u68 68)⟩,⟨(R u91 Z1381 91),(R (R Z2503 u110 110) u111 111),Z3862,(R (R Z6823 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6864 u4 4) u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1553,(R u98 Z2592 98),(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7692 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u98 Z1760 98),(R u62 (R u53 Z2781 53) 62),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z794,(R u71 Z2013 71),Z3104,(R (R Z5867 u56 56) u120 120)⟩,⟨Z1125,Z2285,Z3614,(R (R Z6755 u4 4) u68 68)⟩⟩,⟨⟨⟨Z292,Z6957,Z292,Z292⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2647,(R (R Z5009 u56 56) u120 120)⟩,⟨(R (R Z649 u69 69) u93 93),Z1824,(R (R Z2874 u117 117) u120 120),(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u65 Z853 65),(R Z2079 u120 120),(R u126 Z3195 126),(R (R Z6004 u4 4) u68 68)⟩,⟨(R u71 Z1169 71),(R (R Z2345 u110 110) u111 111),Z3737,(R (R Z6779 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7156,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1653,Z2666,(R (R Z5196 u26 26) u90 90)⟩,⟨Z692,(R Z1893 u5 5),(R u121 Z2957 121),(R (R Z5669 u56 56) u120 120)⟩,⟨(R u91 Z958 91),(R Z2160 u34 34),(R Z3258 u111 111),Z6472⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u43 Z2420 43),Z3789,(R (R Z6802 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z7486 u111 111),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u98 Z1740 98),(R (R Z2715 u84 84) u120 120),(R (R Z5300 u56 56) u120 120)⟩,⟨(R u7 Z723 7),(R u98 Z1963 98),(R u57 (R u43 Z3021 43) 57),(R (R Z5744 u56 56) u120 120)⟩,⟨Z1076,(R u43 (R u12 Z2246 12) 43),Z3382,(R (R Z6737 u4 4) u68 68)⟩,⟨(R u91 Z1389 91),(R u57 Z2509 57),Z3868,(R (R Z6832 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R (R Z6869 u4 4) u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1584 91),(R u98 Z2602 98),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R u12 Z550 12),(R Z7715 u111 111),(R u12 Z550 12),(R u12 Z550 12)⟩,(R u98 Z1764 98),(R u126 Z2815 126),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R Z805 u76 76),(R Z2024 u111 111),Z3115,(R (R Z5956 u4 4) u68 68)⟩,⟨Z1129,(R (R Z2293 u76 76) u107 107),Z3620,(R (R Z6760 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6982 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1637,Z2652,Z5014⟩,⟨Z653,(R u98 Z1846 98),(R u57 Z2939 57),Z5631⟩,⟨Z864,Z2083,(R u126 Z3201 126),(R (R (R Z6020 u4 4) u68 68) u111 111)⟩,⟨(R u71 Z1175 71),(R u62 Z2356 62),Z3756,(R (R Z6786 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z7244,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1657,Z2674,(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R Z702 u110 110),(R (R Z1920 u69 69) u117 117),(R u121 Z2961 121),Z5696⟩,⟨(R u20 Z974 20),(R u98 Z2171 98),(R u126 Z3291 126),Z6636⟩,⟨(R u91 Z1372 91),Z2463,Z3824,(R (R (R Z6808 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R u65 Z428 65),Z7510,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u98 Z1746 98),(R u53 Z2723 53),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u71 Z739 71),Z1977,(R u121 Z3045 121),(R (R Z5771 u56 56) u120 120)⟩,⟨Z1088,(R u43 Z2250 43),Z3388,(R (R Z6742 u4 4) u68 68)⟩,⟨(R u91 Z1393 91),(R u121 Z2541 121),Z3876,(R (R (R Z6839 u4 4) u28 28) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z6845 u4 4) u28 28) u68 68) u111 111),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R u29 Z1469 29) u30 30) u61 61),Z2560,Z3882⟩,⟨⟨(R u12 Z453 12),(R Z7524 u28 28),(R u12 Z453 12),(R u12 Z453 12)⟩,(R u98 Z1753 98),(R (R u53 Z2740 53) u61 61),(R (R Z5366 u26 26) u90 90)⟩,⟨(R u12 Z770 12),(R u7 Z1992 7),(R u121 (R u91 Z3059 91) 121),(R (R Z5840 u56 56) u120 120)⟩,⟨Z1114,(R u12 Z2257 12),Z3470,(R (R Z6748 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z6876 u4 4) u68 68),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u91 Z1597 91),Z2634,Z4991⟩,⟨⟨(R u29 Z609 29),(R (R Z7766 u28 28) u111 111),(R u29 Z609 29),(R u29 Z609 29)⟩,(R (R Z1813 u67 67) u107 107),(R u53 Z2836 53),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u1 Z823 1),Z2061,Z3120,(R (R Z5972 u4 4) u68 68)⟩,⟨(R u7 Z1148 7),Z2310,Z3708,(R (R (R Z6769 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7051,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1643,Z2659,Z5036⟩,⟨Z680,(R u98 Z1856 98),(R u121 Z2949 121),(R (R Z5644 u56 56) u120 120)⟩,⟨(R (R Z912 u84 84) u90 90),(R u121 Z2117 121),Z3211,(R Z6224 u111 111)⟩,⟨(R Z1229 u84 84),(R u62 Z2365 62),Z3762,(R (R Z6791 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z7281,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u98 (R u65 Z1694 65) 98),(R u20 Z2682 20),Z5246⟩,⟨(R u7 Z710 7),Z1928,(R u62 (R u57 Z2970 57) 62),Z5710⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u43 Z2198 43),(R u126 Z3306 126),(R (R Z6720 u4 4) u68 68)⟩,⟨(R u91 Z1377 91),Z2498,Z3859,(R (R Z6816 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z6853 u4 4) u68 68) u111 111),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u126 Z1542 126),(R Z2586 u34 34),Z4926⟩,⟨⟨(R Z488 u76 76),(R Z7595 u28 28),(R Z488 u76 76),(R Z488 u76 76)⟩,(R u98 Z1757 98),Z2772,(R (R Z5372 u26 26) u90 90)⟩,⟨Z782,(R u7 Z1997 7),(R (R Z3094 u28 28) u64 64),(R (R Z5860 u56 56) u120 120)⟩,⟨Z1121,Z2279,Z3591,(R (R Z6752 u4 4) u68 68)⟩⟩,⟨⟨⟨Z288,(R (R (R Z6881 u4 4) u68 68) u111 111),Z288,Z288⟩,Z1614,Z2644,Z5002⟩,⟨Z632,(R (R Z1817 u67 67) u107 107),Z2869,(R (R Z5407 u26 26) u90 90)⟩,⟨(R u65 Z847 65),Z2074,(R u126 (R u121 Z3156 121) 126),(R (R Z5988 u4 4) u68 68)⟩,⟨(R u71 Z1163 71),Z2339,Z3722,(R (R Z6774 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z7107,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1650,Z2663,(R (R Z5054 u56 56) u120 120)⟩,⟨Z686,Z1871,(R u121 Z2954 121),(R (R Z5660 u56 56) u120 120)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z2131 u107 107),(R (R Z3233 u61 61) u64 64),Z6333⟩,⟨(R (R Z1234 u84 84) u120 120),Z2404,Z3780,(R (R (R Z6796 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R u1 Z404 1),(R Z7483 u111 111),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u65 Z1701 65),Z2700,(R (R Z5274 u56 56) u120 120)⟩,⟨(R u7 Z719 7),(R u98 Z1956 98),(R u126 (R u121 Z2997 121) 126),(R (R Z5729 u56 56) u120 120)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z2242,Z3341,(R (R Z6733 u4 4) u68 68)⟩,⟨(R u91 Z1384 91),(R (R Z2504 u110 110) u111 111),Z3863,(R (R Z6825 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z6865 u4 4) u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u29 Z1557 29),(R u98 Z2596 98),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u91 Z531 91),(R (R Z7694 u28 28) u111 111),(R u91 Z531 91),(R u91 Z531 91)⟩,(R u98 Z1761 98),(R u62 Z2789 62),(R (R Z5380 u26 26) u90 90)⟩,⟨Z798,(R u71 Z2016 71),Z3105,Z5868⟩,⟨Z1126,(R (R Z2290 u76 76) u107 107),Z3615,(R (R Z6757 u4 4) u68 68)⟩⟩,⟨⟨⟨Z293,Z6976,Z293,Z293⟩,Z1633,Z2648,Z5010⟩,⟨(R (R Z650 u69 69) u93 93),Z1826,(R (R Z2875 u117 117) u120 120),(R (R Z5595 u56 56) u120 120)⟩,⟨(R u65 Z854 65),(R Z2080 u120 120),(R u126 Z3197 126),(R (R Z6008 u4 4) u68 68)⟩,⟨(R u71 Z1171 71),(R Z2347 u111 111),Z3739,(R (R Z6780 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z7168,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1654,Z2668,(R (R Z5197 u26 26) u90 90)⟩,⟨Z695,Z1899,(R u121 Z2958 121),Z5685⟩,⟨(R u91 Z961 91),(R Z2161 u34 34),Z3259,(R Z6496 u28 28)⟩,⟨(R u91 Z1368 91),Z2425,Z3803,(R (R (R Z6803 u4 4) u68 68) u111 111)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z7487 u111 111),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u98 Z1741 98),(R Z2716 u84 84),(R (R Z5304 u56 56) u120 120)⟩,⟨(R u7 Z725 7),Z1966,(R u57 Z3029 57),(R (R Z5750 u56 56) u120 120)⟩,⟨Z1077,(R u43 Z2247 43),Z3384,(R (R (R Z6738 u4 4) u28 28) u68 68)⟩,⟨(R u91 Z1390 91),(R u57 (R u53 Z2512 53) 57),Z3873,(R (R Z6834 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z6871 u4 4) u68 68) u111 111),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,(R u91 Z1585 91),(R u98 Z2605 98),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R u12 Z553 12),(R Z7727 u111 111),(R u12 Z553 12),(R u12 Z553 12)⟩,(R u43 Z1770 43),(R u126 Z2816 126),(R (R Z5395 u26 26) u90 90)⟩,⟨(R Z806 u76 76),Z2030,Z3116,(R (R Z5957 u4 4) u68 68)⟩,⟨(R u7 Z1137 7),(R Z2294 u76 76),Z3645,(R (R (R Z6761 u4 4) u68 68) u111 111)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6988,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1638,Z2655,(R (R Z5018 u56 56) u120 120)⟩,⟨Z654,(R u98 Z1847 98),(R u57 Z2940 57),Z5632⟩,⟨(R u20 Z877 20),(R u57 (R u43 Z2086 43) 57),(R u126 Z3203 126),(R (R Z6024 u4 4) u68 68)⟩,⟨Z1182,(R u62 Z2358 62),Z3757,(R (R Z6787 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z7245 u111 111),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1658,(R u20 Z2675 20),(R (R Z5206 u26 26) u90 90)⟩,⟨(R Z703 u110 110),(R (R Z1921 u69 69) u117 117),(R u121 Z2962 121),(R (R Z5699 u56 56) u120 120)⟩,⟨(R u20 Z977 20),(R u98 Z2177 98),(R u126 Z3293 126),Z6656⟩,⟨(R u91 Z1373 91),Z2465,Z3830,(R (R Z6811 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z7512 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u98 Z1749 98),(R u53 Z2729 53),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u71 Z742 71),(R u7 Z1981 7),(R u121 Z3046 121),(R (R Z5780 u56 56) u120 120)⟩,⟨(R Z1098 u30 30),(R u43 (R u12 Z2251 12) 43),Z3434,(R (R Z6743 u4 4) u68 68)⟩,⟨(R u91 Z1427 91),(R u121 Z2542 121),Z3877,(R (R (R Z6841 u4 4) u28 28) u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18259 ok18259)
