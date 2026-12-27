import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s18763 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548781596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768634470540) (lf 1144026463994724428) (lf 96768634470540) (lf 96768634470540)) (lf 107598678076771388835266596) (lf 3506557)) (node (node (lf 7527046286980976582794) (lf 13422362676) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 140200551866543) (lf 693635714730115092) (lf 140200551866543) (lf 140200551866543)) (lf 140203773452463) (lf 136347495333899)) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (node (lf 119310502109321) (lf 828759097855049740) (lf 119310502109321) (lf 119310502109321)) (lf 69826438225983) (lf 7114227723)) (node (node (lf 2885984291) (lf 9372062984415078187066) (lf 2885984291) (lf 2885984291)) (node (lf 66526426882073) (lf 8781442903887011250214) (lf 66526426882073) (lf 66526426882073)) (lf 3473729) (lf 14630469656))) (node (node (node (lf 7158066364012550996100) (lf 119858310889516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477615) (lf 1144037459110920276) (lf 4362477615) (lf 4362477615)) (lf 131407277777063) (lf 105562444922904)) (node (node (lf 1695919) (lf 105560230330420) (lf 1695919) (lf 1695919)) (node (lf 12953575585) (lf 7969669054559328321544) (lf 12953575585) (lf 12953575585)) (lf 974899) (lf 15033491552)) (node (node (lf 15944730714125) (lf 119860458373196) (lf 15944730714125) (lf 15944730714125)) (node (lf 981897982089117834) (lf 5903651739295679725588) (lf 981897982089117834) (lf 981897982089117834)) (lf 2089153) (lf 1144034160575987723)) (node (node (lf 6778363941) (lf 1144019866924793920) (lf 6778363941) (lf 6778363941)) (node (lf 52232909840411) (lf 1044936280431722544) (lf 52232909840411) (lf 52232909840411)) (lf 3539285) (lf 123151745450008))) (node (node (node (lf 581639) (lf 8265060173910305767468) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 126450951569494) (lf 12550824099) (lf 12550824099)) (lf 860261) (lf 918820090991050763)) (node (node (lf 14161191059) (lf 119852807913524) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 12349145096) (lf 1613893) (lf 1613893)) (lf 958565) (lf 102260353220619)) (node (node (lf 2214846487) (lf 15033172054) (lf 2214846487) (lf 2214846487)) (node (lf 13893198023) (lf 8191327227616722354196) (lf 13893198023) (lf 13893198023)) (lf 3293455) (lf 136348770959466)) (node (node (lf 2617548809) (lf 918844280784126024) (lf 2617548809) (lf 2617548809)) (node (lf 69825498701911) (lf 14899675230) (lf 69825498701911) (lf 69825498701911)) (lf 3457381) (lf 1144039658134208536))) (node (node (node (lf 614411) (lf 8265123224305089069100) (lf 614411) (lf 614411)) (node (lf 11585104751532957843482) (lf 9150612004428334268512) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 893035) (lf 1144008871808172043)) (node (node (lf 10470203524) (lf 1117012562409111604) (lf 10470203524) (lf 10470203524)) (node (lf 927851487757353094) (lf 7010456379322219577356) (lf 927851487757353094) (lf 927851487757353094)) (lf 1693419988264583272) (lf 109960223178824)) (node (node (lf 35736342732825) (lf 139653010145376) (lf 35736342732825) (lf 35736342732825)) (node (lf 12544308436063486623764) (lf 12349292570) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3457325) (lf 1008900880973791256)) (node (node (lf 6862972516324592599178) (lf 1117002666804592712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 193520556818464) (lf 122060286967896) (lf 193520556818464) (lf 193520556818464)) (lf 3424627) (lf 900805694495195164)))) (node (node (node (node (lf 1335429) (lf 918828887084269612) (lf 1335429) (lf 1335429)) (node (lf 4228243495) (lf 125351037157460) (lf 4228243495) (lf 4228243495)) (lf 127558718603460) (lf 3408255)) (node (node (lf 1187975) (lf 14630469684) (lf 1187975) (lf 1187975)) (node (lf 1144019871287689374) (lf 101166881923120) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 139654017433774) (lf 12886007872)) (node (node (lf 85232590957989897410068490) (lf 119859653066816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 972888033719779464) (lf 7453367388276404027404) (lf 972888033719779464) (lf 972888033719779464)) (lf 14093884496544365527102) (lf 139646433132555)) (node (node (lf 11476967587) (lf 918839884214009920) (lf 11476967587) (lf 11476967587)) (node (lf 66526426865737) (lf 1044936279760633894) (lf 66526426865737) (lf 66526426865737)) (lf 3178821) (lf 1008908577555300376))) (node (node (node (lf 10000343173) (lf 136350985551916) (lf 10000343173) (lf 10000343173)) (node (lf 3288702993) (lf 136347495776340) (lf 3288702993) (lf 3288702993)) (lf 131407143297191) (lf 9060401176)) (node (node (lf 2214731785) (lf 109956934729780) (lf 2214731785) (lf 2214731785)) (node (lf 12953460897) (lf 7969714090555602108424) (lf 12953460897) (lf 12953460897)) (lf 811091) (lf 15436177510)) (node (node (lf 1279039888305635340) (lf 13691076684) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1495254455082893324) (lf 7305631310497920057364) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 139654621561024) (lf 1117015860944044039)) (node (node (lf 125905692565637) (lf 9150566950839874437184) (lf 125905692565637) (lf 125905692565637)) (node (lf 12765696388194831515674) (lf 8560181059691454447664) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3473755) (lf 119852807929880))) (node (node (node (lf 1630343) (lf 9371864818334892130348) (lf 1630343) (lf 1630343)) (node (lf 11363716796102272647188) (lf 8412724223781565628506) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 860233) (lf 85771235803164)) (node (node (lf 1220629) (lf 7114227764) (lf 1220629) (lf 1220629)) (node (lf 46734412128261) (lf 108860778528776) (lf 46734412128261) (lf 46734412128261)) (lf 8523817079) (lf 102263910383674)) (node (node (lf 4228112407) (lf 16643981398) (lf 4228112407) (lf 4228112407)) (node (lf 16040714439) (lf 8560009908611962896406) (lf 16040714439) (lf 16040714439)) (lf 3277083) (lf 1144050653250650123)) (node (node (lf 7046750217) (lf 109958277005384) (lf 7046750217) (lf 7046750217)) (node (lf 123710025195727) (lf 1071975470918910040) (lf 123710025195727) (lf 123710025195727)) (lf 3441003) (lf 864776894657495068))) (node (node (node (lf 1663115) (lf 8412724198492798189612) (lf 1663115) (lf 1663115)) (node (lf 104466155454634) (lf 9371981940512506298464) (lf 104466155454634) (lf 104466155454634)) (lf 893029) (lf 102263909990452)) (node (node (lf 86871553228934) (lf 123152416636980) (lf 86871553228934) (lf 86871553228934)) (node (lf 1646665) (lf 8781343810401557757964) (lf 1646665) (lf 1646665)) (lf 136905775325369) (lf 1008918473160097803)) (node (node (lf 53330676293649) (lf 15435907174) (lf 53330676293649) (lf 53330676293649)) (node (lf 48934106488855) (lf 8191327234213792120864) (lf 48934106488855) (lf 48934106488855)) (lf 3424565) (lf 5637570584)) (node (node (lf 26941055131685) (lf 112157300260940) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709958062240) (lf 8560289168072744091736) (lf 123709958062240) (lf 123709958062240)) (lf 3424633) (lf 1035913683047972892)))) (node (node (node (node (lf 1335431) (lf 94565113954348) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 1008926169741606996) (lf 16040468655) (lf 16040468655)) (lf 127558718357668) (lf 3539327)) (node (node (lf 1302667) (lf 16643981364) (lf 1302667) (lf 1302667)) (node (lf 1581121) (lf 1507451) (lf 1581121) (lf 1581121)) (lf 1657385143260479536) (lf 13690830855)) (node (node (lf 120407060603027) (lf 112163608428616) (lf 120407060603027) (lf 120407060603027)) (node (lf 58829979623499) (lf 7969903243938975268876) (lf 58829979623499) (lf 58829979623499)) (lf 17114718431) (lf 9060565078)) (node (node (lf 12013854883) (lf 1008911876090396736) (lf 12013854883) (lf 12013854883)) (node (lf 66526426767385) (lf 8560181054193896308774) (lf 66526426767385) (lf 66526426767385)) (lf 3457357) (lf 109956934729752))) (node (node (node (lf 11074117765) (lf 8412580083304722071596) (lf 11074117765) (lf 11074117765)) (node (lf 97318457409680) (lf 1026940568519524438) (lf 97318457409680) (lf 97318457409680)) (lf 9076870068535266164902) (lf 9060565016)) (node (node (lf 10805715081) (lf 1117002666804314164) (lf 10805715081) (lf 10805715081)) (node (lf 13624713411) (lf 828753600028393480) (lf 13624713411) (lf 13624713411)) (lf 2023651) (lf 16643981323)) (node (node (lf 88521223397517) (lf 14630469716) (lf 88521223397517) (lf 88521223397517)) (node (lf 13758972100) (lf 91269397528596) (lf 13758972100) (lf 13758972100)) (lf 3293443) (lf 1144037459715145824)) (node (node (lf 125355869642884) (lf 1008911876761583680) (lf 125355869642884) (lf 125355869642884)) (node (lf 122060489244826) (lf 999903583229689918) (lf 122060489244826) (lf 122060489244826)) (lf 3408225) (lf 1008926169741606936))) (node (node (node (lf 79174032212100) (lf 94565114216492) (lf 79174032212100) (lf 79174032212100)) (node (lf 16644571321) (lf 1026940568922259546) (lf 16644571321) (lf 16644571321)) (lf 136904835899593) (lf 1144000075715018763)) (node (node (lf 46731190542357) (lf 123151745466420) (lf 46731190542357) (lf 46731190542357)) (node (lf 125907840344261) (lf 127552476479496) (lf 125907840344261) (lf 125907840344261)) (lf 8523800663) (lf 105562445086784)) (node (node (lf 12819112095) (lf 126458467762266) (lf 12819112095) (lf 12819112095)) (node (lf 5839167571) (lf 972878684648833046) (lf 5839167571) (lf 5839167571)) (lf 3473693) (lf 85767678558232)) (node (node (lf 7046832137) (lf 1117002666804428872) (lf 7046832137) (lf 7046832137)) (node (lf 140202699612319) (lf 127556503011396) (lf 140202699612319) (lf 140202699612319)) (lf 3285391) (lf 10469851164))) (node (node (node (lf 95118293082253) (lf 9371954890327439704108) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564735) (lf 1117018059967381604) (lf 1564735) (lf 1564735)) (lf 7315693613) (lf 9060384820)) (node (node (lf 13745439023113) (lf 1117018059967332404) (lf 13745439023113) (lf 13745439023113)) (node (lf 57730333745223) (lf 7453232280287582666764) (lf 57730333745223) (lf 57730333745223)) (lf 1121531562716496056) (lf 9060401236)) (node (node (lf 106113677893777) (lf 17046683754) (lf 106113677893777) (lf 106113677893777)) (node (lf 53332287348821) (lf 7305703376888051138596) (lf 53332287348821) (lf 53332287348821)) (lf 3359035) (lf 7113965592)) (node (node (lf 11068532859376786292748) (lf 981896876067078220) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 15504023779) (lf 3539321) (lf 85769021210652)))) (node (node (node (node (lf 1597579) (lf 109962706092076) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 1144034160575987796) (lf 12819226791) (lf 12819226791)) (lf 57731273252903) (lf 9060122648)) (node (node (lf 1433735) (lf 900825483422728244) (lf 1433735) (lf 1433735)) (node (lf 1441187619047604256) (lf 7969660047360073564168) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 958563) (lf 1106006)) (node (node (lf 8043618172539877081226) (lf 13422641224) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8043708269824413548682) (lf 8781650055176219508748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140203773386943) (lf 139647037456470)) (node (node (lf 8338730055520019054755) (lf 1144019866924777536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16644833497) (lf 8781650069469870669862) (lf 16644833497) (lf 16644833497)) (lf 3391829) (lf 112155823800344))) (node (node (node (lf 13221798021) (lf 8043681230626878980140) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 123152416637014) (lf 1466419) (lf 1466419)) (lf 8121032807) (lf 85771235524636)) (node (node (lf 1812111379) (lf 112157300195380) (lf 1812111379) (lf 1812111379)) (node (lf 14161600707) (lf 8781397851398063046664) (lf 14161600707) (lf 14161600707)) (lf 1859763) (lf 864793392365174842)) (node (node (lf 87971467575436) (lf 868436) (lf 87971467575436) (lf 87971467575436)) (node (lf 112713499443340) (lf 108861583835156) (lf 112713499443340) (lf 112713499443340)) (lf 3227913) (lf 1117018061242564708)) (node (node (lf 126455045701766) (lf 9371981922920320254016) (lf 126455045701766) (lf 126455045701766)) (node (lf 1826911) (lf 999907981276201030) (lf 1826911) (lf 1826911)) (lf 3539297) (lf 123152416636952))) (node (node (node (lf 1138699) (lf 1026915279752052780) (lf 1138699) (lf 1138699)) (node (lf 34638576050203) (lf 1117012562409242714) (lf 34638576050203) (lf 34638576050203)) (lf 109412288176133265261609034) (lf 900814492534374444)) (node (node (lf 85771907383428) (lf 139646433148980) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026930679425286276) (lf 5682272791614206427148) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 17114783975) (lf 105560230330379)) (node (node (lf 14966579355) (lf 125359358771296) (lf 14966579355) (lf 14966579355)) (node (lf 14698569875) (lf 122055857782806) (lf 14698569875) (lf 14698569875)) (lf 3244321) (lf 1116978477548142616)) (node (node (lf 90068884478223274941366282) (lf 1008916274808094792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1144037465621381278) (lf 8191327255104513048646) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3457393) (lf 8412580074508629049372))) (node (node (node (lf 112711552835717) (lf 9371981911925203976236) (lf 112711552835717) (lf 112711552835717)) (node (lf 11732417495893935505438) (lf 9372063008604333998182) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 8523735147) (lf 123154631229492)) (node (node (lf 48929945346057) (lf 136347495776308) (lf 48929945346057) (lf 48929945346057)) (node (lf 57729259970569) (lf 7453250294686092181516) (lf 57729259970569) (lf 57729259970569)) (lf 1007675) (lf 123154631229524)) (node (node (lf 1008894837821505680) (lf 1116994970223018042) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 53332287348809) (lf 118758262374436) (lf 53332287348809) (lf 53332287348809)) (lf 3522875) (lf 12885426200)) (node (node (lf 97318390292621) (lf 9371954907919625748556) (lf 97318390292621) (lf 97318390292621)) (lf 15504007331) (lf 3391869) (lf 1008892085552283676))))) (node (node (node (node (node (lf 1106053) (lf 1144000075715657756) (lf 1106053) (lf 1106053)) (node (lf 95119165653132) (lf 9372062994310682837068) (lf 95119165653132) (lf 95119165653132)) (lf 107598678076773038304034852) (lf 3539325)) (node (node (lf 7527046286980775231620) (lf 13690830900) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 140200551866527) (lf 720657312494387220) (lf 140200551866527) (lf 140200551866527)) (lf 139654017630414) (lf 139647037456436)) (node (node (lf 50031738724379) (lf 112163071557696) (lf 50031738724379) (lf 50031738724379)) (node (lf 128106595131529) (lf 7453277316283856453644) (lf 128106595131529) (lf 128106595131529)) (lf 14093884496544902529118) (lf 136348502523988)) (node (node (lf 3422871587) (lf 900825485704495168) (lf 3422871587) (lf 3422871587)) (node (lf 53332287332425) (lf 855785095410728998) (lf 53332287332425) (lf 53332287332425)) (lf 3506497) (lf 868376))) (node (node (node (lf 1089541) (lf 123156845821996) (lf 1089541) (lf 1089541)) (node (lf 4362477613) (lf 125351439925332) (lf 4362477613) (lf 4362477613)) (lf 135805324288199) (lf 109960223064088)) (node (node (lf 7600842271574581133446) (lf 1116998268757737524) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115288670369) (lf 8191029983444245594120) (lf 106115288670369) (lf 106115288670369)) (lf 1007715) (lf 15033171979)) (node (node (lf 18143888187405) (lf 123158993305676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1679437) (lf 6272586620770541846548) (lf 1679437) (lf 1679437)) (lf 2040033) (lf 1035951068658057312)) (node (node (lf 6778429477) (lf 8265123235300205346880) (lf 6778429477) (lf 6778429477)) (node (lf 12765696389844703002698) (lf 1071957878195994672) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3359067) (lf 126450682986520))) (node (node (node (lf 1122439) (lf 8412634126500250615852) (lf 1122439) (lf 1122439)) (node (lf 12550824083) (lf 136347495776342) (lf 12550824083) (lf 12550824083)) (lf 8121032805) (lf 85770967351324)) (node (node (lf 10403111059) (lf 123151745450036) (lf 10403111059) (lf 10403111059)) (node (lf 46734412128323) (lf 972878683709308936) (lf 46734412128323) (lf 46734412128323)) (lf 958549) (lf 102263910219834)) (node (node (lf 4228128799) (lf 15301640278) (lf 4228128799) (lf 4228128799)) (node (lf 14966972619) (lf 6125039690877872898070) (lf 14966972619) (lf 14966972619)) (lf 3227927) (lf 139647037456490)) (node (node (lf 7046750245) (lf 8265060189303468556360) (lf 7046750245) (lf 7046750245)) (node (lf 53332690001951) (lf 15570763880) (lf 53332690001951) (lf 53332690001951)) (lf 3539301) (lf 1144050653250650136))) (node (node (node (lf 1155211) (lf 981879283881033772) (lf 1155211) (lf 1155211)) (node (lf 11585104749883086422042) (lf 9371972933313251541088) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 7315742821) (lf 1105972)) (node (node (lf 10256524826167014998022) (lf 1144034160575987764) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1035937878814244998) (lf 7305604284502109274124) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1693419988264583256) (lf 109960223342664)) (node (node (lf 53328528777241) (lf 15301689444) (lf 53328528777241) (lf 53328528777241)) (node (lf 12544308434414017740820) (lf 7305658338692754096160) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3522861) (lf 1116987273641295896)) (node (node (lf 783720904639398026) (lf 1144024264971468872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 193520556769312) (lf 127557845188696) (lf 193520556769312) (lf 193520556769312)) (lf 3252619) (lf 918820093004709916)))) (node (node (node (node (lf 1597573) (lf 94563637559340) (lf 1597573) (lf 1597573)) (node (lf 11879702699) (lf 7114244180) (lf 11879702699) (lf 11879702699)) (lf 127558718603428) (lf 3441023)) (node (node (lf 1302673) (lf 15033172020) (lf 1302673) (lf 1302673)) (node (lf 9371810785588751483038) (lf 11812167728) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1144045712428351662) (lf 12885426187)) (node (node (lf 102815008792731) (lf 123158187999296) (lf 102815008792731) (lf 102815008792731)) (node (lf 1044945627757707400) (lf 7453376395475658784780) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17114783983) (lf 119855827861590)) (node (node (lf 12013838499) (lf 9150503900445091135552) (lf 12013838499) (lf 12013838499)) (node (lf 66526426865689) (lf 107763280150566) (lf 66526426865689) (lf 66526426865689)) (lf 3260743) (lf 105558753935384))) (node (node (node (lf 11074084997) (lf 139649520484396) (lf 11074084997) (lf 11074084997)) (node (lf 532529) (lf 139646433312852) (lf 532529) (lf 532529)) (lf 9076870068535266394310) (lf 123154362794008)) (node (node (lf 9731940489) (lf 981894675969933364) (lf 9731940489) (lf 9731940489)) (node (lf 5033730115) (lf 828752500516749320) (lf 5033730115) (lf 5033730115)) (lf 811059) (lf 868363)) (node (node (lf 1279038238836817932) (lf 136353133035596) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12249124496039062568972) (lf 7453205263087864905748) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3162371) (lf 1117015861950873696)) (node (node (lf 94569074278532) (lf 9371927879724791709760) (lf 94569074278532) (lf 94569074278532)) (node (lf 122610245001371) (lf 8191327243009885143088) (lf 122610245001371) (lf 122610245001371)) (lf 3490139) (lf 123151745466392))) (node (node (node (lf 1122313) (lf 94563772039212) (lf 1122313) (lf 1122313)) (node (lf 1387172460461588500) (lf 1008926170412744794) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 136904835916005) (lf 85769020735499)) (node (node (lf 29139004465171) (lf 136347495596084) (lf 29139004465171) (lf 29139004465171)) (node (lf 97926681079912863791333380) (lf 8191246156226359771144) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8121147495) (lf 1116994970222804999)) (node (node (lf 6375596055) (lf 17046683734) (lf 6375596055) (lf 6375596055)) (node (lf 16040845519) (lf 90170020102166) (lf 16040845519) (lf 16040845519)) (lf 3293467) (lf 864776894657298456)) (node (node (lf 3288637449) (lf 1144024264971288648) (lf 3288637449) (lf 3288637449)) (node (lf 140202833862875) (lf 1071978769453793374) (lf 140202833862875) (lf 140202833862875)) (lf 3457387) (lf 900805692213329948))) (node (node (node (lf 1155085) (lf 8486511174787770613804) (lf 1155085) (lf 1155085)) (node (lf 104466155454618) (lf 1117015860944126048) (lf 104466155454618) (lf 104466155454618)) (lf 893005) (lf 105557411659787)) (node (node (lf 10134634630) (lf 1117015860944044084) (lf 10134634630) (lf 10134634630)) (node (lf 48933166964805) (lf 6272613637970259607564) (lf 48933166964805) (lf 48933166964805)) (lf 16712016089) (lf 112157300195339)) (node (node (lf 87045020344130017658339344) (lf 136354877866086) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 47834326425623) (lf 828753601907441700) (lf 47834326425623) (lf 47834326425623)) (lf 3473717) (lf 5771788312)) (node (node (lf 24741897609229) (lf 1117004865827668044) (lf 24741897609229) (lf 24741897609229)) (node (lf 6913040483) (lf 8781695136252470034526) (lf 6913040483) (lf 6913040483)) (lf 3449251) (lf 85769021194268)))) (node (node (node (node (lf 1597575) (lf 1116987273641361452) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 1035947767908483156) (lf 11745452199) (lf 11745452199)) (lf 1892455) (lf 85770966892568)) (node (node (lf 1433739) (lf 17046683700) (lf 1433739) (lf 1433739)) (node (lf 35738356162593) (lf 7453115184498247565320) (lf 35738356162593) (lf 35738356162593)) (lf 202317522370608) (lf 13690830859)) (node (node (lf 120409073885339) (lf 13422461000) (lf 120409073885339) (lf 120409073885339)) (node (lf 58829174300739) (lf 8191264172823892541452) (lf 58829174300739) (lf 58829174300739)) (lf 17114718399) (lf 7114244107)) (node (node (lf 15235080355) (lf 1035933474257272896) (lf 15235080355) (lf 15235080355)) (node (lf 136904298930377) (lf 118758396592166) (lf 136904298930377) (lf 136904298930377)) (lf 3490125) (lf 1008916274136809496))) (node (node (node (lf 13221601413) (lf 864785693569187884) (lf 13221601413) (lf 13221601413)) (node (lf 864788446912544912) (lf 119853881704534) (lf 864788446912544912) (lf 864788446912544912)) (lf 9076870067985174806694) (lf 136348502523928)) (node (node (lf 11879456905) (lf 1144024264971190324) (lf 11879456905) (lf 11879456905)) (node (lf 14161584323) (lf 7305658325498614562824) (lf 14161584323) (lf 14161584323)) (lf 2023635) (lf 16644137080)) (node (node (lf 86322065875085) (lf 15033172052) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713499443340) (lf 12349243412) (lf 112713499443340) (lf 112713499443340)) (lf 3449251) (lf 1144037459110920203)) (node (node (lf 10847144907794593103878) (lf 9150593972437638709312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 122060489179290) (lf 13154844740) (lf 122060489179290) (lf 122060489179290)) (lf 3440993) (lf 1117012562409111576))) (node (node (node (lf 900799099506311300) (lf 1116987273641623596) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2031801) (lf 9371972930014716657754) (lf 2031801) (lf 2031801)) (lf 136355080093896) (lf 94567060111404)) (node (node (lf 46732801155093) (lf 125351037157428) (lf 46732801155093) (lf 46732801155093)) (node (lf 125907571875973) (lf 8191327221019652587528) (lf 125907571875973) (lf 125907571875973)) (lf 7986798679) (lf 105558888153099)) (node (node (lf 14966595743) (lf 14630600794) (lf 14966595743) (lf 14966595743)) (node (lf 6107603027) (lf 999900282413105174) (lf 6107603027) (lf 6107603027)) (lf 3490077) (lf 1008892084880637976)) (node (node (lf 1400875) (lf 8265123239698251857992) (lf 1400875) (lf 1400875)) (node (lf 1144037465621479630) (lf 118760544075846) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3375473) (lf 136349911810076))) (node (node (node (lf 112710479126669) (lf 1026915280154820652) (lf 112710479126669) (lf 112710479126669)) (node (lf 35738356244527) (lf 1144039658134257764) (lf 35738356244527) (lf 35738356244527)) (lf 7315497005) (lf 9328820276)) (node (node (lf 48929945346069) (lf 1144039658134208564) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933166964745) (lf 8191102043237306908684) (lf 48933166964745) (lf 48933166964745)) (lf 1040507) (lf 5772050443)) (node (node (lf 123705863938193) (lf 139654620758136) (lf 123705863938193) (lf 123705863938193)) (node (lf 48934106603593) (lf 8781442902787499622436) (lf 48934106603593) (lf 48934106603593)) (lf 3391803) (lf 136347495333912)) (node (node (lf 11068532857727317475340) (lf 9150566957436944203852) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 15369789635) (lf 3187075) (lf 1116978477548617756)))) (node (node (node (node (lf 1335443) (lf 112161729380396) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 1026943867054456916) (lf 16040452263) (lf 16040452263)) (lf 61029808136231) (lf 9328558104)) (node (node (lf 1695879) (lf 105558753935412) (lf 1695879) (lf 1695879)) (node (lf 175926222913568) (lf 5903633718300100444168) (lf 175926222913568) (lf 175926222913568)) (lf 1007735) (lf 704523)) (node (node (lf 1286173) (lf 136352864600136) (lf 1286173) (lf 1286173)) (node (lf 927853687049044106) (lf 828744804740546580) (lf 927853687049044106) (lf 927853687049044106)) (lf 1148553160883421374) (lf 139646433148939)) (node (node (lf 1351717) (lf 981890277923536960) (lf 1351717) (lf 1351717)) (node (lf 16644776136) (lf 12349472816) (lf 16644776136) (lf 16644776136)) (lf 3424597) (lf 1008918473160097816))) (node (node (node (lf 73735) (lf 900814490588217388) (lf 73735) (lf 73735)) (node (lf 3959857203) (lf 1117015860944044118) (lf 3959857203) (lf 3959857203)) (lf 7047274569) (lf 10470088732)) (node (node (lf 10134659219) (lf 1117004865827602484) (lf 10134659219) (lf 10134659219)) (node (lf 15235342531) (lf 828759097586614280) (lf 15235342531) (lf 15235342531)) (lf 1728691) (lf 918836583665713163)) (node (node (lf 86321998758028) (lf 16643981396) (lf 86321998758028) (lf 86321998758028)) (node (lf 13758922892) (lf 8191246162823429537812) (lf 13758922892) (lf 13758922892)) (lf 3195149) (lf 1144039658134208523)) (node (node (lf 126455515504774) (lf 1116998268758081600) (lf 126455515504774) (lf 126455515504774)) (node (lf 53332690034775) (lf 13557497930) (lf 53332690034775) (lf 53332690034775)) (lf 3375461) (lf 1117015860944044056))) (node (node (node (lf 106507) (lf 94565114232876) (lf 106507) (lf 106507)) (node (lf 32439015923739) (lf 1144034160576118874) (lf 32439015923739) (lf 32439015923739)) (lf 109412288176133265261609002) (lf 94563771711499)) (node (node (lf 10470203538) (lf 1008926169741606964) (lf 10470203538) (lf 10470203538)) (node (lf 56630687899719) (lf 6272568601973985820684) (lf 56630687899719) (lf 56630687899719)) (lf 139654621749478) (lf 1116998268757737483)) (node (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (node (lf 119860928987282) (lf 127553416003606) (lf 119860928987282) (lf 119860928987282)) (lf 3260711) (lf 864785690750451736)) (node (node (lf 102816082665643) (lf 9150593976835685220424) (lf 102816082665643) (lf 102816082665643)) (node (lf 1843297) (lf 8560289158177139441734) (lf 1843297) (lf 1843297)) (lf 3482023) (lf 864776897476165660))) (node (node (node (lf 112711552966797) (lf 1116987273641803820) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115691405487) (lf 1144050653250650218) (lf 106115691405487) (lf 106115691405487)) (lf 8523735143) (lf 126452897726516)) (node (node (lf 18143619751945) (lf 139646433312820) (lf 18143619751945) (lf 18143619751945)) (node (lf 119310502125765) (lf 93467883945996) (lf 119310502125765) (lf 119310502125765)) (lf 208915397509228) (lf 125351037141003)) (node (node (lf 1008911880453079196) (lf 1008908577555529786) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 66526963769431) (lf 8191327236412815376420) (lf 66526963769431) (lf 66526963769431)) (lf 3309887) (lf 13422362648)) (node (node (lf 95119232770189) (lf 1026932872340865100) (lf 95119232770189) (lf 95119232770189)) (lf 1876069) (lf 3416479) (lf 9150593952646429409308))))) (node (node (node (node (node (lf 1138821) (lf 9372062967922403770396) (lf 1138821) (lf 1138821)) (node (lf 96768634421388) (lf 119852807929940) (lf 96768634421388) (lf 96768634421388)) (lf 128108474425541) (lf 3359103)) (node (node (lf 81605370723245044590002182) (lf 688180) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864796144299262110) (lf 9933119508) (lf 864796144299262110) (lf 864796144299262110)) (lf 139654017630382) (lf 139646432870411)) (node (node (lf 85231410240267290920763402) (lf 12885590080) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 128107668906121) (lf 12349177868) (lf 128107668906121) (lf 128107668906121)) (lf 14093884496544902529086) (lf 136348770959444)) (node (node (lf 6644097059) (lf 9371846814931498893376) (lf 6644097059) (lf 6644097059)) (node (lf 66526963769429) (lf 12349390886) (lf 66526963769429) (lf 66526963769429)) (lf 3522881) (lf 16643981336))) (node (node (node (lf 4630814725) (lf 125355869110316) (lf 4630814725) (lf 4630814725)) (node (lf 401453) (lf 126450951569492) (lf 401453) (lf 401453)) (lf 135805324288167) (lf 9060384792)) (node (node (lf 1140957193) (lf 1144019866924613684) (lf 1140957193) (lf 1140957193)) (node (lf 12953526449) (lf 828750301493461000) (lf 12953526449) (lf 12953526449)) (lf 1007699) (lf 15436144742)) (node (node (lf 10477894764999764770828) (lf 125358016593996) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 42336231399437) (lf 6272613642368306118676) (lf 42336231399437) (lf 42336231399437)) (lf 2040001) (lf 123154362876000)) (node (node (lf 55528894341157) (lf 8486484164185122619456) (lf 55528894341157) (lf 55528894341157)) (node (lf 12765696389844703002650) (lf 107763951239216) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3391835) (lf 7114227736))) (node (node (node (lf 1237127) (lf 918828889097732140) (lf 1237127) (lf 1237127)) (node (lf 1387172460461703204) (lf 139646433312854) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 8121032777) (lf 85771235786780)) (node (node (lf 12013756563) (lf 125351037141044) (lf 12013756563) (lf 12013756563)) (node (lf 46734412161093) (lf 1044936277747367944) (lf 46734412161093) (lf 46734412161093)) (lf 958517) (lf 1008908580441292858)) (node (node (lf 6375612447) (lf 15435874390) (lf 6375612447) (lf 6375612447)) (node (lf 16040714443) (lf 828750302432985110) (lf 16040714443) (lf 16040714443)) (lf 3277079) (lf 139646433312779)) (node (node (lf 3288653833) (lf 981894675970031688) (lf 3288653833) (lf 3288653833)) (node (lf 69825364451415) (lf 15973417070) (lf 69825364451415) (lf 69825364451415)) (lf 3359083) (lf 774704904928591900))) (node (node (node (lf 1269899) (lf 9150566939844758159404) (lf 1269899) (lf 1269899)) (node (lf 105015911211163) (lf 1035951066711900256) (lf 105015911211163) (lf 105015911211163)) (lf 7315742797) (lf 425995)) (node (node (lf 84023517438318590189256710) (lf 1026943867054456884) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1035941177416278150) (lf 7453178237092054122508) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1693419988130267224) (lf 1117002667811340360)) (node (node (lf 53330676293661) (lf 136354743648356) (lf 53330676293661) (lf 53330676293661)) (node (lf 12544308436063486509076) (lf 12349341728) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3375413) (lf 426008)) (node (node (lf 837765199679471754) (lf 9372062992111659581512) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123710025179297) (lf 130856380121176) (lf 123710025179297) (lf 123710025179297)) (lf 3375481) (lf 85767679016988)))) (node (node (node (node (lf 1138823) (lf 981879282806980652) (lf 1138823) (lf 1138823)) (node (lf 11879702695) (lf 136347495612500) (lf 11879702695) (lf 11879702695)) (lf 1044961022799544484) (lf 3473791)) (node (node (lf 1433745) (lf 15301640244) (lf 1433745) (lf 1433745)) (node (lf 1144019871287591070) (lf 972874284790382640) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1144045712428351662) (lf 13422362631)) (node (node (lf 120407194837147) (lf 12885770304) (lf 120407194837147) (lf 120407194837147)) (node (lf 1663051) (lf 8191246158425383026700) (lf 1663051) (lf 1663051)) (lf 17114783967) (lf 123154362794070)) (node (node (lf 15235063971) (lf 9371864829330008408128) (lf 15235063971) (lf 15235063971)) (node (lf 66526963769417) (lf 108862791794726) (lf 66526963769417) (lf 66526963769417)) (lf 3375437) (lf 1026926274868150296))) (node (node (node (lf 13221568645) (lf 864785692092792876) (lf 13221568645) (lf 13221568645)) (node (lf 106114751783085) (lf 1144050653250650196) (lf 106114751783085) (lf 106114751783085)) (lf 9076870068535266394278) (lf 123154631229464)) (node (node (lf 10805715085) (lf 1008916274136809524) (lf 10805715085) (lf 10805715085)) (node (lf 5033746499) (lf 7305649318299359805448) (lf 5033746499) (lf 5033746499)) (lf 679987) (lf 16643981319)) (node (node (lf 1279039888305586188) (lf 139651667968076) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1495254455082844172) (lf 7969714097152671875092) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 3227907) (lf 1117015860944044043)) (node (node (lf 125355869642914) (lf 8412724209487914467392) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410684874907) (lf 8781623053369664536624) (lf 120410684874907) (lf 120410684874907)) (lf 3211615) (lf 136347495612440))) (node (node (node (lf 4899151881) (lf 981879282807242796) (lf 4899151881) (lf 4899151881)) (node (lf 1573049) (lf 9150593986731289870426) (lf 1573049) (lf 1573049)) (lf 128108608659657) (lf 1116978477548142599)) (node (node (lf 46732801122323) (lf 139646433132596) (lf 46732801122323) (lf 46732801122323)) (node (lf 125907571876035) (lf 8781541966586139164680) (lf 125907571876035) (lf 125907571876035)) (lf 8121147479) (lf 1144016568389681163)) (node (node (lf 10805829787) (lf 123159932829786) (lf 10805829787) (lf 10805829787)) (node (lf 1071978770998051014) (lf 91269531746326) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3375389) (lf 900805692213133336)) (node (node (lf 7046832165) (lf 1008916274136924232) (lf 7046832165) (lf 7046832165)) (node (lf 123710025195679) (lf 108864805060676) (lf 123710025195679) (lf 123710025195679)) (lf 3506539) (lf 1035913683047710748))) (node (node (node (lf 42334217805837) (lf 1008900881645305900) (lf 42334217805837) (lf 42334217805837)) (node (lf 104466155389082) (lf 1144037459111002208) (lf 104466155389082) (lf 104466155389082)) (lf 892973) (lf 105562444922932)) (node (node (lf 10604437638) (lf 1144037459110920244) (lf 10604437638) (lf 10604437638)) (node (lf 57729259987013) (lf 7453205258689818394636) (lf 57729259987013) (lf 57729259987013)) (lf 16712016057) (lf 1117004867103031372)) (node (node (lf 106113677910173) (lf 139653412798566) (lf 106113677910173) (lf 106113677910173)) (node (lf 52232641372183) (lf 7305658340891777351716) (lf 52232641372183) (lf 52232641372183)) (lf 3506485) (lf 123151745187864)) (node (node (lf 11068262641749675245580) (lf 1144026463994544204) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 7181475939) (lf 3473785) (lf 1116978477548601372)))) (node (node (node (node (lf 1204363) (lf 1144008871808237612) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 119853881704532) (lf 12819226795) (lf 12819226795)) (lf 61029942616135) (lf 85771235328024)) (node (node (lf 1695883) (lf 1008908577555300404) (lf 1695883) (lf 1695883)) (node (lf 175926223028272) (lf 828743704423596040) (lf 175926223028272) (lf 175926223028272)) (lf 202317388120112) (lf 1106004)) (node (node (lf 120409073868947) (lf 119860189937736) (lf 120409073868947) (lf 120409073868947)) (node (lf 120410416455883) (lf 8560199054298754662412) (lf 120410416455883) (lf 120410416455883)) (lf 17114587327) (lf 136348502523990)) (node (node (lf 12013887651) (lf 105560230494272) (lf 12013887651) (lf 12013887651)) (node (lf 136354476007624) (lf 8191327237512327004198) (lf 136354476007624) (lf 136354476007624)) (lf 3539277) (lf 109958276907032))) (node (node (node (lf 11074183301) (lf 9150449846254446313516) (lf 11074183301) (lf 11074183301)) (node (lf 105564995960976) (lf 1117012562409111638) (lf 105564995960976) (lf 105564995960976)) (lf 1908841) (lf 139647037456408)) (node (node (lf 11879587985) (lf 112155823800372) (lf 11879587985) (lf 11879587985)) (node (lf 15235326147) (lf 7453232278088559411208) (lf 15235326147) (lf 15235326147)) (lf 2023603) (lf 17046757502)) (node (node (lf 720662262378037388) (lf 15301640276) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713499443340) (lf 972878684514615316) (lf 112713499443340) (lf 112713499443340)) (lf 3482023) (lf 1035953267949748324)) (node (node (lf 95668720124038) (lf 9371954901322555981888) (lf 95668720124038) (lf 95668720124038)) (node (lf 120410617757850) (lf 13289062470) (lf 120410617757850) (lf 120410617757850)) (lf 3490145) (lf 1144034160575987736))) (node (node (node (lf 109960357789828) (lf 1144008871808499756) (lf 109960357789828) (lf 109960357789828)) (node (lf 16644571321) (lf 1035947768177016922) (lf 16644571321) (lf 16644571321)) (lf 59930564976683) (lf 94561490010123)) (node (node (lf 46732801187861) (lf 7114244148) (lf 46732801187861) (lf 46732801187861)) (node (lf 125907840311429) (lf 6272559594774731063308) (lf 125907840311429) (lf 125907840311429)) (lf 17114800375) (lf 105562445103168)) (node (node (lf 10671579287) (lf 136354072559706) (lf 10671579287) (lf 10671579287)) (node (lf 6107619411) (lf 107762206408726) (lf 6107619411) (lf 6107619411)) (lf 3522845) (lf 1026906483658555416)) (node (node (lf 58827831877675) (lf 981894677043822664) (lf 58827831877675) (lf 58827831877675)) (node (lf 1144037465621479582) (lf 122059079008326) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3408241) (lf 9150422815860589019164))) (node (node (node (lf 95118293049477) (lf 9150611975841031946284) (lf 95118293049477) (lf 95118293049477)) (node (lf 69823350956091) (lf 1117019159479009382) (lf 69823350956091) (lf 69823350956091)) (lf 1957999) (lf 9060401204)) (node (node (lf 18143619768329) (lf 126450951569460) (lf 18143619768329) (lf 18143619768329)) (node (lf 57729259986953) (lf 7010528436916257636364) (lf 57729259986953) (lf 57729259986953)) (lf 1007723) (lf 119855827861588)) (node (node (lf 123708011454621) (lf 9150449853951027707962) (lf 123708011454621) (lf 123708011454621)) (node (lf 66526426882133) (lf 855785095276511268) (lf 66526426882133) (lf 66526426882133)) (lf 3473723) (lf 139646432870424)) (node (node (lf 11068532859376786243596) (lf 1008918473831350348) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 15369789603) (lf 3219847) (lf 981870487788011548)))) (node (node (node (node (lf 1597587) (lf 11543412780) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 123152416637012) (lf 16040583343) (lf 16040583343)) (lf 135805726957799) (lf 1105944)) (node (node (lf 1433759) (lf 981890277923356724) (lf 1433759) (lf 1433759)) (node (lf 12953575609) (lf 828744803935240200) (lf 12953575609) (lf 12953575609)) (lf 974947) (lf 14630838362)) (node (node (lf 18143888236565) (lf 139651399532616) (lf 18143888236565) (lf 18143888236565)) (node (lf 981897982156300426) (lf 7969669061156398088212) (lf 981897982156300426) (lf 981897982156300426)) (lf 2089209) (lf 1117012563684425818)) (node (node (lf 29140078338083) (lf 105560230510656) (lf 29140078338083) (lf 29140078338083)) (node (lf 136354476007624) (lf 972878686393663536) (lf 136354476007624) (lf 136354476007624)) (lf 3473749) (lf 1117004865827602456))) (node (node (node (lf 188423) (lf 9371846803936382615596) (lf 188423) (lf 188423)) (node (lf 3557187619) (lf 125351439925334) (lf 3557187619) (lf 3557187619)) (lf 860263) (lf 10469212171)) (node (node (lf 10403094675) (lf 1144026463994478644) (lf 10403094675) (lf 10403094675)) (node (lf 14161633475) (lf 8781442887394336833544) (lf 14161633475) (lf 14161633475)) (lf 135255098540210) (lf 102263910203450)) (node (node (lf 87971467526284) (lf 17046683732) (lf 87971467526284) (lf 87971467526284)) (node (lf 6375989323) (lf 122055723565076) (lf 6375989323) (lf 6375989323)) (lf 3244301) (lf 126453166194790)) (node (node (lf 1035923583015338118) (lf 1144019866924957760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 69825498701915) (lf 972888582535184458) (lf 69825498701915) (lf 69825498701915)) (lf 3391845) (lf 1144037459110920216))) (node (node (node (lf 221195) (lf 1116987273641639980) (lf 221195) (lf 221195)) (node (lf 11585104751532957909034) (lf 9372063002007264231514) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 109412288176133265261412394) (lf 1008900880973791243)) (node (node (lf 10000416900) (lf 1026940568519524404) (lf 10000416900) (lf 10000416900)) (node (lf 98531217821735768226848774) (lf 7453160222693544607756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2039929) (lf 1144019867529101376)) (node (node (lf 1318945) (lf 15033253984) (lf 1318945) (lf 1318945)) (node (lf 48933972254741) (lf 8191327228716233981974) (lf 48933972254741) (lf 48933972254741)) (lf 3309867) (lf 94563637493784)) (node (node (lf 102815948431523) (lf 9371954905720602493000) (lf 102815948431523) (lf 102815948431523)) (node (lf 193520556818520) (lf 8781650087062056714310) (lf 193520556818520) (lf 193520556818520)) (lf 3506545) (lf 9150449837458353291292))) (node (node (node (lf 6346382602072256233604) (lf 1144008871808679980) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106115691405471) (lf 666609718919331852) (lf 106115691405471) (lf 106115691405471)) (lf 69826438324327) (lf 9329000500)) (node (node (lf 48930482233365) (lf 1144050653250650164) (lf 48930482233365) (lf 48930482233365)) (node (lf 110514274869385) (lf 8191120057635816423436) (lf 110514274869385) (lf 110514274869385)) (lf 2089087) (lf 126452897726548)) (node (node (lf 1008911880453079184) (lf 1116994970223034426) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 53332287348761) (lf 828759099599880230) (lf 53332287348761) (lf 53332287348761)) (lf 3408193) (lf 688152)) (node (node (lf 792728653582860428) (lf 9371972922318135263308) (lf 792728653582860428) (lf 792728653582860428)) (lf 57731139018789) (lf 3441021) (lf 1026906484061798428))))) (node (node (node (node (node (lf 1204357) (lf 900814488306352172) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 123151745466452) (lf 4228259887) (lf 4228259887)) (lf 128108474179749) (lf 3383707)) (node (node (lf 1187979) (lf 704564) (lf 1187979) (lf 1187979)) (node (lf 1144019871287689390) (lf 101166881873968) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 131407076245678) (lf 12482723851)) (node (node (lf 85232590831888008332066826) (lf 12885606464) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1044953874296258756) (lf 7453340366678639755276) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 14093884496544902398014) (lf 139647037456468)) (node (node (lf 11208532131) (lf 918839882871832640) (lf 11208532131) (lf 11208532131)) (node (lf 53332287332377) (lf 972878685722574886) (lf 53332287332377) (lf 53332287332377)) (lf 3547567) (lf 17046683672))) (node (node (node (lf 9463472261) (lf 11543593004) (lf 9463472261) (lf 9463472261)) (node (lf 4362477613) (lf 1144040757645852756) (lf 4362477613) (lf 4362477613)) (lf 128108608413863) (lf 9328820248)) (node (node (lf 2214731789) (lf 109956800512052) (lf 2214731789) (lf 2214731789)) (node (lf 12953526433) (lf 7305631303900850290696) (lf 12953526433) (lf 12953526433)) (lf 1007667) (lf 15435874315)) (node (node (lf 1279039888305635348) (lf 126457528238156) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1495254455082893380) (lf 828750302298767380) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 1843393) (lf 123152416636939)) (node (node (lf 125905692565667) (lf 981890278997311552) (lf 125905692565667) (lf 125905692565667)) (node (lf 12765696389844702937114) (lf 108863462883376) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3440987) (lf 136347495596056))) (node (node (node (lf 1368199) (lf 9150503889449974857772) (lf 1368199) (lf 1368199)) (node (lf 1387172460461703188) (lf 1144050653250650198) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 991337) (lf 85770967367708)) (node (node (lf 14161240211) (lf 126450682986548) (lf 14161240211) (lf 14161240211)) (node (lf 55531042086981) (lf 107761266884616) (lf 55531042086981) (lf 55531042086981)) (lf 2023543) (lf 102261695397899)) (node (node (lf 6375596059) (lf 868438) (lf 6375596059) (lf 6375596059)) (node (lf 14966972615) (lf 7969714098252183502870) (lf 14966972615) (lf 14966972615)) (lf 3244315) (lf 1144050653854679160)) (node (node (lf 7046832167) (lf 1008916274136907848) (lf 7046832167) (lf 7046832167)) (node (lf 105785658223678075989245982) (lf 999917876880851032) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391851) (lf 9150359765465805717532))) (node (node (node (lf 1400971) (lf 9371927868729675431980) (lf 1400971) (lf 1400971)) (node (lf 102816351084699) (lf 9150621011627589025888) (lf 102816351084699) (lf 102816351084699)) (lf 7315742765) (lf 1138740)) (node (node (lf 10256777031044682629126) (lf 1035951066443415604) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1035941177349128326) (lf 8191048000041778364428) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712130793) (lf 981896874993221643)) (node (node (lf 53330676293657) (lf 139653278580836) (lf 53330676293657) (lf 53330676293657)) (node (lf 52232775720983) (lf 108862389141536) (lf 52232775720983) (lf 52232775720983)) (lf 3391797) (lf 109955995041816)) (node (node (lf 1417261) (lf 1008918473160163404) (lf 1417261) (lf 1417261)) (node (lf 15101321377) (lf 130856782774366) (lf 15101321377) (lf 15101321377)) (lf 3408249) (lf 1008892084881096732)))) (node (node (node (node (lf 1204359) (lf 1008900880973856812) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 139646433149012) (lf 12819243183) (lf 12819243183)) (lf 125909249589412) (lf 3506559)) (node (node (lf 1695889) (lf 868404) (lf 1695889) (lf 1695889)) (node (lf 1144019321196232862) (lf 1071953476190060592) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 202317522370664) (lf 13422362635)) (node (node (lf 102814874558611) (lf 136352327729216) (lf 102814874558611) (lf 102814874558611)) (node (lf 58829174317131) (lf 111060070252556) (lf 58829174317131) (lf 58829174317131)) (lf 17114783935) (lf 123154631229526)) (node (node (lf 11476983971) (lf 105558888316992) (lf 11476983971) (lf 11476983971)) (node (lf 66526963769369) (lf 8191246172719034187814) (lf 66526963769369) (lf 66526963769369)) (lf 3440973) (lf 109956800512024))) (node (node (node (lf 10000375941) (lf 8043645201829859950636) (lf 10000375941) (lf 10000375941)) (node (lf 105564995961004) (lf 1008926169741606998) (lf 105564995961004) (lf 105564995961004)) (lf 9076843046387410583718) (lf 126452897726488)) (node (node (lf 11879456909) (lf 109958276907060) (lf 11879456909) (lf 11879456909)) (node (lf 13356277955) (lf 6272640657369000624136) (lf 13356277955) (lf 13356277955)) (lf 111830139851395718072385586) (lf 16644104312)) (node (node (lf 88521223397525) (lf 704596) (lf 88521223397525) (lf 88521223397525)) (node (lf 112713566560397) (lf 90169885884436) (lf 112713566560397) (lf 112713566560397)) (lf 3260675) (lf 1117015862219309152)) (node (node (lf 125355399856260) (lf 8486511185782886891584) (lf 125355399856260) (lf 125355399856260)) (node (lf 122060489244874) (lf 12752191550) (lf 122060489244874) (lf 122060489244874)) (lf 3318163) (lf 139646433148952))) (node (node (node (lf 79791760533807327459983364) (lf 1008900880974118956) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16644571321) (lf 9371954915616207143002) (lf 16644571321) (lf 16644571321)) (lf 136904835915977) (lf 1116978477548142603)) (node (node (lf 29139004497941) (lf 119852807929908) (lf 29139004497941) (lf 29139004497941)) (node (lf 125907840311491) (lf 118756383326216) (lf 125907840311491) (lf 125907840311491)) (lf 8523800679) (lf 918839882200645643)) (node (node (lf 10805829783) (lf 125358956118106) (lf 10805829783) (lf 10805829783)) (node (lf 1728595) (lf 12349259798) (lf 1728595) (lf 1728595)) (lf 3440925) (lf 85767544340504)) (node (node (lf 7046733833) (lf 109958277021768) (lf 7046733833) (lf 7046733833)) (node (lf 140202699612367) (lf 118760409858116) (lf 140202699612367) (lf 140202699612367)) (lf 3539307) (lf 1116978477548339228))) (node (node (node (lf 80999653353768227677749252) (lf 9150593961442522431532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816283967642) (lf 9372063005305799114848) (lf 102816283967642) (lf 102816283967642)) (lf 7315693645) (lf 109960223064116)) (node (node (lf 18143619768341) (lf 125351439925300) (lf 18143619768341) (lf 18143619768341)) (node (lf 40136939708425) (lf 7453223273088327909388) (lf 40136939708425) (lf 40136939708425)) (lf 136904835801273) (lf 1144026463994478603)) (node (node (lf 123705863954589) (lf 16643981418) (lf 123705863954589) (lf 123705863954589)) (node (lf 1777753) (lf 828759099465662500) (lf 1777753) (lf 1777753)) (lf 3522869) (lf 126450682724376)) (node (node (lf 11068532859376786292772) (lf 1117004865827684428) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 7181492323) (lf 3506553) (lf 1008892084881113116)))) (node (node (node (node (lf 1335435) (lf 105564659515436) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 1117012562409111636) (lf 16040452267) (lf 16040452267)) (lf 61029942616103) (lf 94560952975371)) (node (node (lf 1302663) (lf 1116994970222805044) (lf 1302663) (lf 1302663)) (node (lf 175926223028256) (lf 81372987424776) (lf 175926223028256) (lf 175926223028256)) (lf 974965) (lf 688139)) (node (node (lf 8043492070650799079562) (lf 123158724870216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 120410282221763) (lf 8781559983183671934988) (lf 120410282221763) (lf 120410282221763)) (lf 140204310257855) (lf 136348770959446)) (node (node (lf 15235113123) (lf 1116998268757901376) (lf 15235113123) (lf 15235113123)) (node (lf 15034163400) (lf 8560289140584953397286) (lf 15034163400) (lf 15034163400)) (lf 3375445) (lf 1117002666804314136))) (node (node (node (lf 13221666949) (lf 9371810775139363586092) (lf 13221666949) (lf 13221666949)) (node (lf 105564995944592) (lf 1026943867054456918) (lf 105564995944592) (lf 105564995944592)) (lf 7047274597) (lf 85770967089180)) (node (node (lf 1543675923) (lf 1008918473160097844) (lf 1543675923) (lf 1543675923)) (node (lf 13624729795) (lf 91268592222216) (lf 13624729795) (lf 13624729795)) (lf 1859795) (lf 864793387331960843)) (node (node (lf 87971467575444) (lf 15435874388) (lf 87971467575444) (lf 87971467575444)) (node (lf 13758972044) (lf 107762072190996) (lf 13758972044) (lf 13758972044)) (lf 3383707) (lf 125351439925259)) (node (node (lf 1035923583015338118) (lf 1035933474525855808) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 999919527894007962) (lf 972886383511928902) (lf 999919527894007962) (lf 999919527894007962)) (lf 3514795) (lf 1026943867054456856))) (node (node (node (lf 109960827576454) (lf 981879282807259180) (lf 109960827576454) (lf 109960827576454)) (node (lf 1531963) (lf 9371981937213971415130) (lf 1531963) (lf 1531963)) (lf 61030076604459) (lf 11543085067)) (node (node (lf 46732801122309) (lf 136347495612468) (lf 46732801122309) (lf 46732801122309)) (node (lf 918844288368394372) (lf 81373255860236) (lf 918844288368394372) (lf 918844288368394372)) (lf 16712130791) (lf 1008911876090232843)) (node (node (lf 12819095707) (lf 139652607492186) (lf 12819095707) (lf 12819095707)) (node (lf 14698569923) (lf 108861718052886) (lf 14698569923) (lf 14698569923)) (lf 3211553) (lf 1035913683047514136)) (node (node (lf 90067113590792198824411146) (lf 9371927884122838220872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9371954918371161129118) (lf 127556637229126) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3441009) (lf 864776895999770652))) (node (node (node (lf 112710479093893) (lf 1035922479409578028) (lf 112710479093893) (lf 112710479093893)) (node (lf 69823350956079) (lf 1144040757645885542) (lf 69823350956079) (lf 69823350956079)) (lf 7449960551) (lf 123154362794036)) (node (node (lf 48930482233367) (lf 1144040757645852724) (lf 48930482233367) (lf 48930482233367)) (node (lf 48933166948361) (lf 7305676342096147333132) (lf 48933166948361) (lf 48933166948361)) (lf 1007707) (lf 123154362794068)) (node (node (lf 864779649745649808) (lf 9150503897146556252218) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48934106603545) (lf 12349374500) (lf 48934106603545) (lf 48934106603545)) (lf 3506491) (lf 12482723864)) (node (node (lf 97318390292645) (lf 9150593979034708475980) (lf 97318390292645) (lf 97318390292645)) (lf 15504007363) (lf 3375485) (lf 8412724189696705167388)))) (node (node (node (node (lf 1597603) (lf 11543429164) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 1117015860944044116) (lf 1450033) (lf 1450033)) (lf 131407277777095) (lf 102263909990424)) (node (node (lf 1695903) (lf 1008911876090232884) (lf 1695903) (lf 1695903)) (node (lf 12953575601) (lf 82472499068936) (lf 12953575601) (lf 12953575601)) (lf 974931) (lf 14630469643)) (node (node (lf 18143888236557) (lf 13690896460) (lf 18143888236557) (lf 18143888236557)) (node (lf 981896882577490058) (lf 8191029990041315360788) (lf 981896882577490058) (lf 981896882577490058)) (lf 2089185) (lf 1144034161180262490)) (node (node (lf 3557138469) (lf 1116998268757917760) (lf 3557138469) (lf 3557138469)) (node (lf 1794139) (lf 999900284157935664) (lf 1794139) (lf 1794139)) (lf 3490133) (lf 5772050456))) (node (node (node (lf 319495) (lf 918828887621337132) (lf 319495) (lf 319495)) (node (lf 3557187603) (lf 1144039658134208598) (lf 3557187603) (lf 3557187603)) (lf 8121032805) (lf 837755301926486044)) (node (node (lf 12013707411) (lf 5772050484) (lf 12013707411) (lf 12013707411)) (node (lf 15235375299) (lf 855785093397463048) (lf 15235375299) (lf 15235375299)) (lf 991349) (lf 102263641784378)) (node (node (lf 2214846491) (lf 14630469718) (lf 2214846491) (lf 2214846491)) (node (lf 7449731143) (lf 127553281785876) (lf 7449731143) (lf 7449731143)) (lf 3260687) (lf 136347495776267)) (node (node (lf 3288653861) (lf 9372062987713613070400) (lf 3288653861) (lf 3288653861)) (node (lf 53332690034719) (lf 14497022040) (lf 53332690034719) (lf 53332690034719)) (lf 3424613) (lf 1035953265466703896))) (node (node (node (lf 352267) (lf 1144008871808516140) (lf 352267) (lf 352267)) (node (lf 11585104751532957909018) (lf 1026943867457142880) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 109412288167125515646877738) (lf 1144008872412823596)) (node (node (lf 85771907383428) (lf 119853881704500) (lf 85771907383428) (lf 85771907383428)) (node (lf 98531217821735768159698950) (lf 6272586616372495335436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13872496543863466164312) (lf 1144019866924613643)) (node (node (lf 53330676293663) (lf 136354475212896) (lf 53330676293663) (lf 53330676293663)) (node (lf 12544308436063486623812) (lf 6272613645666841002010) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3391789) (lf 94563771711512)) (node (node (lf 102816082649251) (lf 1035937872572366920) (lf 102816082649251) (lf 102816082649251)) (node (lf 1585320401457315872) (lf 122059347443786) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359091) (lf 900805693018800156))) (node (node (node (lf 7527046280383705464964) (lf 9372062976718496792620) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 140200686117051) (lf 9396248588) (lf 140200686117051) (lf 140200686117051)) (lf 140203773452495) (lf 136348502523956)) (node (node (lf 48929945329673) (lf 123157785346106) (lf 48929945329673) (lf 48929945329673)) (node (lf 119310502125705) (lf 8781415867995595816972) (lf 119310502125705) (lf 119310502125705)) (lf 69826975096895) (lf 9060565076)) (node (node (lf 1008911880453062800) (lf 9150593969139103825978) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 66526426882121) (lf 7305703377987562766374) (lf 66526426882121) (lf 66526426882121)) (lf 3440961) (lf 704536)) (node (node (lf 96768634470564) (lf 1117004865827848268) (lf 96768634470564) (lf 96768634470564)) (lf 107598678076773038304280612) (lf 3473789) (lf 1035913683316555804))))))
set_option maxRecDepth 524288 in
private def p18763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xabc17d82e082d705ac2ab806e81cf0c7419082b1067500f601e836d055a308c0734207840e0a4c2a0857b04f13056059802d1829323601780dc8577140424942b985760ae425e4c8b85660b5a636c27d0145155e29d855698ab0d1c1724c4f80360372303c23b04b90c0618080548a8b007c0d7403f8a8a00fa301c5ab05b918062b885f68bff062c0d545fb8b0a13ea2fcc40705b10ad627d8585052d0ace15a82b30979144e10e8513051917ce29b85028bd702c42f1c02902fd17862fe85db8b6a0f72028c05101d116ee19385930bf9117e1a982c506bd0cf62798c54855b0cf4156445d89e616ea027c4f3189d00ee01d804e88b713d422e445989ea117a200c4f508b50e9e27a8458874713dc1d342dd89ee0e8a0ecc4c10801041602e81048367017c0ec410780ba041a084c05d021101be02d806e8083010416e403f807e06ca073c03d01cd039601e80e481c700f40714249898a0922123c4c5048d092e262824a86cb130c1b2436389860d8a1b0c4c306c10916262824489c312fc270450389e6140a12ec4f904b90ea627b83a8874b13dc1d2426389f2098a130c4f904c1097e27c825e89cb12fc272435f89860d7a282c4f30a09142627985088807130420143ff89820ffa2dfc5eb0bc116de2f585be8b0f17ec2fc455f8bf6157a296c5e30a5914ae2f9852a8b0b161c2c245798b0e15e22b7c5870add158e2c385628aab161c2aa45b58b6e16d22d5c5b70b55167e2db859e8b2716dc2c945538b6e154a2e5c5db0b9516462ed85908b83176c2e044af8c0e12ba2e2c6070b8913ee30184fa8bfb180427d45f98bf213ea2efc5ff09f514c62fe84fa895f177c25740018a620002297c52f000114b629680008a5714ac0004c43898a310a616c4f718d9141e27985068ba3019c616431980d20c62041c063010501fe031807e863701a418d431f80d20c7a0dcc047037106de02381b683cb019c0f241e180ce07820f1c06703c5015e02180568103018c04040e9808a03a2029c04300a5045e032811685c7012417142e580920b920dec047037915862b5814f8bb61582076c14f01d916be022814f0ba10b9e02482e682a7054c1ec457b8b5e15ea644c3c110ad321e10180af046932160d18c0698a3011c6284c83843606d2640c217091914fe021802b00a5021629f80848ab7009c021855a982f00ac60b4c39869a028a2e8c0e9000e30e208cc0650ba2046263fc5870b0a0a6a63ec3c1146531ee033820b01450c76034831c864301a41904c79843612220ddc047037531de047823498eb08742444c73842e1222054c0f5015131c615782d68abb16bc2ae4c6f808a02ec63740eb808a03aa637c14f01d114f60c481aa8a7314e429e4c6d86aa0eec1d24c6b8776298a62ec04718b9316e04e8c6a83af017c0eb4573897e316a2acc20f03fd150e30481418bf615ca054c03b015205040b580e30a861562635c08b046931a605a823498cf00d406e420d841a08d2615c4c9077a30aa632c5e90afd318e2708c6189f6179c2fd85f880a3022c04b805098bf011405d80ea98bb08346284c5b8992138262cc6090b4b17ec2d245e98bd617a22a0c541010916662fd859898af131411d82468a0f13441e08506988708ec12246058c0e181462145f586961222147c157051d01f6055807c8a73178c29c40ed808a03b22b8c6070ae114ee2fa853a981712bc27d8c0b0bbd315629b85068b7712fc29b8c4285bf2fec2dd407d80c6009c03e42ad855a0db416f45d180360792028c02900a1150e2f18542836b011c0da45498ba215222adc0ab00a115162a285d10ab5171e30481b18bf6171a0d6c1ad001206c2629c06501860462628c1870369015602180548bb3124429ac5350bb1313e2648505189b2ff426f4c4b80920abc1714c49899e311e28285378c0a14dc2fbc5f709f530e605880508513019408c4287851202741434c2b871a11146154193987215c20c8c191032612f2622c0730675310e2648c3a8acf17ec2b345338bd214cc2bf8294988302841ec4c3d89f60f8461e85f8987f160c14b418d831a00822d9c3df09860d442d9859b06c130f62fd85b0987713cc2834c398c0e159259dc2470ad313ec59d856889c712fc27145e18bc212ba2cdc5eb0b3530de2cb85a38c0e168a61ac26b04da09040f14c338bd615a2618c07302e604e2617c17100e604e2616c21303c530ae26f83dd0bd217ac2d9418b831606241374c2984d609bc0338189042a078a613c27f04d50f5615b83d4984b01a41a082b706410bc65678ad105e22b22170c04905c1308e2c58c218ba2151260fc0950136008260ec4c10806306e27d85bf167717ac2fe418d8316063425e40c181820d6a58fcb41163e0da459d4c1989ae13c260bc0b102ff010c028417b82fe022c0bd4c1580860c0c0294c138422122a1eac06906820c621e9c3d5013e0f4a608c4fb052a17e42fd857c981f13dc18884650746303627d85a31817181c2fb4c0989ee1194188845c980f12fc27083ff0bce16f62fd85bc980b13dc2398c0383de300627d85610bb617fa5ffc4f706220ea2063c0c1018e04da5fec5e517f7181c3024bf9897e13341c084e297ef12fc27184a104892fd62368bf3844e12520dec18f042606f25f8c4f707760d541d14bef88d60c9a5f6c22708da07ba26fc4bf09bd) (ReplayFast.packedGroup 6 0x11c5c982f105d217e45bc461382ba16d41f142f9830a0be405480f3158d0be60218ace854703c4560429180862b0405482f50092011c6898b85178607045f58b76815301245da82a3159202a414882f917d62cc217cc2910092011c6a98b91038a2ea2151cac900920be456480491a2a0a8a17ccbcd05f22f5a151cbd305ee2f32148c2a30c6d02a6054804916cd02a60548ac90092011c59b40a98c262b240c28049008a2d5c05b8637052202a259bcb3917192cc659b804916622d62309c1850236184a564c04300922b22176c2ed15a135860228043153d357e672848e9abb0fc42044d1589de2e9e174839a96e315bc1254b3f899a138a59cc1c5174d0bc6024804305e20bcc17a8be2966f087c0e28b58966307045b84185971e0612597cd1518ad2a5e0e08b76830b06140248b38830b061417a8b3f05d20614177804716622cbc59b418580862a5a0c1c185030612ba563c3690c510bb61768ac69ab70fc42054d4787e2103a5bcc1c116f12cbe2fc81c1165d344e5da82ef176517e600980030bf12fae2038d4697d313242814be180f60cea5eec5e717b7159c1224bd5812e02240be8b97808a010c5cb4b9988d20f7a5bfc35106bd2db6115829a96b30124023804315662db40e58b7e8d4b1a9428e8aca87d70fac2eecd130489176e2ed85dc9597026c04b83d88d4b1a94023800300221a645518acb172a07240e08be916f606bc2288b5895971a6430e837d0d412a8e024804500862b4c551836915952d66022804917c22d645ea82f306d21b825cbcb27172e2a54022804301de2a725cbc045164e010c5524b27964e03d407d8b1a964f2c9c0788b44971f003c00180dc8d4b025c28e809b07b235745c78d5b0d492e3e04d80990092011c209848b17b62e5c5c7841517312f6e5f58bdb082e2f725f5c41908362faa6aec4ef1781356e04d80990092011c26b8431891210c26acc47b0a05355e2ed860e8c230a542c286108d13059c3444d559a960b626a9c049008e0bd40e48b8c8c6f026404482348c2718dc3094d4d9a9a1872317c62f0c460b6c3144d51838a07045b74d4f80862b040238b850132022411a81c5173535360228043169e2b0407a8b649a9701240238d4987e210ba6a3c003002206ba69fc0d319a9009e0138d3e860300b41804d45813e023c0be4191832206d2084c3a10211350e15f84bc9a83022404382b1006e008269fc0ab00a534f601a840e8c870c341d946258bbe172c1d345a98b9616a230cc5c50ac9184e309862501aa186231bcd3d0c6e034c3214d3d81a2033c3384d3b88e60c9a69cc02900a9343624f84a11a1934de0a88cde9a6711841de8d330952127c1d38d358b8e140a699c3bd08c208dc6974d318992137a68fc3f11a3d34be1de82dc9a5b11dc1f783a69a5701ec1004d29859a0b4c0104d278066020a575c4c515d5175e2db85d69a4b14c461982449a47161c25283609a430e346474d1f889a102268ec06900ca0eca68dc0931a33005c0da43df99c20f7a68bc2471a2b15bc2f884e2995b03246564d138b8215aa592c0c902752bae2b48c4295ab0fb41ff412380ce048c56a811f02422c9256ac12300c6019c56a811d15d532b625f83850bfa14c42cf8cac9a230c441d3467388820ffa313c0dd0275186e68886730c360354313467381a2033c3394d118c2a18e406986449a1f0d441bb83609a1b0d842d0c2470ade16825afc063002a001403280dd02692c8e2ef8535091d17662ec85de8247018c033806515be2d7c0918b229a1732742004d098bbe341e29a84929a0b13e42c34d03887e0ffa12ec4f904b9340623585fc99ff08ec59d4cfd877a0e925e5c479179533ee29a85de996732cc2984cf9998e0d7a67bc03300fd3126279846708fa312212ec46703aa17dc2b8825c832b06540cb84bc99eb0904679c4bd032e09ba678c4cf0a0933be05a8151014508c6105823083c3082c0fb818903c10fae23483ea8c0b18142f24ced86a60e92675c3ed03b133a666f80a300ca09ba673c2271821339629a85ec99c731641d24ce18b6a17f266fc067042a028a062c0c50511075e0c081eb03ad030e0aa80c301d10a160ab8265042a0a1266ec40119b709c40e98268846f16ac30785a90b9611e41d3849d0a0508be11b808d045d15fe619857e99b301ec09e4cd7888e110447843eb87d60ffa66ac35106e20d82070c35106e2141c1b0859b0c15036e070800701b5334e23c850499a308541464ccf8986177a666c4c50bbd332e2ef8535092933262e7856317d90b5e019832f05620b5a663c59f0bf9116e230845a998b09d41304c9188d63242661c113027533062ef85cb08b132d61ba8cb506c1116e23c845a997f17142c64cbd8b620f7265dc113076132e611c8246996f0fd401043a3877a0e8a65ac59f0bde138a659c59b06c132c626484e2995f08541454cad8bd20d8424f84e2995711ac1944ca987ea0fcc0104ca7870a0d7c160833a994b05cc0b780a29947089c0f84ca181aa04aa64fc375191d32762e585de993713ec24d84e2993317dc11d857104c5325e63084de992b16442d44c938476098a648c06100b60ca2647cc6109c530be28b826a8253017402d81650251308e2d3857b8bd2138a2abc3ed08b115061a983a8851f0854132828e855f16442a842ad985e028c031813884f3)) (q (ReplayFast.packedGroup 6 0x119c2fe4e0588fa133c2814e0386a633e2700c3c5146d37fe0d08c069bfb034c5d34dfb820209b26fcc1a5183537de2808c109beb074c2ab4df38a6230cc6e841eb89ea07aa6f8c3c10a0537be1e08a0a996f104420582d5196d37b627984c91b7937ae2da8de987820f726f3cdc3062a044c5a683b1096e12ec614826b081e085419782d503c604e431380111a6d379625c8c289bc7066c2054de186ea0e244e64cf9898633e26ecc4c31bb217f23a6c0d30e99189e03986269bbf130c53d8a6b09e614c42cd8ddd99aa290a6edccd510b537662cf86fc9baf168437e4dd582ba0a6a473c8ed08fa239a183c4c9098a13cc2c385e71b7a15cc1b78435060d020e018808286570d745b341eb858e119426185fd0a622e4c2c985b7065607ac2e84d43857a350a5b8cb7109f5374e1ba8385146d37460d2824a9087118c4214b5787de11f41d3480988ce119440449fb96ae2d6459b81130c4d11be4fd847108de21124fdc87308e627ea421c46708ca210a6e7c55502592d5e00d801d16ad373603685fd0b260caa6e5c3851b3703545d347e586f61f92686cd9b174f34345d34dc986e227ba6e3c0d50bfa36fc123859f095a0d8a30cc61908b10f8e1f183649b8b066c1224dc386b204541d84dc199aa28f26dfc56d0ade167c27d84a506c536f62628c8e8b670f042d94dbb998e0d926dcc2b706820c6a3f7c3750fdd306e27a83ed08c6306c1ff462589ea0fb423186249b6f023c19047b782ca05843db4db589a20f1419e416382c61f626d9c479078a0eaa6d8c01d064136be1e08a308af713242bd474381521b92371c0a90dc51c4638883c10e8536b600d801d03ca02841904d9d813a027c6ce4dab8b4a32f2649c101192536362348d8c9b53007400580dc9b4f0e1465384e49b431124247401380263682504c37b1411155e23185569b4b150406481010275368e08581389b43026c1904ca78bce166465345a786a635dc2d3859b194d367e26c83f1086533fe27c84c519fd085e1a282171b39065e0cb8189081536760f2801f0641360e4608d831191308e2648385184635da4ecc385071227626cdc3851b330dd451c4d9785a2347a6cac385191d2e9e27185e70ace16645d34d93895a0d826c8c4d9036a10ca5eecbdd09c933ae2798cea9b1f29ec52c84f31b09360e6c188cc9b1b10fc5c64d8b88960fc42154d89878a28e26aec44b1ab9361e66383629b0b30346bb45bf820209c42df823904d531661de8d7718b235662678d589b072de44614d81937a200c5158d69148910ae26b842a9aff11ec4db4d7d9866092a502c3bd078228125e7c387179d35ee5f88a0a9af30ef45f34d7786a634ba61bc3530a8230dc1af474b81aa034c3a54d75807206ba642c4431909319614d8c6509c135ce00581ae9ae310fc6034d6f802202640f245fb8bf60a626b6c09d02f9064e64981931885181630284e29ad706242074d6986e203540b283e319a9359e04c80209acb113c216404f88f2013a65ac4cd1969358e01c833a9ac30e0c1b889ce9aab23ec28388d49aa7116c23c8d338b9618342824d3185aa06a42074d2d81aa0d443f84c4d89e6313268acc33048d344e25f84c31195343e255826299df0b5419d4ceb8b0e179c2b9475381a603543a94ce588320eaa670c3711485330627985870bce34c264ec0a90cdd326624d858698c30e0c1c289e0989b116c2308c9c97fb08ac6654beb841608d25ebc59903620d7c254845882c7058c3c64bd389822e4a5e8c165024d27461c1838506e227425e7c38306e21e425e6c4830f4e2ea61bd879e972713d42318b92974f0d842568246974b13e464c4b9387da33025c8c4f30992323a538c46914e12e3663084e497170e0c1c288b0886f0e141c3877287d7059431b414b886e0faa01ec14b007919ce23486728ba3118c2e84b7988f234ca084c147021108de230823685e3083c677415982b20bc25b3c46319d52d6e2308d2c966f2cdc03f8b598012002c5abc1e301420c6a5aac11307652d360898b4b876212ec1374b3980ba017c6494b37811a023c0f1801f06351c0609580d50e012cc627984f70e412b4626284f90bbd2b3e25a8268958f131464e4aa589ea1314030805b153f177c2c883288e1b30040f846fd81a6343a339c1a30ce519ee26885028c5f173c2b181f08c57006c00381ae8373061c0dc45f9892a339427245d1858e33aa274c46d10a112165938ac289072c9c54e8b2701ee2a920fbc26f03ee30a2159c4bd05660fe61fc802087571324626850285eb063c2e842f186860eac1eb42ef8906028424242ed86ee0df41c08a1e85230a4437b837b0de10a461c283750e19061631583710c5102a6022818500862a7c17480a9030a0a44022804705ea2d6c5a685f903822d2a148c0451ac20bbc5aa418585e20a4405482ed05de0bd40c28bd109de011c5c581c5158e2e92176c18505e20a440548ba7008613bc176418585e20a4468a818487370d4c1af418585d20bc414880a9030a18bc078801300060b6433d8d4b09d20e6a33dc04700862b3c33d8419156d19ee37e80d30cf52b3e0218ad087c716642d883e28c5f0bc414880a905d2004c0018acf09d235543174acf85d20e6c1784ac98a062ff42714ac7854a095231bcce107c50be60d5840e82d7029c0b542f181520be417982ef179e) (q (ReplayFast.packedGroup 6 0x11146604307898a28744368a6d0ff211b42798dc6853704b415880690536148418385f91b720c7c18d8113169a02841a28c3505ea2cdc0f181970a3a09c46cf813b086a03242998d0d12dd14ce42889951452089c52085328bf31484160830d05a20cbc6f3851d127217e4236883b10c621ec22283531b4d17e663085f913be29622fccba7019204ec0808c3710c6269c4ea85ed844e163e22285f8860f0a6c09682b1098a2874183831f02262d341d88a39166e14741a7813b14d6032465a4307860e379c27b8a4a853704b4158830d09360b446f3858f0536169e2748e0b08da20ec4318383077a36ac6bb429b85620c841a28c25065e0b4416084c5061a17b414d852518c2363c2d38a5b13bf13dc70145a78b4e330422289d485370ac41908345011e028461282d1061a14a41198d8b13be0a6c522cd8510f9277e4de89a71afe35e214dc32f058213141868227053603243ff89e314ee2a2c4c4c43b19951ffe27985310bee166c2d183651aee0e0c4ea429b898a04f40ae829b13c60e0c54586368537131427985870afa0a6a2f6ca2b139231646158a148b1f04b4158849b098a29b4279830689370c7c4fd8b4c860f21b42368a1d05820c341978de714960d4c29885f70b36168c6d28362825b0c34183812d0a42257424d884509961f4406a8dcb0b2a26242c7859b19aa26722cac0d5061a16546b4885a8b2b059428e89ff1b0201b46e785948997211442889e90fd626545ab8165044e31fc2ca449b8a42147424d84e908da21ec6e587c4893729144b783850936035465c449b8f8a1f6c11384cb0936129c27185e70bda17c42b385350b0a091414a819b04e2103c20884b1086a146c23a8490899713142988dbd0bd2132c27287ff1b2e277a522c8510fd62654514822718ca10e471f89de825b0c1c262830d12ba04b44228a9f0fe221f44018a0101aa2d5c522858e8fe32114262830d09e614c42fe859b0b261fc406a8cd512522d5c42d47f189e617f42da87f106e237a24c4c83316ae26226c0c87b13fe2d5e0368328953f21144288a2b13d21fac279806d153d04b64ae8307025a13a47058b5708da21ec29287c501aa20cc0b2885b0b670dc42d94b5789d20e142368d9b0f8904b64ae830716ae04b453d85251b01364603e830a948b166c66a8a44825b0c1c4ae8b571b22131427985310b3604b4292880101aa3772096c95d060e2d5c6c884c509e617f42a985f717f614c42cd8d951aba377c66a87f1133a0594096806b067537be11384929bbf03543ff8e391ab1365640080d51bbd36462628a2b145213cc6ae85f7144a2fec6f78d589a2b14944ca4b57898a39045158dcb10050c1e1838b5702260ec425b84bb194f30a42074b578a4213141868c2516ae329c18e831f108a02840478345003e0afc1198d910a3a39142fb85a31c26131468a8a411b29391627b8863134e38ae1138a8a9a2b214450a8995144a13dc11384391995329e653846d104d329e28e8b570a4213141868ca71c562962653ce45070a391c43189a7044e392424d84a5094e138c2f385f1194e157c2b3858500d6091414a81f1033609c40e98d15081d392626285311b7a17a426584e514aa347c4ef4e47870a131418684f706a614c42fb859b0b460d842a080c9020204dc0ae86369c8b13141868a1509ee35ee2fb85a31af5390e0cd83f118fb10d42064b578a4213141868a1d149621b44d884f708da089c2fb85a30a82040429084c50b0e15f42988c3313620a6c608815d04e204dc5ab826a860f0c1c301cb4d1bce27ea183c3070c05316627984c50a6e28a46c58e0c8c07180c63e84e918b21494714c46d10f531667058c590a51382e236887c98b33574186846d10c6316443b4c7d861a31f42928a2914b2382c53d4c7d898a0c342948d5d1c52131427985f717f6168c7068d7714aa31f46ac4e0d942a38d451243078c06383461284c5108a0c1a706ce4309d211b44318e0d10f9390e2628e411456296c1c284f71c62323a720cceb172210e44ef83851c7f365c5124307860e0c345c88e299456326652d83531c51180e262830d149621b42368602856713641594c6582ca131414d8c65193215f271ec02104820aca71dc7e3100613cc2dd4e3987821fc2717c43f099238ba53fc5bb00da29fa71bc3c110b5277e21a8445087210241f889de8c07180c51c41d989ee1314714853109520d542db8a3d10b606940ec484588d611b44224e35877a3562301c35509ee29b42fe83c50c0538ce236846910e538c626489709c5313dc2fe85ab17e234bc522430786f638a41838a449a2f13346de4cb99972126c2538d169c5f15cc5edcc070bce12ac5ed4e2d89421772715c4f70bee168c7094e2986f60e344e74daf877a36ba713c3c5077a28ea712c26f04d608540f14cb9897e32e2711cb85038a2b0264bc4bf192d38860808e1f84e209b2632c16518c9345625c8268997336f429884a11a2930fe2a98c3e96af032465c45c788fa2d5c2e38cf09ad735ac0f145338a66138270ecbf11419386e2fe85ab17e2283a70cc3551419385e5f888be9c2b2d5c2e38e049483132c2668a409c2729ac5218bf114b1361627984c310c636144364e1189e6130c4fa8d8513e1383e27984c314a2361452f4d6b87ea35aa706c30d1845382e2618c231b1d38261638cf89c0f) (ReplayFast.packedGroup 6 0x30d22d2c33b046e018c03b84b50a1e326c13440eb81d60c266cb82f90732136c11b804300920c2211bc33b1932018c03b87db139903ae17c87b90a520cec0318077004e326c65a89cd1472006c13480dd01d60a74150823713a22f3211bc33b00c601dc65a89cd07ea102421a8c9b147209bc080852904d20a8414e827119321f6c263801b01d6037401387b9072a121419883d3061a0c1c07085a50f661eb43e18541077608da2d2c4df0bce16942a0804f0f691ee617c84838a520e5419d806300ee009c64d8cb5139a28e400d87b904d203ac06e8391053a0a8424187ba996b004c19847b98a52006c12083f501d60374134840904e20a741508435090a25843dd804f0f71326e6b5809903be273264cc4b709760d6c207810f18510be600f800b07e60be2063c0c706b531fe33c8677139931e647d83bd11bd22a6454838d18cb0de446b48a991620dec45446ff8dfe3186188888e98b330b41dd8daa8ffb223c44487fd110d30ae27b84f511bd3076266888697cf0eec46b4b5f86860f6259ecb3d11c60eec46c4b5788f22f9c59ec3c1077a233a0f1c09903c51db659e876d0702234259ec38f06f61daa59dc84d04d6054409b4a9f953e23ac22288ac964b12fc5c64a9f91b6234447488ed1b6623aa1d5c47907552a2e23988b8950b09ac13680671471296e42284c514b6280253fc06500ce09b23c8c38f06f60e343c84a5b895a200a522c087012205f45af49cd947200843c9c10f1c490e463c98381072227323c9c79306fe1eaa2c7c58f149928e612082430041288e03280630275284e27184cd120d28062628b3a930f13dc2fb85a3185a0ea44c383111339213609b813b015a05f2423c22710f5211627b84f514b1200e4aa8949125625bc3ffc3bb181d1ff618886fe8ff313dc27a89528be317c464d47f5899a25023f8c113062e143428a8cf51ace30d23f5c4f5129a248c2fb85a317fd1f8e30884c50bc11f8618883a28fb709041fa84bc8b1f13144fb858f10dd1f461888b788f8b118470546ff877636ac5f8467b89a211e4281467388f22fa2313c46108da218a308c4611c5117ee2fd846508ce211a2fdc87b08e627fa2fcc49f04e210041d281d31bf513c622584f08b4f118442245958782266a2c7c5df0622164469d4581820209aa2b9c6110a0915ae1e2867a8a6711e41888c0905320e9c0e98271095209b40808bfe899710246f284108937067c1224439813a056c61a430781c20c343018307109a213c5bc8854860f038423384f5098a0c3461289330872126c2ef85cb16b6289c26b83068937119c262830d074624c221cc0e11266119c27a84c5061a10e470d8a18887303844998467098a0c341d18a1708f210e41f884a3138a11346cb849b003e002c15881ab0819128e2228d5f0ae510e6509843919d50c1e1f8844b060d0fae21a8490874713d42fb85a30bbe172c1de83a31a5e0404254849f08b20cf40e98e1e87c70f1428143079b1610bc1a28c78853311e41d3849d0a090766138815d0531038606f8e3301c207644ae8939104e13144b181a50fa203546be85310946129c124856b0ada17042cf83ff19aa10fc28e8a4283b3038406f8e3312720764183887d098a13cc3e280d50a62166c6ed430781be038449c81d91c66131418381a507c614c427984a3094e200c06a82490ad6170433943e38b361f4406a8cd5128d0c1e2628a730ffa13cc06a85310b36370214dc4f309ee296a0ecce33098a21b453687f914be13cc06a8df281c3037c070852112ba07640898b4d1976074c25d826b04e2209c4b1829b12190aee31380a28467131429885df1866053c124823303e50a6e0d2822717da09f60a78581052908ce0358b2483b30c347198953098a13dc2fb85a317e2251a096c15d026d038606f895d025a038424d82bd1976037c719830d03b208cc70782c71c2108ce53982c7140103864ae80df025a08cc0898b4d1b860c541d884bb04d6389413880090022189c69b81370192251c070897084670c3406f8e3312ba04b42628c99098a13cc2fb85a31aee254a0ecc0df1c660c34522830d0466076452d423389e6383c0d28441183904b671984c510a228ac51181a504662d3409689fa846713cc1868d7b142904b637f885102262d3418a8dc30762282c0e984bb04d6389413880090a0e189c3048cdf0abe09f45f6899481bf1314186812d05820ac414d82bb0a42257406f88450636132c050808f0466147418387c50fc61f6c1138a8b0b750c1e6e585951375037e29082c105a20b5449c80df08da1f1441d883301aa0e0c0b283e281bf148426283071b86037c29980d507d617ec4c143eb81aa131448c8383150a0faa299c7c50fc21f6c1c182270b1e147440043078a3a31844ef8a591b961fd215dc29b025a0b04262830d057621146938307153e38ec3f8887d14fe2802183c86d14da1fe44fa84f31b990aee14d812d05820c3416882d5060e0aec2998e0b0b4e370c06f846d0f8a035471b8b3c8a670aec16084c5061a14cc6e180df0bf2200c4f180d50bf70e0c5428dba8bf3358426284f30a62166c1608cf91a5a0d92299c53313c6296c1c189de8a67131427987ff0bee03542d18d770fe90aee262885109d228ac3f589c909e617f42c385b50baa14cc5148d1509e613140b282270bf60aec1f04533871a)))) (q (q (ReplayFast.packedGroup 6 0x35c0ce82cb070a0d4c5ff84e309ca2fdc7218a40883b0fc4206419d85820e141fd881b033a0b2e08082d717ee1074272419d8d221a4c1c2854105560b2c2c4852b033a2fda263c439098a13dc252c9410947133464f4425989211f41f78cdc872336241d243898c6224cc48f89390622131427b85fd0b562fc449740c18712004c0608425111214f4441888106a631841c8445f86a60b141c8839b0622166463c8cbc884b22141c4c01307110efe1c18391858a0d7c193838d8b2216721c4c11b07120e341c883bf12aa17ec495830913be0b1448d441d833631f21dfc425077e169c1c284c50ff224542fe82c50b3e0d7c24f8dbc877f10942d3835309ee0e142628257083a277c2fe84fb0bce0b2416282c30b3e16ac2b7868f0d1a246440c836117fe303c06683bf020a151c5fb8445833a14b2212c9210b4e13dc26285df0a6a206c488844517ea1484481439189be10e425284df08720e4422f438d92660e2449d8631084a0e3448944259226207429085ed12090e262638389053610942fd8955098a17f42d5892b09460e0c28744a393ca16944f044258b4e0e1414d84c5084a2e444ab4425898a17f42da838513be1094162891d09462462212c92d077a0f721c4c4c70872257c262829b0bee17145fd85fd0b56109422f838913b2270c29989d288bf13142fe859f1246245c22f894c898f0a6c26289330c62131c50c89c5142e132469044c78c6213142638a2913d61f8451644c7898a131c49c87e11279131e26284c713d918c6318847308ca2142318c9e908ce20fa311cc0d19d916961888d768b1f0b5c653453d90122a2c408450f858a277a285c8b5118213a646483111b0503ae4fb80eb149a2ffc53540ad826e04ec056807e894b27dc4ed8a6b058a163a20ec5990b0e13dc25284f5083a0d7a26fc4f709ea292a26dc2d71852102a263cb91071a27044e287e11391128e1888c22853713d414d442593ba293c212838913bd12162f8856f048a129c2508c8e89070d4c67e4439887211942338840887327d4239886c884b27e416289dc88470fd41f989cc883b27c416289d4880b0b5c204840b059e062c4e643ab88c213a21cac4f709ea28521bfc07719dd0d6e23c8da0869b14f40d58347848209a2183ce0d145505660ac830685af12e41fa8e2483c709ac13681990482078a159c4bd0fb6090c60f8321066e018c51c8097055b026414642a581ba2cea11bc223052903ae5268353143d030606088b118ca23aa060c0c117160e3445340c1915a0e2446140138026044c01e80c10a2a09ac13684bb0972090c03383b50fe201dc16a8d3d027503060098113007a031c1ec809501360c541a3834b01820ed416782d105aa12cc25b84bb06b2008413782f5032e10cc22940c7812210e2060c315066100f66f38b54802703ac16782d105aa004c01e80c1053a08dc51c89cd018e006c0cb82b308a50a760318069066d08de18486e3193a02a427a86e10cb21b9426684671b7900f601e80130a42093a070c35119f1031e51c89cd04d2143c241403d802603ac29082d1007a2f540548622807b0b3c16a8a230a420b4418483951472273400d848309b21434287850b05c6109454282690f66042c0ef80c7027a05f46db8b3516a22ef45e38bb717922e1c05b841b0079031e03982d71871004e075852900260b54063800f01b9031e16782d501c2031c03280910126025415640c785aa0b3c62789cc802714a406380eb05a20c241ca82d5059e288c0098131046e0a7464e8372818f0f4c07582d106120e5416a82cf080e031c2948a9f167a2dec5e3829d054a06642128bab037e2e52063c0eb018e004a0ccc065001a2a12070c2a1025e03740078a84818f0b5406380e11c4a043c06e40e184860372063c2d5189d004e29480eb05aa0b441678a23018e04c407082a705422b3c00940e181d60b3c16a8a23018e04c429480e1053a09a425c82410356102a070c13701860b441ca830901c104c60cb81e281c30b4409e8027090a2f8c22384490f2d004e5118483139a078c00780131a960d6c1bf8337172e04c4150826c818f288c29483d301d60b5416882cf080a101c06382a7053a04dc09e8425021601cc16b80e1096a136c20e842304d20d340cc81e281c310141d58452818f03ac2028435144614a416882d5059e0c2406382a108a60eac25a84c704d609a4080813103a603821d5c483139a003c1ad83aa8907006c1ad87da884b011c17a8373947209a2063c2d10612101c2028a2307a60e5416a82cf026e031c09e810b021e030c03982d7004e12141bf83ab096a10742118425069a0dcc0ccc0110332077c05143ab8fb638f460f804700920264244843286ff136c3ed8373939a1d0c31886230c6a118423c84a286130c244e887910f4e0bb45064309861237841b940e1866e03ac1e982c1061a0c1c0708c3712aa137c2f3846117ad078e0f189cc8613281c50f837f138d04ce03280171c4903ae0758d1318560be409985a50ca619dc33f867108da0e1460e8c8e82670c243dc82f9026508de1e98a9f167a2f1a099c3d3072a03ac19d806300ee326c2948cb5090608dc51c802711522cf4258826f04d22b4c20481330262030c14e8b27086a1dc43b983ab0ee903ae07587b9996a1ee21b9c9db06e628ea3dcc2f90b491ece06180e9013a) (ReplayFast.packedGroup 6 0x13d42fb85c50bfa16ac2c385d509060e2423c822887d713d426285870baa0fac416885508f208ac24843eb89ea161c2ea83eb144e266423b822887d713d42fb85c50b0e175421284790452264a1c8c013045e112c21a84c50722169c1f584e3077214cc27989bd1c5621f21f5c0130722169c22584350286131414d858707d5101600482a580360a921c8c013045e112c2288143098a13ac2768391080a00f41dc86030bde11b4419883b070608ac5ce460389e626f443e89e3044e0e0c54645ef889610d4299c5870baa18242068d5912d110160a18013089613b41c88451086a131414d837f080a040416b85ff081e0b041f585990b0e189c236839b070620ea1f5c8270c1217541f584df92a638d44b44405898a101421cc7c50c4e120c1de85ab0c1e11b46ac8876880b0a6c2c385fd0baa16ac202840d87d621f2202c48314aa275423d8da087d72fd44de439185de08bc4ca885114562894113847b1745050e009851d02850d8e0698dd6858712ec1ac8e2500120a920accc670819050e009852512c2056421c8143098a13cc4ae85870bfa17dc30485ab0b8a0d8c27183b908f2140c284849d04e20b0a1b1c439124614cc4a64229844612420acc143098a004c1c884f508c2161c2ea8159136a1cc443882cb044e10d4225849108ee29a20acc013098a050c1c884f508c2161c3048159007a0ee43528e050596112c4ad415982860dfc0ac809989960b2c167809701320a340f1415986fe004c0a184c5072213d423085870baa0fac298859b09f6158c30482d7089617fc23c840f04520b04167835306c6078c0648271027633c419789af02b221aa1f5c4610dee213c4c882cb08f2089c1f5439190da1c9453689b1044e0b2c279846d086a112c2c38a650baa11ec24842cb89960b5414e84048287004c292811309be04042628143087217f42d582cb0722253426283530fd50e4650889e717fe0d5450342cb898a137c21c85fd0b5628745258a6d06a60e420a1c11309be13140098143059611842c384fb0bfa17542b185ab0bde253423c84c50226137c23085fd0b5613ec2b185870baa0dfc08080650a820c3448586a11046108c0acc22702b117be089837f020201944da873110e2293c11384230a820c340ac847708ae29a45f6844b1bc514ae23c8425044e05641f8872308450b2e089837f09be040403284c5149621b43928a6d13620d4c211822708da161c27d85fd0baa158c2d583a9074a0c346fb815988da124421a8337081601ac0cd81f48287044c26f84c5109e28744c88a2102b20eac113847919f6050a114c8611346089c22584ed045e0bbc5d142078baa174c0d88bfb0a06142424e8cdc8287124419882d10892271a009c0130182169c06f8d130286232c47588f909ea10dc29541438182004c06f8d130b4e050c4428385111e13d42954147811e0f620a1c01301be23a427a88c31a26169c0a340df8026030406f852109c60ee4165895f0c2613142d38257127617bc2fb85c50b0e18242ea892b12e61ab441486b108f230f428485030926050c24e8229040e0c3c1d345ef8c2633843f1458988f217ca165c0c101be138c1dc80130596044c29084c50b4e16241c285ef09ea0f7c0ae8cad026d17be1c28521098a169c4b884f30a551626262893909ea161c304867312790b2e06f85210182004c2d382cb098a138c1dc858909ea161c304867312c116262628a6d1c6213cc6cc8c8e8597030406f84c50026169c50e852109ea138c51083b90595037e2628013018216242fd85ef1276037c4dd899f09ea0dc429540df802603042c485fb0bde131449d80df09ea14ac1b889488a57161c2d881130c6e0f740ae83b902722d2c59b83b281bf004c06081130b1217ec2f784c51276211c521837101be0ee41ee86030a5616e206fc0df076518c61468c348c2713cc27a8a7a8c070f742d885991a4517be2c4895e8bd30d0c18d45898182044c00985a70b12143c1c284e50bd117b606481368bd30e142d38cb9142603242f78613026d143e28785a586f624ba287c5a70a1d162600980c10b4e1fd449985890b1f0dd44a04589898a323c27284f5136114ae06485851baa04da287c90509cb13140898cb90be203242c280ad026e00240ae8e25052e12ec13883b516b209b2271c1130c060eca222c3b916a90b0e13681d30801030600980c11a2614f416188e1118230ac25188ce8587030416188cb002622ec4758d1306a623e45f38c0e8587004c0608d13058630ac447844511060e143fe44458a7a22d418885fd0b56385a165c4790bee2fec5f442c3918614f4615814789462342082c8e9116e14f461580eb8bfa17dc2d58bfb0b8a14ca060c0130182255442285fb098a17f42c982cb01d604144af892b06220c9c1ae8a5a820b338453540eb85960d4c26288450bf617f42cf89df06c2033406b896f01d613141a9880281d70b041a984c50bf621142988c330bfa16ac08d825713ee1cb4394886f01d60b0c6078101028e163c0828239048a11142a342cb908a13142fd85fd0b56287c51489eb06223872060c0130182169c1658931070a254c27a8dbd098f133449f4389905e10944d242cb89be284426284a3145d06761c58dfc8183004c0608389098e0e141a984f7098a0ba42d385fd0a62277c2cf85ab186617a41608361019a)) (q (ReplayFast.packedGroup 6 0x12245ab444b967a0f4c318844b049a2ec2225c21d049a2f2a212c307148a108c06482390a3a026414d8a01084910ee1388c35011a027421cc17d007910963ba88d906fa1092211c13708462132212c4c1167a22943ba81671731108e04e81511869103623c8d3308030fb4200440587da0fae23c840087230a6c29b8d5483e706940f9839115a90efe6798e248133147404c8113075612ec13783bf018e08a21dfc11313f60eca1d5c11319760ed40638b5e87471184719439b88c638ca1c8c5630b85078e13881e28133147404c4389844e1c3204cc09902260ed465d8315018e0f621c1c4f709ea218a1adc5dd15a90d362eb8494864f02c409e4323985a16ac06042bb864604cc712826f04d60024008801b042a0a0c15d4323879e0c541d94307880a3892177c54105af16a41d342cb834a3492161c311064d0ace0588056855b0c44163839b186e167408085cb1bea09ba070c2c701c1081e1aa87fe8357210c23741058982306a056c009003602b206fc0d30b4100f609b8c8d0271004e009803d0a3a044c27180c70566149400940c189ea381a01ec03d0a3a004a01ec03d018223a406f803d040e030401e88df007a22e4464877111aa0e1c37f40c1818200f444440c181be00f40d5810506fe0304168845108120fd41f98c7e820b06ac01e88c311da130c08241ab81be00f40d5820785a20dfc0608451099610240328423167a1a920d5c1ab007a233401e84c306a622f459e8c0e835700f428584c306a60ef4607888282b30d0c18e40df81be0302075c2250921037e29280df089610d414d803d09d603ac474889f1186203c23088e70986050e11385d881d708bc177829b01d6233444d83ab1016232423c8227151e332a075c22f01d60bbc47d88151166229447b8383044e11dc5d640eb845e0bbc0758811115e228447a8383044e11ec5d640eb85de0a6c23c80eb07062f92075c4c3100e22642338cfb17e9037e14d803d0a4a037c1bf829d08720b3c07588ed11d2227c461880f0cee236c23084c3059628e42fb858709f604042d185c50baa158c2a0830d0a5503ae29280df06fe0a7421c82cf007a03ac40588c9119a2304338889b075611e411383bd1472081c24940eb8a4a037c14e843905820a6c01e84c301d6237c471880d113a189c23c8131844e3422075c35301d60e0c1af85970b4604c41de84830d4a040416541318f8a277a075c4c3007a19bc40388b3115e0b2c23383bd0202188a06fc0df007a220a06fc03d06460a6c29e80df11da23a446188db098603aa06fc3230a7a0a6c0a184e9064614f409880df115d050e47188c11156130c1c185fd1bd6233a098c38308bd037e18884c306a60e8c1df88b2807b037c292803c815b0374056409982260b0a01ec0130a3a00f2019c033027500f6009803d0132044c27182d70772031c35282cb045212ec12183b506860c6c00582b102b202b204cc03d02860c1c04c83f1069a04c44ab83f10262131414d85a70bfa16ac496831117e2252a098c29b098a169c2c385d5026211e40d5882f044a124a0d5cdef104104c626285a70bfa16ac1f5838881330c1c14d8143098a02642d385870baa0ab409885a712da13142fb85c5035624b2156c4c50536169c2fb85c50b0e18241568951099e11f41f78505080209c40e9826d0202103217ccd2908110ab61d183bd06223814493413194ae219c4d584771bdd0266183803d02860dfc04c806502160d6c16882f9081204c425c8423055a09a21adc37f0132040423080650536131421c82c107220d6c4eb8a5710ce26ac113898886b70a6c1bf809902021184032843905820e44167893106b61a7451c435b853613142fb85c50bfa16ac2c385d506b610944a84391898a161c2fe85d50c1216ac21d839113be0e0c48e4391944e266442a8391139510ee1de84831c0a24da21cc37f196a108c204440d898a17f42d585870c120e244a8893f078238121c4c3a309060c4448f4307853600f40a18013060e0d342d38971098a17f42d583f107120fae08084c509f615bc26d840b047237121a6c01309ae352c1f8837f0596102c204829d02160b3c4e6834d030e144c21643078536131418385a70b0e182426f8970860f0dfc04c8101081a01941f58306881b10e41d543eb85a2102421187110d490c1e14d85870bfa175430485ab060e0fac24189e314ee10ec20643eb94aa269c4ea8863072310ec5fa43899272120c4a942b3845212ec152cb5f076900f6009803d0b4e0e4427a844b08a210d426285870baa0a942768bf507110a9627a84c50b4e161c2ea8479091d06ae1888b5a807b0a740d58113007a0b5c0638acb06fe17fc20782cf147208a61378cd104d506ae1c884610026114414e837f028610d42258391054a040411484b9048206ac20782cf147213d426285870bfa17542d583eb0dba2fd432f42a586fe004c27382d70bfe103c16781e3054a12ec15942a5854a38921f5c14307d60dfc0098451053a0e442258435020208a424184b9048206ac20782cf14721a941e0870a87d70dfc009829d0722112c21a814307560fac25c82410356103c1678a390d4a1c1c1de86f48453118427a84c507d6161c2fe85d50b5608a41ad8389907a0e2443c435b89060d6c41c422989ea13142c385d504522fd4276c98513720e2623b8da08453) (q (ReplayFast.packedGroup 6 0x112c23184c1172108ce1038445022609ac137838304660dec1c2892e846709c4119848310b6141c2bd860a8907004c1d1847d89920fb4642423383a608ca1c1c11300260e8c0e9838288df0dec21b88be870709c41c1445d86f60e144254233834a11c408984f3098208cc29884ab0b6e340a1c1c4fd09e613042c385df08ba18242e583b91aaa190c2ab4323898e0c8c1c1885706f636f2191c32308970dec49f4445840e01cc4b884bf1056110c6fc8892880b101443e4439888637fa212c4bf08c6177c2e084fb0ade224c195882a880b0c1c47d42078132004c4b2809912be081c04c8828840f01cc103823901320e542608613059610e2103c09900e610944b78099072a25cc26086130bee168c20281d3040e2552202c4c10bee1714202443981322242212c61312e625bc089826f03a609ac1388395098222442c3823317261824250830d088a30ea1d5c07309760eaa1cdc479088207a21cac47108c621ea039c07300260e6c43483951436297c23384f5097e128c51b439b872a01cc0098935073621cc27a84bf084a21621cdc395002601cc49a8385073510961d184a28737258c27a8467111a345c4a1439580e6004c04c89648657130423881a51ba20cac242439188e213042c385d5087e2fca191c47109822224183c1a5090907a623884c10b0e17dc60d85d50b8a12440f4840083d711d428d40738a4201cc0f1c09903c607ac4ae84f508c6130425241eb89820264535886f11d611046fc41e3943a287c42788c3140e0e441ca407380260e8c1cd8323098201cc1c281e303d612140d282bb870636320f5c323073601cc0f18385098202640098c2b19ae2e320f1c3850982044c0f584e5174e17c415d80c90b0a12ec09b813b076a057403b831703c60a5a0f5c385060e223a039c323098202640398845084a14c461985b703d60dc4521885d034a2d9c1ae824a83d702640f543df87da25ba0f5c4c1108a17f42cf895506a60d840648845129207ac1dd8101025a0f7a212c8450982204c46b88e1086e23e406083bb0b3e16ac1ef8ced19aa0574211c1010bd901ce04c896f0132224426084f50a6216dc03981a5105101ce04c83230ba201cc495439b80260e8c191839b070a108c40b84c1087e37e4486442391420c1e60e84f5060d0e6e04c890e872311c423188508647026449d832307210e560d283ed087e13346034391872a13041bc837b117e282c425843f1bf10de62608d8c80e7044c15d84bb076a01a465d83d10486090421c842300e6350419d4323813224ec26088850a1e0aec11c85a5087e36345ee84f5034a214215dc11305750c1e2608c8e83d725bc41489490646255204cc09903d6004c4ac409983d602644ae429b88c613d426083330c4902660f5882303d625040f58099060e118c2908961129a13441e28379034a0a6a1bcc1eb01320c1c2908961129a068423188d107220f1414d430783d6026428e830712c211e44a684c10c4a0c44491430783d6147404c83068037006c3c943079216208c113894d12c211e444581a505be15ac4a042df87da118c30485bd0abe06c45b381f509b60e9a04cc525013107ae29281ea853711e4220850305be2b520f5c09900260c1c0f581ab0a3a253c14d892506f213143e888ee86f31f844b1429b93fa29cc51f88f306aa0eec2628c0e83d7004c18381ab0a3a026414d837903d60e6a103c3bd04d209bc1388101067a127c1d241eb83d6081c23e8826840f07ac260822708fa161c2fb86090b4624a444781a5180a074c4a38c2d1c42141a0f5c4c103d6212443e820710bd07ae4968971098217dc2d1831117e207ac507439b8026147404c830706f206ac14d8957098210941cd844a884b13042c38609026211e451983c109c50de60d584c10536120c212846f098211f44ce84d106aa161c4c3833d0b621824080827107ba3564281826b04da0de44db8475096a12e417a8d651305120e4c689a11356081c4de430780260e8c183447d8982161c2fb86090b4617141de83ed08f214242fc850288bf0e1c06985311402166c6c94333861a089c26084fb0ac607d403585df0b822d9c1608332860f11f400980990a3a0a6c18381010906123c0098daf0a3a0a6c2658a3d08be234a265c4d1185a16ac30785fd0a06131423c88ee891f004c6d7851d0536294451888dd08f2134426285f2890728fc5298c2d0b5617f426288f288fb0c1c080851d01320a6c24784cb0a3a0a6c241839b09be11f440f44df87361304225c8570896218a241c4c10a3a0a6c26f83bd0b0e17dc30485a3185a120c1d2849f0a0611e450544df8a3a130414d85870c12137c271c93f09a2140c23c895289bf130414d85df029e170411383c1167a28cc0d2847903ea2d9c31284db80d60b04186833289971304212846f0bee168c6168483131d11be29b846e891f0c1c080851d0132130414d85f70b46255c616894a88fb134461685ab0c1e140c23c882688df266c33d89a688bf13146d7858909a2250a225c4d10b110e6e1de8c88872313444434233834a08ca183c0130746004c1c8851d01320c1c4468a450846032411c844a8723004c1cd839101320c1c5228423019208e428e844b8536280221dc3bd07821ea2212c3bd0b290e461838a45048610ec28e809909820e442128a4508960e441e9809d013e) (ReplayFast.packedGroup 6 0x3c4319445d8d061c64350863506fa111422e8746888b1a8422286a488fb11ac2dd4369809201145a98bc706d22ee2238c4b50966044c6178cba88df191c65d86be8283050412f4103820630b212fc23b04bd117659f85e70b3234fc383444b8836339221cc6a10896026c04b83d90e2a10e4381800f000618cc06e839901a62d02156c6a1055a0f041de870a88971d1c1e08714888b1a641e086b4887713e411d84ae88730a4438183710e55109603d8338831b00ac0c6440d898636ea202c0371915037e37e823b01bd100606a8c5687f3118423589fe87ef2cd456180f116a108b61028203045a0792016c02d00a906660488093051a06621f6c17502790f9613a877682a332bc0a8815702710f7e1fa81a70815065e0cb81e4879702346b643ab9706070455f43a38042043c5424395878217821c8c38f13cd07be0ea81ee870708ec1c1438983a6181a19ec06906790e0e13a825e815b0444056437987b20eca19ec2b100410cce1998b2d153203d458e433386662a8407d8b46866703bc0788aa886571314689410d821a0ec20d8c1b1121d0c8e23981f48327067c0c941bf837e2aac6a88b6a860f067c62142df932e09d44bc41e9811a022c14541bf837e07a2165c4c9159108ce5028232857709d461d854304c106fe0e581bf15610ab6398871f07761c6214dcac5038b2e840e28b8884fb01ec19b4251898a2e92119ca07078a2842103c43b0f620f143d541f38f6a07c61dd87ae83d32df46a88aba83b300dc06e41b184ea24020d5c0d30b6501ce0398b7d03922aea0d2c23b11fd031e0388138815b0d641d84073838e0744558404f82b60a3201ec22b0bb1006e13d8c6c8023030400d8011074600f4027837507161d7a027c84b07021d7201ec04f007a0fb450583810f4900f601e892e809f0dd41c5877e807b13341c08769034a35c200dc3a300220264103836f003625bc1f68613098225540d5823912e601cc4a4401b8026044c00d8229097632ec1f3803c8037004c063816f07d1004600985270022006c027823907460b2c0568810809f013c00840e1841e0a32056c4c108e202b200dc01b0746004426082bb009e1304056c307111d013e27a837880370044089809904d609c413781d3003601ac1d184c1015a013c07084f31bda0e2440840e189821012027c43f09ea013c1c8885f099a325a056c43f098202b466089bc815b10fc02788a503e620da008c011040e004c29380ac807b090c089803c815b0e5411c84bb015a184c07083df035713044aa81e3181607644b940e1848612ec00981131976094401e83e5177d02b600980ad112224ec42280e1048a091c0d280d30ec503861ca84c10ad102b61e58cba8037006c712813b00120372008c099002206ac1038613036202b407081e30c2613040f482ad046507a6501807313dd02b608980ad1c4906c630984c1141a28b40d88073142d06c65148a2d141a1344089826b04de09c40e9840c8023026410380108267042c06340118022030629380128023184c1ca84c10182290c4dd8a7b00e62964423887b072a004c089826b1c4a09bc13881df03a600440b7813900d609f40f840c18182184c1ca81b106460a6c0f1847903d2134409941e990ba07a44cf429b872a26a44328a35044e134423c88e1034a0b7c282827104d2074c664840083d30a6c67c83fd03d10c8e0608013022609ac137827103a6085400883cd16aa0c342ab85cb0c1a334c0ecc4d1129106c61ca8a0d10a6265c26882270362285c1e281a1067903065238a2d06a221fc4df8613072a130411381b114ba03042c3859f0b5615f41b080c903b204041d48333034a23f20d8c013022609ac13781d3042a00441e6816f16aa04e4186806b0c5e155a099c3c50266140c0808609036209ba099c4d1078a0d546718502802304cc00981131c4a30c400880a3062a0f245aa4233945238244ff40e1946a03844f942078a46004a0ecc26b03b204da0f1c3531c31026628f801280e70f141954013840e078c0098073013229846e98a1a840f078c009807314be13d44348467013229844728d17146d01ce00981e312c6004c0f18207046601cc191846710490c8e25f8b9112cd08ce6e98a0883c708cc0f142cb898217c42b78245034a209a119c233040e0b2c1c289388597081c1198073104e0e0c4b8423387ee0eac1038463046608e419182cb08ba123a165c46309ea130416543f780e6081c23184f5098202642378885172210921d5c3ab04650e9671683fe86f70fdc1fc433d88f2089c16f850286570d542fe8db50b5609c42c083a484670cf4119832b10da0694238820700e638bc536432b84660cf403982070656118c23e432b88c613d42608a2110e214c461985b706550cf611988e90466203c19e837b099210e21bdc23300e623b219ec233013223aa119c20704661214225837b092211141de885b099213dc260847106791246103844b090a08cc22283bd08ba132423184f709820cf60d2833d0a6217f41388c330b5609ac1228101095a0e921c1c4c10705112e22584850466081c00984f70922216c1d18d16892313042388306891f13dc68b881e8363074c0d8840088730fb42318438890b081c242809908dd1216225888e89071324302444b88c6081c2608b9108890e0e2388b908467081c222823312a6))))) (q (q (q (ReplayFast.packedGroup 6 0xa9e1be82a701a2033c465437d8f4e1d6406a877286f308ac4df435b8476068c1ad437387160e42106c4d11be107be23083ea825f119c0f7401187f6004208ec5190419011e1a28c728033047402340058032001208bc12f022d060e02d818282ab0554629418d808606321adc46306b50dae279839a826311b40984199898636fa002c00503310da60ab8cde86630b4419843659b520c82151c4c305450d86236853086bf03541b2412781aa049a1a6c47908f629d21a5ca7908ee29ea19cc317059e0ce20fac06d180207d219fc0b502f90cd62618cb2866712fc631432f83460ab626285df09f617042b782ad07fd0c2e262845e85c311e469a425986e2096215cc0cf01a61f5a078c42101e1053615c82e0823f047c0a680d101aa1dba0a6c7a3019e231a017c139005e04da08bc0bd029a045a176c02b00a90b9e2628c1085af11a407242a381a232ca14dc2ed05360e2c1c78a0685370bb451d82ed070e283214ccb4f05462cca142c2850f761e9c1b887ac851f0fdc1478b1b01fe2a72147c0f901e62a52142c2850b1e1e82142c3851751096e3cc879b070a1e720f6c1ed0ac2091212cc351058e0d7a118c15b07b107e605781f9046108de1978cf684030a14290828e83cb09ac0f241b18422121a0cac19503c9061611b857f0935037606e8786824706c44b940e3932e1f7406a88a2817302e4071411f8eae1fa406987cc80e701cc14d40dd87ca1de204bc3d701ba028a031c2750531005606a8a00801b111c00a8185012e047c00a800d012a006417080630665047e3a086ed0e5e01a4032811f07661c7208fc06906222f7c1dd871681bf0c4423282d705b9018e034806305a20cd204bc0150e821c140c283b909ea1cbc26180970e2e0dc42f040dd812a0244034806506f100562928201030a0244043817d00c60194002801501ba04d430d806901be047c12c833f04760d2c362830b0d91047e06f8091010e05f4002801501ba018c03281350c36047c173834d047619e431c81650246096c590434d8cd21b0c35e8dd90c3d047e0318065026a13e45408a7d1506047c31f40df8cda1b5431086d101be1ae212cc06300ca001400a80dd026a186c19f82470ada159c2a9857d0696096431686c50df2037c387434b8c2a192432280df0c7d0966034816502462f44595829708aa0964364433f80c6019409a80690cf218e433e830b82ca048c22a8b2a85cf199c048808702fa018c0328005002a037409a861b1401080600c80050a3a06620c2c5230d65025e2308740802f11b4673400d802e1acc0068525049900360068091012a021c04981850a4a10d40498087046a025a0dbc06300ce080200bc6b30a3a0b9c19f834d0d52024c04a848d002e06dc1a5830a869b025404984891b150d2e20c834a85cf0b9c19fc087000a05fa173c33f069a0b9a1a5c093012a122c0498017036e01a455a806706962ae420a873c869b0d3420c84410e690d360498017036e2ada1a5caaf08ae2ae219fc33f066610d426b80950126346c2184341812a02441ec433f8a3a0cce220873885cf024c00b81b515660014173430b959a105c55942e7838606bc556429187e20a4211fc203040a35bc63d40e58886039208ac11503ba0dca08ac021022a2a12065c23f0196091a16cc1871aea0c2a0d0c8f10342204a165c0390a8a0b62156c4ab04890a9e3f680d30f9d081e3b5875101aa1e7a0f9c20703e61ef2131c23b03aa098a14cc4f918210a4605d843284e7077413740e58346039211ec4f70a61086e1a68402842708f4123420d869631d2104c4f508c208242e583a70532126429b42098c1a177c24b850480a7002c02941c5833e068447841859a32028a0c1c05f00ba2b7a05dc18f042606d2028c0bb00a105e6628802b011a05fa059c0b30419052601480dc82830d0415b82e6827f084463b8c12820f0ac42f440f1843606ea072c0e5093a0e92072cbdb09c102e605c8761070a1d72071c85310de0e1c3b140b9871e0e2c42740b780720cf2054c37117de0e345bf4097809601cc0e2408983b6004a024c2ab004a14ba023c0b9027e041a020c1410af900fe34c803f07721a9435086630c3a1abc5fc85e70b3234fc34a403f807e148430e86a10d120104044809702fa18740248043001e000c05b80410112025c0be8047007e1874054804500862d1454d81c904aa13bc5a440b786da2a9c07880dd1651011e0248047008a2d0c1b68b6281531484350837d012e02240228043001e000c0be80dd06650106020861c813709cc14a40418d42025c044804506fa01041b48aa316ba03d45b482a702f901063528398807f00fc02084dd0731010634c86a1008219fc34183c10d4901062228438807f2e3c04d809707b21a840248047008a11742798185097e13241488cb10bca2fec02083c10a0e2a8c5ec8b9516ba2c7c104836b089602dc0a480f101c6060c01f4041830a11741488cb10bce16642648b8f0136025c1ec8089008a010c33a8041055a1bc4314833301a605e4597836102360d3c237404181520124023804500862f645ca8b5d15a62d04165848308960cfc02080b7029203c42c58c2101c90a4614881858d421174242818507820dc43528702830b121435086f1070e0612242c45d171e026c04b83d90d321a84024804507821a945518b5d163e) (ReplayFast.packedGroup 6 0x1940ba84b3096a12c4698801f007205c41f9840f09ce305416882cf004207740c7845306f608040ce8123049e0eaa021cc5b051100e600f800319b210e405e806500f60e041678339084a00e46ce82888073000c66c8439017a131c00fc4b11a62000c66c8439017a03640d383a4801706744b740038006007c00e800b0749000e03d833700060dfc14e8043068602840b7851f02ea0b941468038808705cc0b780e707ce02b40218381047d000e0ba807b053a351413e8189032e0c841bf81a907be12340018111015a043409d8515067e05f405f81e51a55065e1678be0831309f40d483ed053a065c0ba8d4503120c820d4c17507fe0c9a0cbc17507020c9a0c4c1751a8a054c056417582ea0ffc0b882a919b210e405e807b06e505d60c4807b07be0fb42468175000e08b420883a3054207620c4c06904f905d61f6848d02ea336405e843882eb05d41548d2a82eb05b403d83ed091a05d40d483df0a42065c050827d0642000c0888188832f065c15083a280230774008428f898a13e4235837d056a13ec2b8815d05ad010602080c918ae15942b385710afa0a3c303404180f6336409d815d0081128e23684a28333130c0cc42d78ade0b5a260c15d05290fa626284f507d212ac50043e389a211e41f1449f893e1f4a106c3c11aae0832242c4c10909037e1aa80de89970e7c1e941c58906204a0d0c1a1038a21d20d0c1a30341056e0ad83f68993135c27840eb88da03aa263c1dd06fe0e920d5c167035512fe23083e8897b1314682412f844a04ba183c01719b6300a097c19f025e158418344078456089441843818352069c010421d843a101a17ec2fd1a3d0a961528381147d12be26284f908c211e41048d050bee18242b8850907420e0a252c4570925128e0cf838c893f035449d449b898a2dc2152c38105491246112822b0eb50b960508c7682ef31540bb82e485c70cfc04e8c6880a70b94171808f00a5123e1a183d68407080c01f8204891b0f7c01081a907e510c6230845c866313dc21840df8776037a0a0cd9706620b440a0833a891713dc1dd8302890f11b467d80ea890b130c26288c48907214c06a87c68903350c18f446389a20f14191439589e60e5221bc8eb086e232a1a3c1dd068d0416082888e80ef01dc6b141d980f633640ec8138887f043c13744239b620a220ecc0bd03b10dce0ec833a8667007c6b9425b89ba0dcc12d42d798ae108c12f40e5887e0b5c199846301c90cce16b846309ea0cca16bc2d7111d11fe2798530860711ac2f042fd86060bf21fac35107e90cce60e833288e711ac24a441d889a10721d5c3ab16e90eb61d6827c887708ac21d446f92fe25e41b8897c88bf10f4533444793ee37244f5443b844a20d2204cdc913ed101e3fd87ed06e21fca0a1c46d02850fee2308a7086ef118423b83e8821b0f4408642a386ee0a8a191c4f30be50ac623c8a2c854b31ac5294189854a0ec205bc06d0645019e2ed8494807305c46958be104fa06240338039056202dc1d180ad1b59079604681e4873711842c3437587f6103a0cec19d09ba0dd20cec39b0f06223c0ce89388737111c230839a87ff101c5f0432782e200fc06c402780ae009c69c832685731d2c15c878a874b2f8419e827c873713d45924385874a0e6c3e54163870a1edc0b189ac87eb131421d40439a3a010a1f9c3ff07db0fcc204429b80ba0a6a1f4c4f51a1501260308048871b13e4575411594fe04521c2c7d90eaa059c3fb421d843a0e143f2414d89660532141c28305020fd20bac17507da02f409c4191897612d40c8838c870336bc1c04141828236420bbc17707d11026167840885fb0bf40bc8d48843b1fbc3f3415782ae087222ec0d506690e061c08a48828f022c0a3445585822dfa225cb4f01ea2b020fac47303e91116240847f0145110e2798c46887301ec09c437b89b20dec25e4177811e027c0bb4325960a2eec1928bb288630eec61e4421990e07fa0a6c4b7097605321cdc3a50e990a8e1a882a28007000c1cd42f980060be21b4c00306d10dee001837a816f000c05b41158006045220cc0031951025e00180968747000c1d1433d80060cf200dc003003510560018a388807000c54243ff800632da1fdc0031a510fde0018cde87eb000c67442f180060bc21f5c0031949028e00180a28043000c01043e582ca2db21d2c0d501a21d9a1b7c165052b11ac31b428f852a074c10f8d2a81b301ec10140b588d20942022c4f5111e13d44e484a7139e0d8c3ca404380062d3465d81dd073500fe05a8bea800700fc2918002801f11946884003807e000c31d83a502ea094c6a6400384a61abc30e811b008a010c007800301b2198c147836f1b361a521d2c03f1a9e148c12a41c19702070455e4247873e0c620b8c07b0409031e0b880c6806700dc01941998332091c25384ad1b0d061e1fa818708150e2e59e838b11b50a6e02d806115c9082623c8208850b0a6c142439b86b20d5c010439989e613e44c0438b91da0f1446843819c02298a1bac38107161e141ba877e87170ddc1c5894887031df4497838112750e461438bae869b08bc5cd434b869a0d2a1c7c05f00b62bda1c6c4b5097210b21c3c469065d0df623585f6829b0534219404182020102197c441065d0a5e2268d5a8083010414b421d843a0a2a17cc3df05f1)) (q (ReplayFast.packedGroup 6 0x13fc104864b0e4e059461f812880b30ebc01b8523008e1c9c1e08712808f0c5c030805f08c2116c6a985c504e2045403c84f306760b5424285f6806f1cfc13486db003a193c030805f09ea118401b85fd0bee154c2e2812908b61cb428f8748806f1314340401d8d6209a4291801d0026147400e80590d0e0074023805f0cae017403b84d1057600da03bc6d3003a195c13a80f4808f147400e804700ee02d432e83c10cb502d600e851d008e01dc05a818907821b0205ac01d0a3a011c03b805d00be09842ba85cb029e15e427980b501c103d602e805f04c215d40a7805b0349038602d805f034a1b6205ac06100be119c03dc459093213ea03bc05d00b6017c36f866100ee1b32023c51d003a0b3c03d83c1008d01ee33086cd00ba017c0c9868480ef04ac130405980b6017c36f86610d9a09cc342404780ba016c02f86d70e6623fc32e812b198900de0c9866a803b147405a807b003a0a6c02d806100be2be401b8047160e07a41b4404780c2007402d807b01c22c5c02c8037008e01dc58940e180f6016c030801d006e0a6c0ab8b07016a01640aa8add008e2c4c167836d06ce2c2c5888279161203d40708d5d054903d602d806100be320457c40e180b6018402f8af90852107c5788b1507fa2bbc0f081c7160502d602c803700f6007414d806100b6017c57c80a1013e046200ec03700b20074050809f0a3a0d1414580e101e90076023803700b201ec05a80f50a3a060c08b805b00be055c57a81511a56316c00e415180be016c0c1815515b62bf41ea838f06da0b3a00ec289003a02f46348cd90631045e04e842281eb00dc28e828700b601ec02f8aff008e147457e803700b201dc57a40b5806e016410b851d016a32bc070c27d008e147401b805900f6017402d8ae715d201dc57040b5806e01646ce40778a020b3c39983bb0e41011e02c851d07a500de02c807b016a147419b8047091e00da023c337013e042c1b2813a806f01ec02c80b50a3a0cdc02e805b00be00dc56f8ae7087204ec0ed8047184a2ba4571828d18de2b8456c850106da1c6a01bc0b50a3a00dc13280e11a5500de1a3810f00f602d45f083a500ee00dc0b740b58a3a03d405a805900f6045c0a8807b00b6017c57d415184ca04d46a2831c822f01ec02c80f502b20f5402d80b515ae0c741a28d45059a04d408b82670902135c35381bd050607cc11980d30715045e02d805f15fe2bf42808af481eb01ec030805b161d02d602c807b00c2016c02f80b515f20a6c132810b160e03d428e805b00c2017c57c8c7307ae2c5c5898501055103d603d829b00b2043c085808f0a3a018402d829b022e2bb407483d315ba2c4c0f980f50bc62a4a05ac0591b520c7a02cc07b016a044c09c8d4500b2044c14d829d00b2330c089829b1b5217a40a8429d822604e428e831502a605460898139198602b41d88c6709760814178826a816b054428e8003090a0a740a880030542017402f87370d8e02d444742a180c2017c626429d80c2017c39d8bd30e89054628e807b00ba016c02f82b9053a2b7c0a88ae105420b0a14ec2b9053a017402f86e90e6623fc499846b09e633142618600859f1b4c38d82750d8101ee28e807a859b2cc402e80610e421bbc38484c30a82168c2fb84650e890ab635b8b390cd50aa639982a90ddd01ee03d82ac85871bbc13a86ba8573017402f86cf0d6e11ac128866a855b0ab4377846b0e8a2a9434242ad8d26095435542a980ba018402d87210e3632ac64a8c2c853b0a7408982a180ba018402d805f195616342b882a10d8e1b6466287448543018402d8cab0b1a17142b8846b00ba017c12a84591a1e1b3214ec05d00c2017c36786ef0dd6116c5bc85cf0dce15e40898cc50d750a0e5798b1908362c3213ecd9d1b5a0a2213dc05b00be06942368c0084e72ce4095c575029e0692068c05d00b63284068812a84d31494358425b8a9e166c66a869a84ab018402d805f195632fc22d402180421054139423f87f60fe40018610845b10f422087be844b006c13540b7844a02da068c0d10ec90836115878c84170a0c1344207952e2b02088c1110f15080e1158472840313d41cd41e5898a0b9c1c684fb043e066c2bc838903fd05be101813c81e303c40b741d985fa0a5a0d6c465058506a612d8446834b11b46514045808a067448d4045808a1dea0d0c4c506c2067c6be4045808a148c48b81a10616244a0d0c4611231003e1f7800e8333125c2b94197859a347a0c4c895034a06220cac363094e37620c7c0d3126506264bd893306c61e220c3c2b90f9105f623c820c80c708ac031411f81aa0662062c0c5023e0b6c103417586e2130c1ca410d83b609ec13640d980f6043406c414b88d2068c19784a7029503960ba80e5080e08bc12a8b9a82eb08bc21d81ad0342093c5b74105855a04120b9c19d087505c63b6843682df061c64141118f4205943a7410d8276074c64940e7885a10bc1a48c72818b0e143c787df019e229a05fc275095d010e23b800a80730fbc1bb401f833a0d2a001c00319b210e405e801f18ce036200fc01f0006336421c80bd00ca01ec01c8381059e0ce42128d4304ce367406240398006336421c80bd00ca05d40b8803906fe106420782cf00420774021403982e2082c0018439003e044c1d68194803f000c66c8439017a) (q (ReplayFast.packedGroup 6 0xcc193832f0a2a14442868a7f04da09ac0e981db097608e425c80a3067601c41868db9020e04ec148840f019201dc0cd824907de1862019c113063202b406c8069096e0af4019400f88ee13d4563800e842b000c152403380420e04019840e829b044c25d826f04d608540098c2905ea147c19b8489052e053218cc113067d09e613482a906320a82097c27904ca04bc005434986d60952036c21700da0a921a3c22101aa07aa1a2c34306390bce143819f04fd03be5a780ef16c90ba617881a300f100ee174803a808b0bcc02242f785ee0112026c04d00890bae1758044863b0e7c18e40d98762036219fc3b301b10cee1da80d886730edc06c4317862e036219bc3c901b10cd61e680d8865f0f4406c4327879e0362089c11301b10c861ab80d8863f0d6406c43198986118a10dc46904350bbe1f784cf09e6003c18883530b920bbc2df85c6862b000c17841ef83de336c669430b8656177a183c23b04650bf6608829c833b090c21f4159833a0562092c19d02490bc60ce896482570674095405f833a017a0e2c19d03890b860ce849e85bf067424142db833a117a16bc19d08dd0b560ce84088563067415842d1833a0e62167c19d06f10a9e0ce82a681c7067407142cd833a0b7a0f1c19d03c50b260ce8612858b067471342c3833a193215fc19d14190aee0ce8948857306744be42b7833a235a157c19d12e90ab60ce89b2855306744f542a5833a24aa150c19d13dd0a760ce898a853706744fb428d833a1fea145c19d11450a260ce8896850f06744654283833a243a13fc19d10a509f60ce886e84f7067441a4279833a21fa139c19d12bd09a60ce8a0284cb06744c04261833a291a12dc19d14dd095e0ce897284ab0674516423f833a25da119c19d120108a60ce8978844706743654221833a23f210bc19d105107ce0ce87dc83db06743ea41eb833a20120f4c19d10b907860ce87ce835706743e941a5833a1fb20cac19d07f1064e0ce823e831306744b7847912e5060e0ce887b08f221fa056c0ad01b105b61de89328137088404d416b889201120b0c2c5008905664bc8cff119500f6262803c82af148411a414b97822d841d08bba80b3310c62b819b00b1038627a814a81b3036429289091112055c4a680e10f0224c40d5893e82af148c06c4155833e088c262830682a305b46d1414b88c20212095c22f0876093c580412986ba33fa092c2b11451048e0ce8122823711041ad4115833e126a06fc3ef022901e60ce88908087147c0214067833a24ea021c19d09aa224426a895f0256135426c896b024a0cac021812900ce25242fd835108ba1f4c03c89010bee04541f7896e80f313542fd8949096a095c23889550776037c127843b045e01e428b8b9e81bf095c26a85fb129212d413f807880cf04a409584d5024a052c09480430256135426c896b024a0cac03380df08ee24ac02e890081bf046c0f384d509b225ac25980df0a1a0ebc186843d13fe11ac52182950606340466580a9032a0f0c2c9822b059205ac65540df89aa27fc26a84fd1486122c07040678086135426c896b024a12d423883f901be290c52c843d0776316403381010456309c4dd40df88ee0fbc4a4895501be24aa094c4d50251010e26a8043025313d44b7404389aa13644b5832b025218442c38829008617540684129825604a409284d50006052e4a4896f0fa60d44218412b89aa24ea094c12909aa2592094c4d509b2052c4b5412589aa0a1208cce231735045e2358c3c822b134c1fa4045808a220201cc4c5007103d625d8228810b28042568334803b00740424001803a0002075c01d0a59017623584c500b902de0cf80b681c3255c28e80d9833a2552068c43d01d5033e15b82bf086502d60ce878480f7102c1ba845280f313dc26285fd0b5630b4080826b120101de0ce896a80c313e41c3405f900211e4402405d871a12f459185d5039a124a02dc1eb0925016606480d8808f130c27d40379a0e333a00ec19d003a09a4345401d806e011c32a8047003a00dc02e805b0c2e058406781250aa6160c5b64047808e067c33240478cca1314113805b00be07b4253827a803b007431e403780ba0184023854d0b46016401b869e808f0074023863c80b315041d483550de5011e0688696806f011c01b80590d0900de023807904d21b7c03b80370e6604a42a787090b36035466a871a806f148c01b40798a3e1a8c03b82690d161a5c09480d504b501de00e80470ca2016628e8036808f011c02c806100be116c2e7857900ee09a4156407780c2017c22d85cf0af20174662868680b309a4023801d00ba016c02f864b0d8e1b6466285770aa61c044474047806e0074023805900ee01e4291872680f3018402f845b0b9a164c648869280ef13cc03c846104aa01dc32040798c961bac09482af192101de030805f025215442aa85cb00f5016602382690db20954367404789e609a4030805f008e1b64230845b0b9633343354047806e00742918047096e0d5c03b87270e260f04268805880ef018402f845b0b8a1184279820917a617dc13884c3022a34c437d404780ee011c1dc80370a46007402cc06100be01e4170845a808f00dc00e8523075e016403b804700f3192c3938165025215542dc83e080ef017c24b849d0d5611e425f4059803a00dc291806100b2) (ReplayFast.packedGroup 6 0x1644021802f0c0e074c02d816502d2057c1618a011886026c173801701ae033400c819b0302087c16f85470a9615240fe80eb0aba007403581b3062632aa02dc195003613e419582b5005f01cc0088079003613e4195819507b614c4619802f052a100410e4043832a006c27c8079002201cc19583db09f615542fb857104be00bc14a8127043900be138801b032a13e400883db065617f42da85df0a6a010c0b28293005e016a039c01b0656004427c83db00ea0ee408b815d032a17f42da83dd00f217dc2b885df0a6a164403981370202097c1288293027a124c035800b08ae32aa03ac195003601e411d84f90656177c2c880751402032403b8101067e0c34655806b027501de00d84f9065606542988c3300f2310c0cd85f70ae2177c29a804304be094413881d30a3611d4098849304fe087c0ff4075832a004400d807904760f6c27c832b0bee15c42988c330bbe14d42c880431402310c064819b00ea040412f825104e2074c28d84750262124c10f829303fe02e414a407589f20cfc1868cab08fa01ac09484c10269007e03c801b0656065400883db09fa002c03a801f061213e411d8a010192241419585df0a6a164414a836f02ba069403b827f026e04f40f2810100d60a4c12884a5195501de27c832b0a6230cc62181e705e5007e27c85f70ae214c42cd85df0b22007c5e78161052a0c0c206835f08fa0cb45bf8cf9028a029c1dc80d7061a0c3c1e3834f0b5a0ce429d810104c601ba03ac4f906560a740b58bfc80c3107400580df00ed0046008852704e500f603c800b02360bc2008c51f00360654445838d0336004421a803d05e2356c16d403d9116018400d40119116065400d838d09f20ab4005838703362b4429a84f905e208ac008803d052e01d200dc07b003608ca01cc4f50015006e290801b010a08bc1278a89032a2a1c2ef853501ca004403e8039025501f603e80811a4e020c046841d037606fa042c52102e501ee0ca800b09ea01ec11f8289098a1484157851f1a02177c2cf8535070e08ac10182f1002210f403b82291a3e0ae416b845480ff0b5c042407b832a002c27a800f0a3e09cc03c84c50bfa167c170806719aa0aea03ac47700ed01ce064817100260b5c67f846d08d611a405c83150351013e033804f00e31184005404f8592003c26185f70b8a161c304807903560354500804f001501b620e807680d306841a38254809f12ac11c84a103de095a01fc3b9067d00e603681aa80672c145b08121166500be14683b9043a0f72010c1ed01aa08a200fc161004100460b58494800b006c12b8011000a002c0c984f7098617dc5fd83e30575001600d8255001e09fc008800500ee11ec06885d317f635641e282be800b00140b5800f04fe006c00884f70656049424340058026149c482800f04fe11b400d801109ee001407281971a3e0b4c20a8155050d00460898010800b030400240118036004403480870122024c04a80050632149c04b4011801e004425b84b909620efa008c0130072003c008831906760f9c25d813904d609bc614815b015e02ac08e800f05ea149c07285270036003c0a6801f02e607045b94011802600e4293801b001e004406c813307ce04e4017803f04de00cc20a808d062e01fa01fcb3718620c5c1fb84028023004c01c800f09760c841378c291c4a0c6c0ef801118620fac1788139046e103a01cc5270036027c19b80f501b1004e007801280370264007c00b00f2003c00d82f080432f3c4ef401b89ea0e1a007c00f03260084001800b0036062403c82790622131427a823d0bfa17dc61985ab0b8a0e9c60484a90956074c5ff82450202066c1368559084100ce027826c8043003c00d80050016064c0898033077214a419a833707ce00bc09c80710146076c0ce826f04da008425d84b5023a083c10c833b061a033c03b801f049e38541678ba28037003c2938039022600cc1a0801b06860cec25d8321063e09ac1c08021053e01d4102401b8066149c089810d018e0d0405182250036054c0a884bb0972090c120826d005e07ec19d833d081d00e601c800f0826007c2938079098a002c0018193054a095c18882ef02da385201cc00f00ee149c001800b0072347c160803f053609a40d4817d054100fe0f18311035a16342d182dd058a096c12a80a904c100e6293825306120e745df400f8a42093c007815700f2002c01f808f013e0b940ff820503a601d4039803900ed01ce00184d91a8e111414b8c71052100fe0078073007e0812039c107042a003c0448003063a055c03880a30216052a01fc00f020e0854044842103ba000c18e815700f2002c0c9821f03f200fc039827104d6028408784b109b201ea039c4c509ea01cc17e40a18006146c0b781b11a8e0a5c202403f83f200fc13381388113147c0468089050207fc1058211096a146a007c1070006002c00780a10231003e083800b0006003c0478119863a093c152807386222eea007c1a7020e000c0058079032601cc00782a480e7136411a824f036a04640ec844d00e5046629f811882af021c0498157036d085610a82c10a3e01e4262800b0006064c12482a905aa277a124c4f5062211f210ac5210016085418884f50326092403583290b220c2a007c00f00ed092610a8003068a093c192410780f2002c00181930226)))) (q (q (ReplayFast.packedGroup 5 0xbec21780f10855002e00581f10f79002e1e2800a801f25144ad83c112d9002e1de87aa800b132c5e04003813a3102000c0790002000c0078013000a00842908010800b0004290804f0072002c00984c500e209f466380048017019c00584f5000601c408a80d50355004e2938000801f000c03882a719fd0016001827f038a33540f44003800214840018013000a003c00b82288007004c002800f05a201c41c682e90006005400bc0d301690056092805d0551004e00080050a4e003c008c07119fe0564168807e800b000400285270025001609780010a4e08cc03884a304fe09f40ba81e880030014038800b09ea000414381e100360ada000c01700160044000800509ea07cc14580e3098601c427d856f0342100413d804f055d000603880050022006403c84c3001613d427d85790ade0804304801d002a11e4000401588020992000c4c309ea13ec2b780d50496177c2e58555003e09d413b8223002a047c065821307d212ac01283a70556012400085490aba075c2508ca102120c8a00fc4c30886128400a401d801607ac0f6805f04ea0e0c05f82090a120404186803e8033002c27a8005009e006423c818300d2088200cc0110986002c02782010baa01c40b984928023004400584f5000a095448282a905620064027827f06920bc41958143086a05040b540118016004448284f504aa0ac400c804f04fe089c00281a506560bcc0fa4019920a01c411482cd0456066403140118016004400c8071000a07b427a82b900370a8c05a40198036002c12b8479009e01c410b84f50031006e008800b00e2001427a82af03e6013c13d80470ac602dc145401180e2001412b84c308fe30cc00881f308020a2a008c07100c5001600280108033089c01b401180f20c1c11980110246006400d8185042d006e262827b04ba002a00cc2830022048c1198079051e0104152401180f2004411984f9098a01c42fb84fb0ae215bc00c801b00b209ea00dc233094601e200cc079098a01c411984f90bbe053c0058019042e07540cf8bec80330044001803c802f019c00b80b501a6038400540178a3e0a12008c521054a005c008801b00f208ec0ca83db09f20cac2fb85a31402032400c82bf185a122c0818331020204b410e4019803613e419581950a6230cc03c8c430336005c00f85df0b96164400581ad06220b041638b5b00da0bc200bc01b00f2007c0ca84f900220cac2fb85310b3630cc00b89051886066c483825906e22dfc17882c100c1005e00d819509f2004419584fb0b0a01cc00b83e50349005e039801b00f208ec27c832b032a004427d85850bee15c42988c330bbe) (ReplayFast.packedGroup 4 0x4c00a805315810056009800b177e0bdc6258bb280270004009800b177e3064264802715820bdc0228bb3176a109c5c282cb040d004e000801700162efc003876500262d9400a8c19099210d4291816303462ddc1768ac105ee011410d8bb5084e388a00ac01700262d940058bbf000e1d9400a80db02222ccc5e78752803301141758ac1005a2eca00ac0170016001c0bb8bb501b603145994013802e0004291817a801700741cb4009800e006a002c00700160012003c00700322b02003c00916ca001c5df80f701fa2d3c0288b32800f000400380090602147400980ef166600a40a48da901b605fc05e808f188a051c00a80ac8027005c003855b00122d9402880c3166604d4019801302ce061a003c0010012007c1c98d3900aa015c5998007011603a407740098002005c05885eb0b5e0acc60b817f16662d3c5bb800901e62efc1c9830507962f0c0da81c31709006600b804b004a2d9400c83cb05c600845cd4019803203b414c4025809603ec2258c5f166500860258e23039631445bb40198002007c1c98d390031007e5df801f1666317c5a780f701f22b042f58b64803f03f407f80f316ca2b042d78b4e803b148c000401b802e12441a64019809a2b0200bc52500010056123814a8027063c44540118002135c60c83f11aba)) (q (ReplayFast.packedGroup 3 0x4fc62d82e5178a0f6420b800f1781000e000800b000e1d9400a8013000600240f3800508a200340d18b77031606bc0158023006200d45608b050066029403785390075003600b80070f8208343df8b9b08f604fc5e24005803a000c0028bc3002609bc0de8b85038e070c5cd81f716ed00165e1800d000e002c25c801b05f208b2001c001002a002c291844f000a006425d80d9000617d40c840198002135c005844f0a460054002801304d609bc00c84b70176039a00ec001002600541218523000a09ac18f801981b20cec1a182308027004c00ac51d0001004e00b800701ba0e42005c00b177e004c00c8bb48027) (q (ReplayFast.packedGroup 2 0x2b040598b84800700040058005089e30645e1800305fe2b040e881c9173631745c240038002002c2278011000605e416c40038002002c2278011066618ac5e184d7000601945c2842f039212dc0c68ac0800b000428e8005033600040058bc308a2003454884690209001600080170a4606e45c281c71736) (ReplayFast.packedGroup 1 0x2005c12640018002001c005800316ee001422784510eca068c28e800c800b2f0c00b800316ee07340e781c31736))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18763 : (runProg 6 (evenMask 217) (s18763,get4 s18763 0) p18763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h46 h56 h64 h76 h84 h90 h91 h94 h104 h106 h107 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s18763 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5052 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5749 u117 117),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2585,Z3878⟩,⟨⟨Z297,(R (R (R Z5315 u27 27) u90 90) u91 91),Z297,Z297⟩,⟨Z1594,Z6107,Z1594,Z1594⟩,Z2869,(R Z4307 u90 90)⟩,⟨⟨Z599,(R (R Z5429 u27 27) u91 91),Z599,Z599⟩,⟨Z1859,(R Z6982 u28 28),Z1859,Z1859⟩,Z3231,(R (R Z4575 u106 106) u117 117)⟩,⟨⟨(R u1 Z817 1),Z5586,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2252,Z7587,Z2252,Z2252⟩,Z3617,(R (R (R Z4805 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5214 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u56 Z1191 56),(R Z5773 u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z2646,(R Z4000 u76 76)⟩,⟨⟨(R u71 Z332 71),(R (R Z5348 u90 90) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u128 Z1642 128),Z6760,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u57 Z2941 57),(R (R Z4342 u27 27) u91 91)⟩,⟨⟨Z657,(R (R Z5456 u27 27) u91 91),Z657,Z657⟩,⟨(R Z1923 u117 117),Z7053,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u128 (R u126 Z3294 126) 128),Z4647⟩,⟨⟨(R u20 Z877 20),(R Z5624 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2310,(R Z7695 u28 28),Z2310,Z2310⟩,Z3715,(R (R Z4861 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5261,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5807 u107 107) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u56 (R u20 Z2679 20) 56),Z4079⟩,⟨⟨(R u65 Z422 65),(R (R Z5374 u90 90) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1712,(R (R (R Z6843 u28 28) u40 40) u104 104),Z1712,Z1712⟩,(R u62 (R u57 Z2970 57) 62),(R Z4387 u107 107)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5474 u27 27) u91 91) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2016 71),Z7167,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3388,(R Z4716 u117 117)⟩,⟨⟨(R u20 Z973 20),(R Z5653 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2407,(R (R (R Z7760 u28 28) u40 40) u104 104),Z2407,Z2407⟩,Z3780,(R Z4893 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5285,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1471 u30 30),Z5841,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u62 (R u56 Z2774 56) 62),Z4251⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5395 u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1813 u107 107),Z6923,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R Z3093 u28 28) u64 64),(R Z4478 u107 107)⟩,⟨⟨Z770,(R (R Z5493 u27 27) u91 91),Z770,Z770⟩,⟨(R Z2159 u46 46),(R (R (R Z7357 u28 28) u40 40) u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3531,(R Z4777 u76 76)⟩,⟨⟨Z1070,(R Z5703 u117 117),Z1070,Z1070⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z7843 u40 40) u104 104),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3837,(R Z4998 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5197 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1146 7),(R (R Z5755 u106 106) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2607 u118 118) u122 122),Z3882⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5319 u27 27) u90 90) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1602 u91 91),(R Z6495 u28 28),(R Z1602 u91 91),(R Z1602 u91 91)⟩,(R (R Z2875 u117 117) u120 120),(R (R Z4318 u27 27) u91 91)⟩,⟨⟨Z625,(R (R Z5435 u27 27) u91 91),Z625,Z625⟩,⟨(R Z1866 u104 104),Z7010,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z3235 u64 64),(R Z4587 u106 106)⟩,⟨⟨(R u65 Z843 65),(R Z5604 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2256,(R Z7595 u28 28),Z2256,Z2256⟩,Z3632,(R Z4819 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5220 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1198 56),(R (R Z5784 u106 106) u117 117),(R u56 Z1198 56),(R u56 Z1198 56)⟩,Z2658,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u7 Z339 7),(R (R Z5354 u90 90) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u128 Z1652 128),Z6789,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u57 Z2945 57),(R (R Z4352 u27 27) u91 91)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5460 u27 27) u91 91) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1948 u40 40) u46 46),Z7075,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u128 (R Z3315 u120 120) 128),Z4665⟩,⟨⟨Z909,Z5630,Z909,Z909⟩,⟨(R Z2320 u46 46),Z7716,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3738,(R (R Z4868 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5267,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1312 u28 28),Z5817,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u56 (R u20 Z2685 20) 56),(R Z4088 u107 107)⟩,⟨⟨Z440,(R (R (R Z5378 u90 90) u106 106) u117 117),Z440,Z440⟩,⟨Z1730,(R (R Z6864 u40 40) u104 104),Z1730,Z1730⟩,(R u57 Z3019 57),(R Z4408 u117 117)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5479 u27 27) u91 91) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2022 71),Z7200,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3446,Z4731⟩,⟨⟨(R u20 Z980 20),(R (R Z5668 u106 106) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2429,(R Z7765 u28 28),Z2429,Z2429⟩,Z3805,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5292,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5846,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u62 (R u56 Z2783 56) 62),(R Z4260 u90 90)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5399 u90 90) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1818,Z6931,Z1818,Z1818⟩,Z3107,Z4527⟩,⟨⟨Z778,(R (R (R Z5499 u27 27) u91 91) u117 117),Z778,Z778⟩,⟨Z2198,Z7483,Z2198,Z2198⟩,Z3566,(R (R (R Z4789 u76 76) u90 90) u106 106)⟩,⟨⟨Z1077,(R (R Z5713 u106 106) u117 117),Z1077,Z1077⟩,⟨(R (R Z2502 u104 104) u110 110),Z7849,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3860,(R Z5016 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5204 u90 90) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1165 71),(R Z5761 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2612 u118 118) u122 122),Z3886⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5325 u27 27) u90 90) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1606,(R (R (R Z6551 u28 28) u40 40) u104 104),Z1606,Z1606⟩,(R (R u56 Z2900 56) u64 64),(R (R Z4325 u27 27) u91 91)⟩,⟨⟨Z632,(R (R Z5443 u27 27) u91 91),Z632,Z632⟩,⟨Z1879,Z7023,Z1879,Z1879⟩,(R u128 Z3245 128),(R (R Z4606 u107 107) u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5610 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2262,Z7616,Z2262,Z2262⟩,Z3675,(R (R Z4840 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5241,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5790 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2664,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u71 Z365 71),(R Z5361 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1692 65),(R Z6808 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2955 121),(R (R Z4363 u27 27) u91 91)⟩,⟨⟨Z680,(R (R (R Z5465 u27 27) u91 91) u106 106),Z680,Z680⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R Z7102 u40 40) u104 104),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3325,Z4670⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5634 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7738 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3759,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5273 u106 106) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5824 u117 117),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,Z2706,Z4119⟩,⟨⟨Z453,(R (R Z5383 u90 90) u107 107),Z453,Z453⟩,⟨Z1750,(R (R Z6876 u40 40) u104 104),Z1750,Z1750⟩,(R u57 Z3030 57),(R Z4432 u106 106)⟩,⟨⟨(R u71 Z739 71),(R (R Z5483 u27 27) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u57 Z2086 57),(R Z7253 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3455,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u20 Z989 20),(R Z5678 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2443,(R (R Z7810 u40 40) u104 104),Z2443,Z2443⟩,Z3823,(R (R (R Z4962 u27 27) u91 91) u117 117)⟩⟩,⟨⟨⟨Z287,Z5297,Z287,Z287⟩,⟨Z1553,(R Z5858 u117 117),Z1553,Z1553⟩,(R u62 Z2790 62),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z548,(R Z5406 u90 90),Z548,Z548⟩,⟨Z1826,Z6965,Z1826,Z1826⟩,(R Z3121 u122 122),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z798,(R (R (R Z5505 u27 27) u91 91) u117 117),Z798,Z798⟩,⟨Z2243,Z7515,Z2243,Z2243⟩,Z3589,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨(R Z1100 u30 30),(R Z5728 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u121 Z2535 121),Z3864,(R (R Z5025 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5210 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),(R Z5767 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2623,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u71 Z328 71),(R Z5340 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6744,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u57 Z2935 57),(R (R (R Z4334 u27 27) u91 91) u107 107)⟩,⟨⟨Z651,(R (R (R Z5450 u27 27) u91 91) u117 117),Z651,Z651⟩,⟨Z1919,Z7035,Z1919,Z1919⟩,Z3257,(R Z4618 u107 107)⟩,⟨⟨Z859,(R Z5616 u106 106),Z859,Z859⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z7631,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3708,(R (R Z4849 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5250,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,(R (R Z5798 u107 107) u117 117),Z1235,Z1235⟩,(R u56 Z2671 56),(R Z4060 u90 90)⟩,⟨⟨(R u1 Z392 1),(R (R Z5369 u90 90) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1700 65),Z6817,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2962 121),Z4372⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z7153 u40 40) u104 104),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3353,Z4688⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5646,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2401,(R Z7751 u28 28),Z2401,Z2401⟩,Z3764,(R (R Z4885 u76 76) u117 117)⟩⟩,⟨⟨⟨Z194,(R Z5279 u107 107),Z194,Z194⟩,⟨Z1461,(R Z5833 u117 117),Z1461,Z1461⟩,Z2740,Z4206⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5389 u90 90) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1762 u106 106),Z6901,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u121 Z3055 121),(R Z4455 u117 117)⟩,⟨⟨(R u71 Z746 71),(R (R Z5488 u27 27) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u121 Z2128 121),(R (R Z7284 u40 40) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3471,(R Z4749 u76 76)⟩,⟨⟨Z1046,(R Z5689 u117 117),Z1046,Z1046⟩,⟨(R Z2452 u107 107),Z7827,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3829,Z4985⟩⟩,⟨⟨⟨Z292,Z5306,Z292,Z292⟩,⟨(R Z1574 u27 27),Z5868,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u56 Z2827 56),(R Z4288 u90 90)⟩,⟨⟨Z555,(R (R Z5413 u90 90) u117 117),Z555,Z555⟩,⟨Z1834,Z6976,Z1834,Z1834⟩,(R u62 (R u57 Z3131 57) 62),(R Z4564 u106 106)⟩,⟨⟨(R Z806 u76 76),(R Z5549 u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2247,(R (R Z7557 u40 40) u104 104),Z2247,Z2247⟩,Z3596,(R (R (R Z4800 u27 27) u76 76) u91 91)⟩,⟨⟨Z1105,Z5737,Z1105,Z1105⟩,(R u121 Z2548 121),Z3874,(R Z5038 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5053 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5752,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2586,Z3879⟩,⟨⟨Z298,(R (R (R Z5316 u27 27) u90 90) u91 91),Z298,Z298⟩,⟨Z1595,Z6111,Z1595,Z1595⟩,(R (R Z2872 u117 117) u120 120),(R Z4310 u90 90)⟩,⟨⟨Z609,(R (R Z5432 u27 27) u91 91),Z609,Z609⟩,⟨Z1860,Z6986,Z1860,Z1860⟩,(R Z3232 u64 64),(R Z4582 u106 106)⟩,⟨⟨(R u1 Z825 1),(R Z5594 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2253,(R Z7588 u28 28),Z2253,Z2253⟩,Z3618,(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z5215 u27 27) u91 91),Z35,Z35⟩,⟨(R u20 Z1193 20),(R (R Z5775 u106 106) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2647,(R Z4002 u76 76)⟩,⟨⟨(R u71 Z333 71),(R Z5350 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1649,Z6761,Z1649,Z1649⟩,(R u57 Z2942 57),(R (R Z4343 u27 27) u91 91)⟩,⟨⟨Z663,(R (R Z5457 u27 27) u91 91),Z663,Z663⟩,⟨Z1924,Z7056,Z1924,Z1924⟩,(R u128 (R u126 Z3302 126) 128),Z4654⟩,⟨⟨(R u20 Z879 20),Z5625,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z2316 u46 46),(R Z7696 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3733,(R (R Z4863 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5262,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1280 121),(R (R Z5812 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u20 Z2681 20),(R Z4082 u106 106)⟩,⟨⟨(R u65 Z424 65),(R (R Z5375 u90 90) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1717,(R Z6844 u28 28),Z1717,Z1717⟩,(R u62 (R u57 Z2971 57) 62),(R Z4388 u107 107)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5475 u27 27) u91 91) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2018 71),Z7189,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3425,(R Z4718 u117 117)⟩,⟨⟨(R u20 Z974 20),Z5656,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2408,(R (R (R Z7761 u28 28) u40 40) u104 104),Z2408,Z2408⟩,Z3783,(R Z4903 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5288 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1472 u30 30),Z5842,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u62 Z2777 62),(R (R (R Z4254 u27 27) u90 90) u91 91)⟩,⟨⟨(R Z514 u27 27),(R Z5396 u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1815 u107 107),Z6925,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R Z3094 u28 28) u64 64),(R Z4498 u117 117)⟩,⟨⟨Z771,(R (R (R Z5495 u27 27) u91 91) u117 117),Z771,Z771⟩,⟨(R Z2161 u46 46),Z7416,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3534,(R Z4782 u76 76)⟩,⟨⟨(R Z1072 u117 117),(R Z5704 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z7844 u40 40) u104 104),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3854,(R Z5008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5198 u90 90) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2608 u118 118) u122 122),Z3883⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5320 u27 27) u90 90) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1603,(R (R Z6515 u40 40) u104 104),Z1603,Z1603⟩,(R Z2876 u120 120),(R (R Z4319 u27 27) u91 91)⟩,⟨⟨Z628,(R (R Z5436 u27 27) u91 91),Z628,Z628⟩,⟨(R Z1867 u104 104),Z7016,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u128 Z3242 128),(R Z4590 u107 107)⟩,⟨⟨(R u65 Z845 65),Z5606,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2258,(R (R Z7607 u40 40) u104 104),Z2258,Z2258⟩,Z3647,(R (R Z4828 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5221 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5785 u106 106) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,Z2660,(R Z4022 u76 76)⟩,⟨⟨(R u71 Z361 71),(R Z5355 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1666 1),(R Z6796 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2946 57),(R (R (R Z4355 u27 27) u91 91) u117 117)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5462 u27 27) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1949 u46 46),Z7076,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3317,Z4666⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5631,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2336,Z7727,Z2336,Z2336⟩,Z3739,(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z5268 u106 106) u107 107),Z141,Z141⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5819 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2694,(R Z4107 u117 117)⟩,⟨⟨Z446,(R (R Z5380 u90 90) u106 106),Z446,Z446⟩,⟨Z1735,Z6866,Z1735,Z1735⟩,(R u57 Z3020 57),Z4413⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5480 u27 27) u91 91) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2023 71),(R (R Z7210 u40 40) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3447,(R Z4738 u76 76)⟩,⟨⟨(R u20 Z982 20),(R Z5671 u106 106),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2430,(R Z7767 u28 28),Z2430,Z2430⟩,Z3806,(R Z4940 u90 90)⟩⟩,⟨⟨⟨Z247,Z5293,Z247,Z247⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5848 u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u62 (R u56 Z2786 56) 62),(R Z4263 u90 90)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5401 u90 90),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1820,Z6934,Z1820,Z1820⟩,(R u128 Z3114 128),(R Z4539 u117 117)⟩,⟨⟨Z779,(R (R Z5501 u27 27) u91 91),Z779,Z779⟩,⟨Z2204,(R Z7491 u28 28),Z2204,Z2204⟩,Z3568,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨Z1082,(R Z5715 u106 106),Z1082,Z1082⟩,⟨(R u57 Z2509 57),Z7852,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3861,(R (R Z5017 u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5206 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),(R Z5763 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2613,(R Z3974 u76 76)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5326 u27 27) u90 90) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1614,Z6725,Z1614,Z1614⟩,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R Z4327 u27 27) u91 91)⟩,⟨⟨Z635,(R (R (R Z5444 u27 27) u91 91) u106 106),Z635,Z635⟩,⟨Z1883,Z7024,Z1883,Z1883⟩,(R u128 Z3246 128),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z5612 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2285,(R (R Z7623 u40 40) u104 104),Z2285,Z2285⟩,Z3677,(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5243 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1232 u120 120),(R (R Z5792 u107 107) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2665,(R Z4042 u76 76)⟩,⟨⟨(R u71 Z366 71),(R Z5362 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1694 65),Z6811,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2956 121),(R (R Z4364 u27 27) u91 91)⟩,⟨⟨Z683,(R (R (R Z5466 u27 27) u91 91) u106 106),Z683,Z683⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R (R Z7132 u28 28) u40 40) u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3333,Z4671⟩,⟨⟨(R Z943 u27 27),Z5636,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z7743 u28 28) u40 40) u104 104),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3760,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5275 u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z5827,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,(R (R Z2717 u84 84) u120 120),(R Z4190 u90 90)⟩,⟨⟨Z456,(R (R Z5384 u90 90) u107 107),Z456,Z456⟩,⟨Z1754,Z6878,Z1754,Z1754⟩,(R u57 Z3032 57),(R Z4435 u107 107)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5484 u27 27) u91 91) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u57 Z2089 57),(R Z7254 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3456,(R Z4744 u76 76)⟩,⟨⟨Z1023,Z5680,Z1023,Z1023⟩,⟨(R Z2448 u107 107),(R (R Z7823 u40 40) u104 104),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3826,(R (R Z4964 u27 27) u91 91)⟩⟩,⟨⟨⟨Z288,(R Z5299 u117 117),Z288,Z288⟩,⟨Z1555,(R Z5859 u117 117),Z1555,Z1555⟩,(R u62 Z2792 62),(R (R Z4276 u90 90) u106 106)⟩,⟨⟨Z550,(R Z5407 u90 90),Z550,Z550⟩,⟨Z1827,Z6968,Z1827,Z1827⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4555 u106 106) u107 107)⟩,⟨⟨Z799,(R (R Z5508 u27 27) u91 91),Z799,Z799⟩,⟨Z2244,Z7521,Z2244,Z2244⟩,Z3591,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R Z1101 u30 30),Z5730,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u121 Z2541 121),Z3866,(R Z5027 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5211 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),(R Z5768 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2632,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u71 Z329 71),(R (R Z5342 u90 90) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6749,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2938 57),(R (R (R Z4335 u27 27) u91 91) u107 107)⟩,⟨⟨Z652,(R (R Z5452 u27 27) u91 91),Z652,Z652⟩,⟨(R Z1920 u117 117),(R Z7043 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R Z3263 u125 125),(R Z4619 u107 107)⟩,⟨⟨Z864,(R Z5617 u107 107),Z864,Z864⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z7692 u28 28) u40 40) u104 104),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3710,(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5254 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5800 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u56 Z2672 56),(R (R Z4062 u27 27) u91 91)⟩,⟨⟨(R u65 Z415 65),(R Z5371 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1701 65),(R Z6829 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2963 121),Z4379⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5471 u27 27) u91 91) u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z7155,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3373,Z4691⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5648 u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2402,(R (R (R Z7754 u28 28) u40 40) u104 104),Z2402,Z2402⟩,Z3775,(R Z4887 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5281 u107 107) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1464,(R Z5834 u117 117),Z1464,Z1464⟩,Z2741,(R Z4219 u107 107)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z5390 u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1773,Z6905,Z1773,Z1773⟩,(R (R Z3069 u91 91) u107 107),Z4463⟩,⟨⟨(R u71 Z751 71),(R (R Z5489 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z7285 u40 40) u104 104),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3503,(R Z4771 u76 76)⟩,⟨⟨Z1051,Z5691,Z1051,Z1051⟩,⟨Z2454,Z7830,Z2454,Z2454⟩,Z3830,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z293,(R Z5308 u117 117),Z293,Z293⟩,⟨Z1581,(R Z5871 u117 117),Z1581,Z1581⟩,(R u56 Z2830 56),(R Z4294 u90 90)⟩,⟨⟨Z557,(R (R Z5414 u90 90) u117 117),Z557,Z557⟩,⟨Z1846,(R (R Z6977 u40 40) u104 104),Z1846,Z1846⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4567 u106 106)⟩,⟨⟨(R Z807 u76 76),(R Z5552 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z2248,Z7561,Z2248,Z2248⟩,Z3611,(R (R (R Z4801 u27 27) u76 76) u91 91)⟩,⟨⟨Z1108,(R Z5739 u117 117),Z1108,Z1108⟩,Z2560,Z3875,Z5040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5056,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5753 u106 106) u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2589,Z3880⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1600 u91 91),(R (R Z6151 u40 40) u104 104),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R (R Z2873 u117 117) u120 120),(R Z4311 u90 90)⟩,⟨⟨Z620,(R (R (R Z5433 u27 27) u91 91) u106 106),Z620,Z620⟩,⟨Z1864,(R (R (R Z6996 u28 28) u40 40) u104 104),Z1864,Z1864⟩,(R Z3233 u64 64),(R Z4584 u106 106)⟩,⟨⟨(R u1 Z827 1),Z5597,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2254,(R (R (R Z7592 u28 28) u40 40) u104 104),Z2254,Z2254⟩,Z3619,(R (R (R Z4811 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5216 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5779 u106 106) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,Z2648,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u7 Z335 7),(R Z5351 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u128 Z1650 128),(R Z6783 u28 28),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u57 Z2943 57),(R (R Z4350 u27 27) u91 91)⟩,⟨⟨(R Z673 u30 30),(R (R Z5458 u27 27) u91 91),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1931,Z7070,Z1931,Z1931⟩,(R u128 (R u126 Z3303 126) 128),(R Z4658 u117 117)⟩,⟨⟨Z882,Z5627,Z882,Z882⟩,⟨(R Z2318 u46 46),(R (R Z7707 u40 40) u104 104),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3735,(R (R (R Z4864 u76 76) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5264 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5813 u107 107) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u56 Z2683 56),(R Z4084 u106 106)⟩,⟨⟨(R u65 Z430 65),(R (R Z5376 u90 90) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1723,(R Z6846 u28 28),Z1723,Z1723⟩,(R u62 (R u57 Z2972 57) 62),Z4396⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5476 u27 27) u91 91) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2019 71),(R Z7192 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3427,(R Z4719 u117 117)⟩,⟨⟨(R u20 Z976 20),(R Z5664 u106 106),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2413,(R (R (R Z7762 u28 28) u40 40) u104 104),Z2413,Z2413⟩,Z3801,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5290,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1487,(R Z5843 u117 117),Z1487,Z1487⟩,(R u62 Z2780 62),(R (R (R Z4255 u27 27) u90 90) u91 91)⟩,⟨⟨Z515,(R Z5397 u90 90),Z515,Z515⟩,⟨(R Z1816 u107 107),Z6926,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z3097 u28 28) u64 64),Z4506⟩,⟨⟨Z774,(R (R Z5497 u27 27) u91 91),Z774,Z774⟩,⟨(R Z2162 u46 46),(R (R (R Z7448 u28 28) u40 40) u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3563,(R (R (R (R Z4784 u27 27) u76 76) u90 90) u91 91)⟩,⟨⟨(R Z1075 u117 117),Z5707,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2487,(R (R Z7845 u40 40) u104 104),Z2487,Z2487⟩,Z3858,(R (R Z5012 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5200 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1161 71),(R (R Z5759 u106 106) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2610 u122 122),Z3884⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5321 u27 27) u90 90) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1604 u91 91),Z6519,(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R Z2877 u117 117),(R (R Z4321 u27 27) u91 91)⟩,⟨⟨Z629,(R (R (R Z5439 u27 27) u91 91) u117 117),Z629,Z629⟩,⟨Z1871,Z7019,Z1871,Z1871⟩,(R u128 Z3243 128),(R Z4594 u107 107)⟩,⟨⟨(R u65 Z847 65),Z5607,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2259,(R (R Z7613 u40 40) u104 104),Z2259,Z2259⟩,Z3671,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5237 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1210,(R Z5788 u106 106),Z1210,Z1210⟩,Z2661,(R Z4024 u76 76)⟩,⟨⟨(R u71 Z362 71),(R Z5356 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z1672 1),Z6799,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2947 57),(R (R Z4361 u27 27) u91 91)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5463 u27 27) u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1950 u40 40) u46 46),Z7078,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,Z3321,Z4667⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5632,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2339,Z7729,Z2339,Z2339⟩,Z3752,(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5269 u106 106),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z5821,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,Z2695,Z4113⟩,⟨⟨Z450,(R (R Z5381 u90 90) u106 106),Z450,Z450⟩,⟨Z1741,Z6868,Z1741,Z1741⟩,(R u57 Z3021 57),Z4419⟩,⟨⟨(R u71 Z733 71),(R (R Z5481 u27 27) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z2024 u104 104),(R (R Z7222 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3451,(R Z4739 u76 76)⟩,⟨⟨(R u20 Z983 20),(R Z5673 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2431,(R (R Z7798 u40 40) u104 104),Z2431,Z2431⟩,Z3808,(R Z4947 u90 90)⟩⟩,⟨⟨⟨Z267,(R Z5294 u117 117),Z267,Z267⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5849 u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u62 (R u56 Z2787 56) 62),(R Z4264 u90 90)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5402 u90 90),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1821,Z6940,Z1821,Z1821⟩,(R u128 Z3115 128),Z4548⟩,⟨⟨Z787,(R (R Z5502 u27 27) u91 91),Z787,Z787⟩,⟨Z2207,Z7494,Z2207,Z2207⟩,Z3569,(R (R Z4792 u76 76) u90 90)⟩,⟨⟨(R Z1097 u30 30),(R Z5716 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u57 Z2512 57),Z3862,(R Z5019 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5207 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R (R Z5764 u106 106) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2619,(R Z3976 u76 76)⟩,⟨⟨(R u71 Z326 71),(R Z5333 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6738 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R (R Z4330 u27 27) u91 91) u106 106)⟩,⟨⟨Z644,(R (R Z5446 u27 27) u91 91),Z644,Z644⟩,⟨Z1899,Z7025,Z1899,Z1899⟩,(R u128 Z3247 128),(R Z4614 u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R Z5613 u106 106) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2289 u106 106) u107 107),Z7627,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3679,(R (R Z4845 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5245,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5794 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2666,(R Z4046 u76 76)⟩,⟨⟨(R u71 Z368 71),(R (R Z5363 u90 90) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1695 65),Z6812,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2957 121),(R (R Z4366 u27 27) u91 91)⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5467 u27 27) u91 91) u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7133 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3335,Z4676⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5637,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z7749 u28 28) u40 40) u104 104),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3762,(R Z4882 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5276 u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5828 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2729,(R Z4191 u90 90)⟩,⟨⟨Z459,(R (R (R Z5386 u90 90) u107 107) u117 117),Z459,Z459⟩,⟨Z1757,Z6889,Z1757,Z1757⟩,(R u121 Z3045 121),(R Z4436 u107 107)⟩,⟨⟨(R u71 Z742 71),(R (R Z5486 u27 27) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u57 Z2095 57),(R (R Z7267 u40 40) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3458,(R Z4745 u76 76)⟩,⟨⟨Z1032,(R Z5683 u117 117),Z1032,Z1032⟩,⟨(R Z2450 u107 107),(R (R Z7824 u40 40) u104 104),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3827,Z4977⟩⟩,⟨⟨⟨Z290,Z5301,Z290,Z290⟩,⟨Z1557,(R Z5864 u117 117),Z1557,Z1557⟩,Z2825,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z551,(R (R Z5408 u90 90) u117 117),Z551,Z551⟩,⟨Z1828,Z6973,Z1828,Z1828⟩,(R u62 (R u57 Z3129 57) 62),(R Z4558 u106 106)⟩,⟨⟨Z800,Z5519,Z800,Z800⟩,⟨Z2245,(R Z7522 u28 28),Z2245,Z2245⟩,Z3594,(R (R Z4798 u76 76) u90 90)⟩,⟨⟨(R Z1102 u30 30),(R Z5734 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u121 Z2542 121),Z3868,(R Z5032 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),(R (R Z5770 u106 106) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2644,(R (R (R Z3990 u27 27) u76 76) u91 91)⟩,⟨⟨(R u71 Z330 71),(R Z5344 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u128 Z1639 128),(R Z6754 u28 28),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u57 Z2939 57),(R (R Z4338 u27 27) u91 91)⟩,⟨⟨Z653,(R (R Z5453 u27 27) u91 91),Z653,Z653⟩,⟨(R Z1921 u117 117),Z7049,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u128 (R u126 Z3291 126) 128),Z4644⟩,⟨⟨Z869,(R (R Z5621 u107 107) u117 117),Z869,Z869⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z7693 u28 28),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3712,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5257,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1244 57),(R (R Z5803 u107 107) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u56 (R u20 Z2673 20) 56),(R (R Z4063 u27 27) u91 91)⟩,⟨⟨(R u65 Z418 65),(R Z5372 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1703 65),Z6838,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4384 u106 106)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5472 u27 27) u91 91) u106 106),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u7 Z1992 7),(R (R Z7164 u40 40) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3375,(R Z4696 u117 117)⟩,⟨⟨(R Z969 u91 91),(R Z5649 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2404,(R Z7755 u28 28),Z2404,Z2404⟩,Z3776,(R Z4888 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5283 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1469 u30 30),Z5837,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2743,Z4227⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5391 u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1790,Z6911,Z1790,Z1790⟩,Z3071,Z4466⟩,⟨⟨Z758,(R (R (R Z5490 u27 27) u91 91) u117 117),Z758,Z758⟩,⟨Z2151,Z7287,Z2151,Z2151⟩,Z3524,(R (R Z4774 u76 76) u106 106)⟩,⟨⟨Z1054,Z5692,Z1054,Z1054⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7831,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3831,Z4989⟩⟩,⟨⟨⟨Z294,(R Z5309 u117 117),Z294,Z294⟩,⟨Z1582,Z6031,Z1582,Z1582⟩,Z2836,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨Z559,(R Z5417 u90 90),Z559,Z559⟩,⟨Z1848,Z6979,Z1848,Z1848⟩,Z3211,(R Z4570 u106 106)⟩,⟨⟨(R Z809 u76 76),(R Z5557 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z2249,(R Z7578 u28 28),Z2249,Z2249⟩,Z3615,(R (R (R (R Z4803 u27 27) u76 76) u91 91) u106 106)⟩,⟨⟨(R Z1123 u94 94),Z5742,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2576,Z3876,(R Z5043 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5196 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),(R (R Z5754 u106 106) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2602,Z3881⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1601 u91 91),(R Z6493 u28 28),(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4315 u27 27) u91 91)⟩,⟨⟨Z621,(R (R (R Z5434 u27 27) u91 91) u107 107),Z621,Z621⟩,⟨(R Z1865 u104 104),Z7003,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R Z3234 u64 64),(R Z4586 u106 106)⟩,⟨⟨(R u65 Z840 65),(R Z5599 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2255,(R Z7593 u28 28),Z2255,Z2255⟩,Z3620,(R (R (R Z4812 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u56 Z1197 56),(R Z5782 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2649,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R u7 Z336 7),(R (R Z5353 u90 90) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u128 Z1651 128),Z6786,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u57 Z2944 57),(R (R Z4351 u27 27) u91 91)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5459 u27 27) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z7072 u28 28),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R u128 (R u126 Z3306 126) 128),(R Z4659 u117 117)⟩,⟨⟨Z897,(R Z5628 u117 117),Z897,Z897⟩,⟨(R Z2319 u46 46),(R (R Z7713 u40 40) u104 104),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3737,(R (R Z4866 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5266,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5816 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u56 (R u20 Z2684 20) 56),(R Z4086 u107 107)⟩,⟨⟨(R u65 Z431 65),(R (R Z5377 u90 90) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1729,(R (R Z6858 u40 40) u104 104),Z1729,Z1729⟩,Z3018,(R Z4407 u117 117)⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2021 71),Z7198,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3445,Z4730⟩,⟨⟨(R u20 Z977 20),(R Z5665 u106 106),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2427,(R Z7763 u28 28),Z2427,Z2427⟩,Z3803,Z4935⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5291,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1490,Z5845,Z1490,Z1490⟩,(R u62 Z2781 62),(R (R (R Z4256 u27 27) u90 90) u91 91)⟩,⟨⟨(R Z519 u27 27),(R Z5398 u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1817 u107 107),Z6929,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u128 Z3102 128),Z4523⟩,⟨⟨Z777,(R (R Z5498 u27 27) u91 91),Z777,Z777⟩,⟨Z2196,(R (R Z7469 u40 40) u104 104),Z2196,Z2196⟩,Z3564,(R (R Z4787 u76 76) u90 90)⟩,⟨⟨Z1076,(R Z5710 u106 106),Z1076,Z1076⟩,⟨(R u128 Z2490 128),(R (R Z7847 u40 40) u104 104),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3859,(R Z5014 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5201 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1163 71),(R (R Z5760 u106 106) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2611 u118 118) u122 122),Z3885⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1605 u91 91),Z6529,(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R Z4323 u27 27) u91 91)⟩,⟨⟨Z631,(R (R Z5441 u27 27) u91 91),Z631,Z631⟩,⟨Z1874,(R (R Z7022 u40 40) u104 104),Z1874,Z1874⟩,(R u128 Z3244 128),(R Z4596 u107 107)⟩,⟨⟨(R u65 Z849 65),(R (R Z5608 u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2261,Z7615,Z2261,Z2261⟩,Z3674,(R (R Z4839 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5239,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5789 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2663,(R Z4030 u76 76)⟩,⟨⟨(R u71 Z363 71),(R (R Z5359 u90 90) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1689 65),Z6806,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2948 57),(R (R Z4362 u27 27) u91 91)⟩,⟨⟨Z679,(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),Z679,Z679⟩,⟨Z1957,(R (R Z7090 u40 40) u104 104),Z1957,Z1957⟩,Z3323,Z4668⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5633,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z7736 u28 28) u40 40) u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3756,(R (R Z4875 u76 76) u107 107)⟩⟩,⟨⟨⟨Z163,(R Z5270 u106 106),Z163,Z163⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5822,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2700,Z4115⟩,⟨⟨Z452,(R (R Z5382 u90 90) u107 107),Z452,Z452⟩,⟨Z1744,(R (R Z6874 u40 40) u104 104),Z1744,Z1744⟩,(R u57 Z3029 57),Z4427⟩,⟨⟨(R u71 Z736 71),(R (R Z5482 u27 27) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2083,(R (R (R Z7252 u28 28) u40 40) u104 104),Z2083,Z2083⟩,Z3454,(R (R Z4741 u76 76) u106 106)⟩,⟨⟨(R u20 Z986 20),(R (R Z5676 u107 107) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2441,(R (R Z7808 u40 40) u104 104),Z2441,Z2441⟩,Z3809,(R Z4950 u90 90)⟩⟩,⟨⟨⟨Z268,Z5296,Z268,Z268⟩,⟨(R (R Z1498 u94 94) u125 125),Z5852,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u62 Z2789 62),(R Z4266 u90 90)⟩,⟨⟨Z547,(R (R Z5404 u90 90) u117 117),Z547,Z547⟩,⟨Z1822,Z6953,Z1822,Z1822⟩,Z3117,Z4551⟩,⟨⟨Z788,(R (R (R Z5504 u27 27) u91 91) u117 117),Z788,Z788⟩,⟨Z2242,(R Z7512 u28 28),Z2242,Z2242⟩,Z3570,(R (R Z4794 u76 76) u90 90)⟩,⟨⟨(R Z1098 u30 30),(R Z5723 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u57 Z2518 57),Z3863,(R Z5022 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5209 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),(R Z5766 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2620,(R Z3983 u76 76)⟩,⟨⟨(R u71 Z327 71),(R Z5338 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6743 u40 40) u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2933 57),(R (R (R Z4331 u27 27) u91 91) u106 106)⟩,⟨⟨Z647,(R (R Z5447 u27 27) u91 91),Z647,Z647⟩,⟨Z1902,Z7026,Z1902,Z1902⟩,Z3256,(R Z4616 u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z5615 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z7630,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3707,(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5246,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5796 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u56 Z2667 56),(R Z4058 u90 90)⟩,⟨⟨(R u1 Z389 1),(R Z5366 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1698 65),(R (R Z6813 u40 40) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2961 121),Z4371⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5468 u27 27) u91 91) u106 106),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R Z7147 u40 40) u104 104),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3341,(R Z4679 u117 117)⟩,⟨⟨(R Z966 u84 84),(R Z5643 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2347 u125 125),(R Z7750 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3763,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5277 u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1447,Z5831,Z1447,Z1447⟩,Z2735,(R (R Z4195 u27 27) u91 91)⟩,⟨⟨Z460,(R (R Z5388 u90 90) u107 107),Z460,Z460⟩,⟨(R Z1760 u106 106),(R (R Z6896 u40 40) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u121 Z3046 121),Z4443⟩,⟨⟨(R u71 Z745 71),(R (R Z5487 u27 27) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u121 Z2126 121),(R (R Z7273 u40 40) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3470,(R Z4746 u76 76)⟩,⟨⟨Z1044,Z5686,Z1044,Z1044⟩,⟨Z2451,(R (R Z7825 u40 40) u104 104),Z2451,Z2451⟩,Z3828,(R Z4981 u106 106)⟩⟩,⟨⟨⟨Z291,(R Z5303 u117 117),Z291,Z291⟩,⟨Z1562,(R Z5865 u117 117),Z1562,Z1562⟩,(R u56 Z2826 56),(R Z4286 u90 90)⟩,⟨⟨Z553,(R Z5411 u90 90),Z553,Z553⟩,⟨Z1833,Z6975,Z1833,Z1833⟩,(R u62 (R u57 Z3130 57) 62),(R Z4562 u106 106)⟩,⟨⟨(R Z805 u76 76),Z5540,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z2246,(R (R (R Z7526 u28 28) u40 40) u104 104),Z2246,Z2246⟩,Z3595,(R (R (R Z4799 u27 27) u76 76) u91 91)⟩,⟨⟨Z1103,Z5736,Z1103,Z1103⟩,(R u121 Z2547 121),Z3873,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,(R Z5772 u106 106),Z1182,Z1182⟩,Z2645,(R Z3996 u76 76)⟩,⟨⟨(R u71 Z331 71),(R Z5345 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u128 Z1641 128),(R (R Z6759 u40 40) u104 104),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u57 Z2940 57),(R (R Z4339 u27 27) u91 91)⟩,⟨⟨Z654,(R (R (R Z5454 u27 27) u91 91) u106 106),Z654,Z654⟩,⟨(R Z1922 u117 117),Z7050,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u128 (R u126 Z3293 126) 128),Z4646⟩,⟨⟨(R u20 Z875 20),(R Z5623 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2295,(R Z7694 u28 28),Z2295,Z2295⟩,Z3713,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5258 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5806 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u56 Z2677 56),Z4068⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1704 65),(R Z6839 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4386 u107 107)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5473 u27 27) u91 91) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1996 7),(R (R Z7165 u40 40) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3386,(R Z4715 u117 117)⟩,⟨⟨(R u20 Z971 20),Z5652,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2405,(R (R (R Z7759 u28 28) u40 40) u104 104),Z2405,Z2405⟩,Z3778,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5284 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1470 u30 30),(R Z5839 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2744,Z4250⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5393 u90 90) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1791,Z6920,Z1791,Z1791⟩,(R Z3092 u64 64),Z4467⟩,⟨⟨Z768,(R (R Z5492 u27 27) u91 91),Z768,Z768⟩,⟨(R Z2157 u46 46),Z7295,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3528,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z1060,(R Z5698 u117 117),Z1060,Z1060⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7834 u40 40) u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3833,(R Z4992 u106 106)⟩⟩,⟨⟨⟨Z296,Z5312,Z296,Z296⟩,⟨Z1583,(R (R Z6083 u40 40) u104 104),Z1583,Z1583⟩,Z2868,(R Z4306 u90 90)⟩,⟨⟨Z561,(R (R Z5424 u27 27) u91 91),Z561,Z561⟩,⟨Z1853,Z6981,Z1853,Z1853⟩,Z3230,(R (R Z4574 u106 106) u117 117)⟩,⟨⟨(R Z810 u76 76),Z5570,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2250,Z7581,Z2250,Z2250⟩,Z3616,(R (R (R (R Z4804 u27 27) u76 76) u91 91) u107 107)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z5748 u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2582,Z3877,(R Z5047 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18763 ok18763)
