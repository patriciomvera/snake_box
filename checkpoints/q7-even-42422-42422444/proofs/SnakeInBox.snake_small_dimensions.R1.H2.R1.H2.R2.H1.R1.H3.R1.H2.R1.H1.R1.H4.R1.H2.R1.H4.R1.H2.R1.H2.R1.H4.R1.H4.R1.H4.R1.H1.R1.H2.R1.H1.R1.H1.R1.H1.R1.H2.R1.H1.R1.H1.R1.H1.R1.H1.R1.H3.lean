import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s18061 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1130493676355878932) (lf 286739) (lf 286739)) (lf 1062944631225090188) (lf 65428391780423) (lf 774704904928591900)) (node (node (lf 112710479126669) (lf 1130512369530224682) (lf 112710479126669) (lf 112710479126669)) (lf 14161633475) (lf 132507124990184) (lf 116560313172052)) (node (node (lf 1543675913) (lf 7231862342004387381256) (lf 1543675913) (lf 1543675913)) (lf 13893198023) (lf 3244301) (lf 136353133625420)) (node (node (lf 11476967587) (lf 8781623039076013375510) (lf 11476967587) (lf 11476967587)) (lf 6510288983) (lf 3473779) (lf 126450951569498))) (node (node (node (lf 1597587) (lf 1130507970141470742) (lf 1597587) (lf 1597587)) (lf 12148170899) (lf 9076870068535266394278) (lf 16644276252)) (node (node (lf 1695879) (lf 1130514569895690302) (lf 1695879) (lf 1695879)) (lf 98531217821735768159698950) (lf 2056403) (lf 12886392938)) (node (node (lf 50031738724379) (lf 882780298319101960) (lf 50031738724379) (lf 50031738724379)) (lf 132505178579089) (lf 3309867) (lf 136354878455910)) (node (node (lf 98967120789636) (lf 8191120071929467584550) (lf 98967120789636) (lf 98967120789636)) (lf 15101305045) (lf 3506559) (lf 131949851967594))) (node (node (node (lf 13221666949) (lf 1130525562596212762) (lf 13221666949) (lf 13221666949)) (lf 9076653868811560468630) (lf 16644964585) (lf 105565331488812)) (node (node (lf 14026940553) (lf 1130522267282505802) (lf 14026940553) (lf 14026940553)) (lf 113263389532298) (lf 16577781975) (lf 16644571194)) (node (node (lf 88521223397517) (lf 8781695088973470040072) (lf 88521223397517) (lf 88521223397517)) (lf 12544308434414017740820) (lf 3342673) (lf 15033172058)) (node (node (lf 860199) (lf 8781695121958818873412) (lf 860199) (lf 860199)) (lf 15034212558) (lf 126456052146278) (lf 1130488177992351752))) (node (node (node (lf 9664798854) (lf 1130512369127571492) (lf 9664798854) (lf 9664798854)) (lf 12953567392) (lf 69826438324327) (lf 116560312827962)) (node (node (lf 99516339626131) (lf 7453115184498247565320) (lf 99516339626131) (lf 99516339626131)) (lf 8707854109071898083468) (lf 1941725) (lf 126450951569466)) (node (node (lf 6509830173) (lf 7453178241490100633620) (lf 6509830173) (lf 6509830173)) (lf 52232641372183) (lf 3457381) (lf 136353133084748)) (node (lf 90068884532267569981440010) (lf 1859683) (lf 16107266160) (lf 1130485979237498892)))) (node (node (node (node (lf 1138821) (lf 1130507970007253012) (lf 1138821) (lf 1138821)) (lf 4228259887) (lf 131407277777123) (lf 105563585724444)) (node (node (lf 112711552966797) (lf 1130525563669954602) (lf 112711552966797) (lf 112711552966797)) (lf 55531042086981) (lf 974947) (lf 117659824799830)) (node (node (lf 188425) (lf 6272640657369000624136) (lf 188425) (lf 188425)) (lf 16040714439) (lf 3260687) (lf 136353670496340)) (node (node (lf 12013854883) (lf 738675004505620506) (lf 12013854883) (lf 12013854883)) (lf 136904298930391) (lf 3219847) (lf 16643866714))) (node (node (node (lf 2483101701) (lf 1130525562327777302) (lf 2483101701) (lf 2483101701)) (lf 134152566751396) (lf 9076870067985174806694) (lf 1035913684658733084)) (node (node (lf 3288473613) (lf 1130531062570352702) (lf 3288473613) (lf 3288473613)) (lf 1035945575395639430) (lf 1728691) (lf 15436529766)) (node (node (lf 85232590831888008332066826) (lf 7305766411889671651336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1080987069898670224) (lf 3350935) (lf 136355549544560)) (node (node (lf 10847144907794593103878) (lf 8191237165519779430438) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14832803997) (lf 94567328596012) (lf 137999447662624))) (node (node (node (lf 188423) (lf 1130496975696117792) (lf 188423) (lf 188423)) (lf 34638576050203) (lf 58830516477995) (lf 94564040261676)) (node (node (lf 1812127763) (lf 1130525566220091472) (lf 1812127763) (lf 1812127763)) (lf 44535388921925) (lf 136905708437736) (lf 2031674)) (node (node (lf 990879889489084556) (lf 6051207673089068548108) (lf 990879889489084556) (lf 990879889489084556)) (lf 121510599237781) (lf 3490133) (lf 16644833376)) (node (node (lf 7046832165) (lf 8560289168072744091736) (lf 7046832165) (lf 7046832165)) (lf 53332689952801) (lf 9060433978) (lf 1130496974085505032))) (node (node (node (lf 614411) (lf 1130534359360454692) (lf 614411) (lf 614411)) (lf 4765294659) (lf 131957436235982) (lf 13691682892)) (node (node (lf 117110136348821) (lf 6051198663690790535176) (lf 117110136348821) (lf 117110136348821)) (lf 6376005711) (lf 69826438225983) (lf 8456585274)) (node (node (lf 123708011454621) (lf 7231862348601457147924) (lf 123708011454621) (lf 123708011454621)) (lf 122610110881991) (lf 3424615) (lf 1117019165652992084)) (node (lf 11476942986) (lf 15504007363) (lf 136353133191244) (lf 1130494775330652172)))) (node (node (node (node (lf 1138823) (lf 1130525562193559572) (lf 1138823) (lf 1138823)) (lf 7449468971) (lf 131407277777063) (lf 85769020981276)) (node (node (lf 7527046286980976582794) (lf 138001997414448) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 112163408068740) (lf 111830139851395718072385586) (lf 123157382938720)) (node (node (lf 270357) (lf 7453232278088559411208) (lf 270357) (lf 270357)) (lf 62128917192781) (lf 3277079) (lf 126456722931802)) (node (node (lf 8338730055520019054755) (lf 7453250307880231714852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 136354006221012) (lf 3441021) (lf 1117019166458298464))) (node (node (node (lf 9463472261) (lf 1130494776270176282) (lf 9463472261) (lf 9463472261)) (lf 105015642841255) (lf 7584161895) (lf 12081004588)) (node (node (lf 5435957257) (lf 1130534361507938372) (lf 5435957257) (lf 5435957257)) (lf 58829979623499) (lf 2040053) (lf 117659959017558)) (node (node (lf 85772310036618) (lf 7453376393276635529224) (lf 85772310036618) (lf 85772310036618)) (lf 6107619411) (lf 3227975) (lf 16644669516)) (node (node (lf 1035927981061849222) (lf 8560199068592405823526) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 69825498701915) (lf 112162266767436) (lf 16845283376))) (node (node (node (lf 1237127) (lf 1130514567882424352) (lf 1237127) (lf 1237127)) (lf 4094009373) (lf 16175177933) (lf 136352328155180)) (node (node (lf 10403094675) (lf 1130531064717836382) (lf 10403094675) (lf 10403094675)) (lf 114912724082829) (lf 2056315) (lf 112158642372666)) (node (node (lf 4228128799) (lf 7453160222693544607756) (lf 4228128799) (lf 4228128799)) (lf 9003002018649834406036) (lf 3277151) (lf 131956831289446)) (node (lf 7046832137) (lf 123710025179297) (lf 16644571275) (lf 1130512367248523272))) (node (node (node (lf 1663115) (lf 1130512369261789222) (lf 1663115) (lf 1663115)) (lf 6644359235) (lf 1974385) (lf 1474660)) (node (node (lf 954862087519248530) (lf 6051207670890045292552) (lf 954862087519248530) (lf 954862087519248530)) (lf 7449731147) (lf 3187075) (lf 1572954)) (node (node (lf 123158188531868) (lf 8560009908611962896406) (lf 123158188531868) (lf 123158188531868)) (lf 122609976533143) (lf 3285391) (lf 136353803878486)) (node (lf 26941055131661) (lf 13134604255219359170596) (lf 16644137050) (lf 1130512367516958732)))) (node (node (node (node (lf 1204363) (lf 1130493676490096662) (lf 1204363) (lf 1204363)) (lf 7583703085) (lf 135805726941383) (lf 136352328024092)) (node (node (lf 81605370723245044590002182) (lf 138003608223792) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12027664488512300269574) (lf 2023651) (lf 12214681658)) (node (node (lf 5972959241) (lf 8781397851398063046664) (lf 5972959241) (lf 5972959241)) (lf 12396716473473078771728) (lf 3277089) (lf 123158188081248)) (node (node (lf 99517413499013) (lf 999889283538354212) (lf 99517413499013) (lf 99517413499013)) (lf 52232909840411) (lf 3359103) (lf 136354877751398))) (node (node (node (lf 10000375941) (lf 1130511268944838682) (lf 10000375941) (lf 10000375941)) (lf 1107989974220161190) (lf 136355549880550) (lf 98967589961772)) (node (node (lf 9731940489) (lf 1130525565549002822) (lf 9731940489) (lf 9731940489)) (lf 99740291179273090748661770) (lf 8523800663) (lf 12885639226)) (node (node (lf 18143888236557) (lf 8560199052099731406856) (lf 18143888236557) (lf 18143888236557)) (lf 14430134467) (lf 3195211) (lf 14362034262)) (node (node (lf 2617548809) (lf 8781650069469870669862) (lf 2617548809) (lf 2617548809)) (lf 105785658228184424664121374) (lf 12080701546) (lf 138003608412254))) (node (node (node (lf 79174032212100) (lf 1130494776941264932) (lf 79174032212100) (lf 79174032212100)) (lf 12886466742) (lf 1957999) (lf 136350985306156)) (node (node (lf 12013723795) (lf 6051162634893771505672) (lf 12013723795) (lf 12013723795)) (lf 8117504253868195217548) (lf 208915397509180) (lf 126450683035706)) (node (node (lf 4228112407) (lf 7453205258689818394636) (lf 4228112407) (lf 4228112407)) (lf 1761367) (lf 3514795) (lf 1032298)) (node (lf 32438747488291) (lf 123709622460577) (lf 15033524320) (lf 1130525561388253192))) (node (node (node (lf 81000833945388945089052676) (lf 1130525563401519142) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 15235326147) (lf 1657386792259289136) (lf 2031796)) (node (node (lf 118209782145171) (lf 7969714090555602108424) (lf 118209782145171) (lf 118209782145171)) (lf 14027448523) (lf 3350935) (lf 16107700336)) (node (node (lf 2886000675) (lf 7453367393773962166294) (lf 2886000675) (lf 2886000675)) (lf 9076798001593970114710) (lf 3482023) (lf 1080981566769725526)) (node (lf 130303739076749) (lf 61029942616135) (lf 136355549110384) (lf 1130534357749841932))))) (node (node (node (node (node (lf 548883) (lf 1130494775867523092) (lf 548883) (lf 548883)) (lf 129753983254668) (lf 61029808136231) (lf 12080873500)) (node (node (lf 112711552868493) (lf 1130514568553513002) (lf 112711552868493) (lf 112711552868493)) (lf 15235375299) (lf 132507124990160) (lf 117659824504918)) (node (node (lf 188437) (lf 7305649318299359805448) (lf 188437) (lf 188437)) (lf 14966972619) (lf 3162383) (lf 116561118183508)) (node (node (lf 12013838499) (lf 7453205266386399789082) (lf 12013838499) (lf 12013838499)) (lf 6510288981) (lf 3252619) (lf 1080990361923141722))) (node (node (node (lf 1597603) (lf 1130512368188047382) (lf 1597603) (lf 1597603)) (lf 12282388643) (lf 8781695141208057757862) (lf 918820093004709916)) (node (node (lf 113259362467974) (lf 1130517868430622782) (lf 113259362467974) (lf 113259362467974)) (lf 127008023044291) (lf 2056371) (lf 131954281726064)) (node (node (lf 50031738740763) (lf 972852292208689160) (lf 50031738740763) (lf 50031738740763)) (lf 1080987069898670284) (lf 3522861) (lf 126456723128422)) (node (node (lf 810742502000967812) (lf 8560054953404329705510) (lf 810742502000967812) (lf 810742502000967812)) (lf 15101305037) (lf 98966516621340) (lf 16644030570))) (node (node (node (lf 13221798021) (lf 1130531060154433562) (lf 13221798021) (lf 13221798021)) (lf 34638710399003) (lf 61030076801099) (lf 12215222316)) (node (node (lf 14027071633) (lf 1130525565817438282) (lf 14027071633) (lf 14027071633)) (lf 112163810721930) (lf 16577781943) (lf 13690830906)) (node (node (lf 88521223348365) (lf 6051198665889813790732) (lf 88521223348365) (lf 88521223348365)) (lf 12544308436063486509076) (lf 3391829) (lf 868442)) (node (node (lf 7046750217) (lf 8781560015069509140550) (lf 7046750217) (lf 7046750217)) (lf 123160269340878) (lf 12214919274) (lf 1130491476527284232))) (node (node (node (lf 106507) (lf 1130514568150859812) (lf 106507) (lf 106507)) (lf 12953567392) (lf 69826438324303) (lf 1573044)) (node (node (lf 117110136283283) (lf 7674476113383164837896) (lf 117110136283283) (lf 117110136283283)) (lf 1695823) (lf 137455329968348) (lf 1080990361923141690)) (node (node (lf 10625756950164884652048) (lf 7453205263087864905748) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 65427317907479) (lf 3506533) (lf 1117010369559838804)) (node (lf 94569476931722) (lf 6913040483) (lf 2031751) (lf 1130488178260787212)))) (node (node (node (node (lf 1204357) (lf 1130512368053829652) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 128108608643239) (lf 10469457948)) (node (node (lf 6346382602072256233604) (lf 1130531061228175402) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 117111747289283) (lf 974931) (lf 123157382692954)) (node (node (lf 5972877321) (lf 747672308155727880) (lf 5972877321) (lf 5972877321)) (lf 16040845519) (lf 3293455) (lf 116561118478420)) (node (node (lf 15235080355) (lf 1044923081459892256) (lf 15235080355) (lf 15235080355)) (lf 136904298930389) (lf 3375485) (lf 8456585306))) (node (node (node (lf 4630585349) (lf 1130534358420930582) (lf 4630585349) (lf 4630585349)) (lf 134152566751380) (lf 1908841) (lf 85770363551772)) (node (node (lf 5435957261) (lf 1130534361105285182) (lf 5435957261) (lf 5435957261)) (lf 1663051) (lf 9224480056518695862450) (lf 16107618416)) (node (node (lf 85232590957989897477251082) (lf 7453367386077380771848) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1080987069898653840) (lf 3547567) (lf 131954281267312)) (node (node (lf 127005875298467) (lf 7453376409769309945894) (lf 127005875298467) (lf 127005875298467)) (lf 14832738461) (lf 94567328989228) (lf 137999716098084))) (node (node (node (lf 319495) (lf 137999447097376) (lf 319495) (lf 319495)) (lf 32439015923739) (lf 13355992209000575549514) (lf 94565114003500)) (node (node (lf 3422773267) (lf 1130531063778312272) (lf 3422773267) (lf 3422773267)) (lf 44535388921869) (lf 136905708437720) (lf 1032250)) (node (node (lf 990878240020267148) (lf 6272568601973985820684) (lf 990878240020267148) (lf 990878240020267148)) (lf 119311307415701) (lf 3359067) (lf 15033417824)) (node (node (lf 303113) (lf 8781695132953935151192) (lf 303113) (lf 303113)) (lf 1585320401457315920) (lf 9328869434) (lf 137997836484616))) (node (node (node (lf 1155211) (lf 1130496976098770982) (lf 1155211) (lf 1155211)) (lf 5033730115) (lf 16108085478) (lf 14228553812)) (node (node (lf 117110136283269) (lf 666607514862911496) (lf 117110136283269) (lf 117110136283269)) (lf 7449747535) (lf 14093884496544902529118) (lf 131949851967546)) (node (node (lf 123708011454609) (lf 7305649324896429572116) (lf 123708011454609) (lf 123708011454609)) (lf 122610110881943) (lf 3359083) (lf 136353669955668)) (node (lf 1417261) (lf 15504007331) (lf 136353670062164) (lf 1130496974353940492)))) (node (node (node (node (lf 1204359) (lf 1130534358286712852) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 128108608413863) (lf 12886179868)) (node (node (lf 7527046286980775231620) (lf 138002265882672) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 116561454579844) (lf 2056437) (lf 12886392890)) (node (node (lf 172041) (lf 7969741112153366380552) (lf 172041) (lf 172041)) (lf 12396644407632502292496) (lf 3326231) (lf 131954281152602)) (node (node (lf 1351717) (lf 8191120070829955956772) (lf 1351717) (lf 1351717)) (lf 136354476007638) (lf 3473789) (lf 1080987063388291168))) (node (node (node (lf 10000343173) (lf 1130496975293464602) (lf 10000343173) (lf 10000343173)) (lf 100617327796375) (lf 7584161893) (lf 918833291573428268)) (node (node (lf 3288604689) (lf 1130514570432561222) (lf 3288604689) (lf 3288604689)) (lf 58829979639883) (lf 2007253) (lf 126456052039782)) (node (node (lf 10403070090) (lf 8191246156226359771144) (lf 10403070090) (lf 10403070090)) (lf 14430150867) (lf 3260743) (lf 117661971955796)) (node (node (lf 1035927981061849222) (lf 8781559997477323096102) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 69825498701911) (lf 116560313278548) (lf 138001460928574))) (node (node (node (lf 1368199) (lf 1130517866417356832) (lf 1368199) (lf 1368199)) (lf 1564735) (lf 16175177901) (lf 1117010366875484204)) (node (node (lf 12013707411) (lf 1130534363252768862) (lf 12013707411) (lf 12013707411)) (lf 112713566560397) (lf 1040507) (lf 136353669611578)) (node (node (lf 2080595991) (lf 7674521151578461880332) (lf 2080595991) (lf 2080595991)) (lf 9002984002601856041108) (lf 3318163) (lf 16644882534)) (node (lf 860169) (lf 123710025113761) (lf 13691347020) (lf 1130514566271811592))) (node (node (node (lf 1155085) (lf 1130514568285077542) (lf 1155085) (lf 1155085)) (lf 13356277955) (lf 62129856716849) (lf 15436513382)) (node (node (lf 954862087049461892) (lf 7969669054559328321544) (lf 954862087049461892) (lf 954862087049461892)) (lf 6375989319) (lf 3227907) (lf 15033958496)) (node (node (lf 123158188531856) (lf 6272631657866327261206) (lf 123158188531856) (lf 123158188531856)) (lf 9076798002144061571270) (lf 3309935) (lf 117656200626262)) (node (lf 24741897609229) (lf 13134604253569890156580) (lf 136354475368544) (lf 1130514566540247052)))) (node (node (node (node (lf 1335435) (lf 1130494776001740822) (lf 1335435) (lf 1335435)) (lf 11216124826914795126800) (lf 131407143297191) (lf 105563586281500)) (node (node (lf 1187979) (lf 138004279394352) (lf 1187979) (lf 1187979)) (lf 12027736546106338197510) (lf 2023635) (lf 1573046)) (node (node (lf 729121) (lf 765686706665242632) (lf 729121) (lf 729121)) (lf 132505178595533) (lf 3227943) (lf 136354475802720)) (node (node (lf 810742502000967812) (lf 8191264186018032074788) (lf 810742502000967812) (lf 810742502000967812)) (lf 50033349713947) (lf 3383707) (lf 1117024664419172454))) (node (node (node (lf 11074117765) (lf 1130512368456482842) (lf 11074117765) (lf 11074117765)) (lf 1107989974220161174) (lf 16108036326) (lf 1008905284121002028)) (node (node (lf 10805715085) (lf 1130531063107223622) (lf 10805715085) (lf 10805715085)) (lf 99740291233317385788735498) (lf 16712130791) (lf 126456722931770)) (node (node (lf 15944730714125) (lf 8560262102494514708488) (lf 15944730714125) (lf 15944730714125)) (lf 14430134419) (lf 3178833) (lf 123159664394326)) (node (node (lf 401447) (lf 8781695105466144456742) (lf 401447) (lf 401447)) (lf 105785658223678075989245982) (lf 12080734314) (lf 1130480481410842632))) (node (node (node (lf 79174032212100) (lf 1130496975964553252) (lf 79174032212100) (lf 79174032212100)) (lf 1573055) (lf 62129856929895) (lf 1491124)) (node (node (lf 14161207443) (lf 6272523563778688778248) (lf 14161207443) (lf 14161207443)) (lf 8707800064226900869260) (lf 2056429) (lf 7114276922)) (node (node (lf 6375596055) (lf 7453223273088327909388) (lf 6375596055) (lf 6375596055)) (lf 52232641470535) (lf 3375461) (lf 16644964464)) (node (lf 58827831894059) (lf 1013431976714764496) (lf 1138788) (lf 1130531058946473992))) (node (node (node (lf 81000834017446539126980612) (lf 1130534359494672422) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 13624729795) (lf 132507192107241) (lf 1474686)) (node (node (lf 117657878806662) (lf 6125057697579801018376) (lf 117657878806662) (lf 117657878806662)) (lf 14027448519) (lf 3416479) (lf 2031808)) (node (node (lf 3422904355) (lf 7674728322658879438870) (lf 3422904355) (lf 3422904355)) (lf 1777753) (lf 3506545) (lf 136353804173398)) (node (lf 95119165653132) (lf 61029942616103) (lf 16644137086) (lf 1130485979774369812))))) (node (node (node (node (node (lf 548899) (lf 1130496974890811412) (lf 548899) (lf 548899)) (lf 3288719403) (lf 108203214782563847118798918) (lf 954862087518715932)) (node (node (lf 95118293049477) (lf 1130517867088445482) (lf 95118293049477) (lf 95118293049477)) (lf 8338874188302428700867) (lf 132507124957392) (lf 1008923976355545174)) (node (node (lf 2214780937) (lf 7453223270889304653832) (lf 2214780937) (lf 2214780937)) (lf 16040714443) (lf 3211535) (lf 1035944475413495892)) (node (node (lf 15235063971) (lf 8191075029336124031002) (lf 15235063971) (lf 15235063971)) (lf 123709622509781) (lf 3449251) (lf 126452293746778))) (node (node (node (lf 7158066364012550996100) (lf 1130514567211335702) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12282388627) (lf 9076843046387410583718) (lf 1035913683316555804)) (node (node (lf 1187857) (lf 1130522266477199422) (lf 1187857) (lf 1187857)) (lf 963883583311200390) (lf 1859795) (lf 12886392958)) (node (node (lf 50031738707987) (lf 999873890375565320) (lf 50031738707987) (lf 50031738707987)) (lf 1008921229322190992) (lf 3309873) (lf 131954281152618)) (node (node (lf 98967590576260) (lf 972868784883105830) (lf 98967590576260) (lf 98967590576260)) (lf 15101304989) (lf 136349911965724) (lf 136355549003888))) (node (node (node (lf 7231862348606289805445) (lf 1130534358689366042) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 33539064422427) (lf 61030076801067) (lf 105564659466284)) (node (node (lf 1204243) (lf 1130531063375659082) (lf 1204243) (lf 1204243)) (lf 113263322349706) (lf 16577650871) (lf 737338)) (node (node (lf 121506840682645) (lf 666609713886167052) (lf 121506840682645) (lf 121506840682645)) (lf 119311307530437) (lf 3424597) (lf 2031706)) (node (node (lf 401445) (lf 8191327257303536304202) (lf 401445) (lf 401445)) (lf 14967029966) (lf 12214952042) (lf 1130493675550572552))) (node (node (node (lf 221195) (lf 1130517866685792292) (lf 221195) (lf 221195)) (lf 1581216) (lf 110621361578709332567638062) (lf 116561118920788)) (node (node (lf 99516339626117) (lf 5534689829625983565832) (lf 99516339626117) (lf 99516339626117)) (lf 5436465227) (lf 69826975227967) (lf 126452293746746)) (node (node (lf 106113677893777) (lf 6272631656766815633428) (lf 106113677893777) (lf 106113677893777)) (lf 122610110882003) (lf 3359079) (lf 136353669660756)) (node (lf 11544125578) (lf 7181475939) (lf 2031755) (lf 1130491476795719692)))) (node (node (node (node (lf 1335429) (lf 1130514567077117972) (lf 1335429) (lf 1335429)) (lf 3154468903) (lf 135805726957799) (lf 918820090991296540)) (node (node (lf 7526974222789667537028) (lf 1130534359763107882) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 117111747289221) (lf 1007715) (lf 12080627802)) (node (node (lf 729111) (lf 7231871349203642138632) (lf 729111) (lf 729111)) (lf 8781650092566125297862) (lf 3326223) (lf 136353804714070)) (node (node (lf 12013887651) (lf 8560262115688654241824) (lf 12013887651) (lf 12013887651)) (lf 123159866687700) (lf 3391869) (lf 131949851967578))) (node (node (node (lf 1409392645) (lf 1130491477735243802) (lf 1409392645) (lf 1409392645)) (lf 1098977826827436180) (lf 62129454243941) (lf 1080949680932519964)) (node (node (lf 2214731785) (lf 1130512371275055172) (lf 2214731785) (lf 2214731785)) (lf 50033081294923) (lf 958565) (lf 1491070)) (node (node (lf 85232590957989897410068490) (lf 7674728314962298044424) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 5839167571) (lf 3162439) (lf 16644571262)) (node (node (lf 100066766635142) (lf 8191246172719034187814) (lf 100066766635142) (lf 100066766635142)) (lf 1826911) (lf 136350985707564) (lf 137999850315814))) (node (node (node (lf 581639) (lf 1130507970812559392) (lf 581639) (lf 581639)) (lf 4094124077) (lf 13355992209000575549482) (lf 94566456180780)) (node (node (lf 5570256915) (lf 1130534362313244752) (lf 5570256915) (lf 5570256915)) (lf 42336231399437) (lf 1121531563521933528) (lf 112156226453562)) (node (node (lf 990879889489035404) (lf 675616913140924428) (lf 990879889489035404) (lf 990879889489035404)) (lf 121510330671253) (lf 3473755) (lf 2031716)) (node (lf 401417) (lf 1585320401457315872) (lf 9329000506) (lf 1130507969201946632))) (node (node (node (lf 1269899) (lf 137999849750566) (lf 1269899) (lf 1269899)) (lf 5033746499) (lf 16108085454) (lf 14362771542)) (node (node (lf 810733704834072708) (lf 7969660047360073564168) (lf 810733704834072708) (lf 810733704834072708)) (lf 5302214727) (lf 14093884496544902529086) (lf 14228652116)) (node (node (lf 105563922071696) (lf 7674584206371291693076) (lf 105563922071696) (lf 105563922071696)) (lf 135804250415255) (lf 3391851) (lf 1035945568885227606)) (node (lf 26941055131685) (lf 126459072495778) (lf 1008923970718318603) (lf 137998104920076)))) (node (node (node (node (lf 1335431) (lf 1130488178931875862) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 131407143526599) (lf 105563585986588)) (node (node (lf 253969) (lf 138002668585008) (lf 253969) (lf 253969)) (lf 116561924366468) (lf 2007219) (lf 112162400469050)) (node (node (lf 729109) (lf 8191102041038283653128) (lf 729109) (lf 729109)) (lf 12396716465226540220432) (lf 3195163) (lf 16644571226)) (node (node (lf 6778363941) (lf 882795691481890852) (lf 6778363941) (lf 6778363941)) (lf 136354476007636) (lf 3506557) (lf 136354475098208))) (node (node (node (lf 11074084997) (lf 137999044444186) (lf 11074084997) (lf 11074084997)) (lf 105015642742935) (lf 136905372803303) (lf 954862088592457772)) (node (node (lf 5436088337) (lf 1130517868967493702) (lf 5436088337) (lf 5436088337)) (lf 58829979607107) (lf 2007221) (lf 1572922)) (node (node (lf 1286173) (lf 8781541966586139164680) (lf 1286173) (lf 1286173)) (lf 14295916739) (lf 3293511) (lf 123159530176596)) (node (node (lf 3288653861) (lf 8191291208715307974694) (lf 3288653861) (lf 3288653861)) (lf 69825364451415) (lf 12080734298) (lf 138001997799494))) (node (node (node (lf 1630343) (lf 1130525562998865952) (lf 1630343) (lf 1630343)) (lf 1432179320012783646) (lf 15906480301) (lf 963864886713696300)) (node (node (lf 14161191059) (lf 1130534363923857512) (lf 14161191059) (lf 14161191059)) (lf 130305886822541) (lf 1007723) (lf 117653784674362)) (node (node (lf 4228112411) (lf 6051225687487578062860) (lf 4228112411) (lf 4228112411)) (lf 9003002017000365523092) (lf 3408225) (lf 15436071014)) (node (lf 1400875) (lf 123709890961569) (lf 14228217940) (lf 1130517864806744072))) (node (node (node (lf 42334217805837) (lf 1130517866820010022) (lf 42334217805837) (lf 42334217805837)) (lf 13624713411) (lf 1657386792662138960) (lf 1474666)) (node (node (lf 954862087519248516) (lf 6051225685288554807304) (lf 954862087519248516) (lf 954862087519248516)) (lf 7449731143) (lf 3252619) (lf 1572964)) (node (node (lf 1335331) (lf 738672805482364950) (lf 1335331) (lf 1335331)) (lf 9076798002144061571222) (lf 3408241) (lf 1117015867252277334)) (node (lf 26941055082509) (lf 13134604255219358924836) (lf 16644137060) (lf 1130517865075179532)))) (node (node (node (node (lf 1597579) (lf 1130496975025029142) (lf 1597579) (lf 1597579)) (lf 12282405043) (lf 135805189808295) (lf 10469720092)) (node (node (lf 1695889) (lf 138004682096688) (lf 1695889) (lf 1695889)) (lf 12027736550504384708614) (lf 2023603) (lf 112163072426060)) (node (node (lf 729097) (lf 7305676339897124077576) (lf 729097) (lf 729097)) (lf 132506252353741) (lf 3309863) (lf 123158188245088)) (node (node (lf 98967590576290) (lf 8191291207615796346916) (lf 98967590576290) (lf 98967590576290)) (lf 12765696389844703002698) (lf 3408255) (lf 136354877915238))) (node (node (node (lf 13221601413) (lf 1130514567479771162) (lf 13221601413) (lf 13221601413)) (lf 1107986125593821334) (lf 16644907238) (lf 1035926881885274156)) (node (node (lf 14026940557) (lf 1130534361642156102) (lf 14026940557) (lf 14026940557)) (lf 113813212455107) (lf 16712130775) (lf 12885770298)) (node (node (lf 18143888187405) (lf 8781623031379431981064) (lf 18143888187405) (lf 18143888187405)) (lf 12544308436063486623812) (lf 3211601) (lf 16644751446)) (node (node (lf 3288653833) (lf 1044953867785797680) (lf 3288653833) (lf 3288653833)) (lf 123160269340878) (lf 16644472971) (lf 1130484879457419272))) (node (node (node (lf 79174032212100) (lf 137999715532836) (lf 79174032212100) (lf 79174032212100)) (lf 1564854) (lf 69826572574827) (lf 12215287914)) (node (node (lf 1220629) (lf 630578717843881992) (lf 1220629) (lf 1220629)) (lf 8707854109071898132620) (lf 2056413) (lf 131948912263226)) (node (node (lf 6375858207) (lf 5903633724897170210836) (lf 6375858207) (lf 6375858207)) (lf 52232641470487) (lf 3391845) (lf 16107159664)) (node (lf 90067113590792198824411146) (lf 1013431976714698912) (lf 15436177510) (lf 1130534357481406472))) (node (node (node (lf 81000834017453136398098442) (lf 138000118186026) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 14161600707) (lf 132507192074449) (lf 963886880570130516)) (node (node (lf 963870385950048390) (lf 6272631650169745866760) (lf 963870385950048390) (lf 963870385950048390)) (lf 14966989007) (lf 3178765) (lf 1572990)) (node (node (lf 6644129827) (lf 7674755344256643710998) (lf 6644129827) (lf 6644129827)) (lf 53332287348821) (lf 3359091) (lf 123152416637018)) (node (lf 129753983303844) (lf 57731273252903) (lf 810742501396021276) (lf 1130488178797658132))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 137998641790996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3288719399) (lf 108203214782563847118798886) (lf 918834390011314204)) (node (node (lf 112710479093893) (lf 1130522265135022122) (lf 112710479093893) (lf 112710479093893)) (lf 1613893) (lf 132506990739664) (lf 1035945574119817302)) (node (node (lf 270359) (lf 8191093033839028895752) (lf 270359) (lf 270359)) (lf 14966972615) (lf 3244303) (lf 116561118314580)) (node (node (lf 11476983971) (lf 6272631660065350516762) (lf 11476983971) (lf 11476983971)) (lf 136903762043093) (lf 3187075) (lf 131948912394330))) (node (node (node (lf 872488965) (lf 1130517865746268182) (lf 872488965) (lf 872488965)) (lf 99517816152213) (lf 9076870068535266164902) (lf 8855473069064303984668)) (node (node (lf 1140957193) (lf 1130525565012131902) (lf 1140957193) (lf 1140957193)) (lf 1035941177349128326) (lf 1859763) (lf 1491044)) (node (node (lf 85231410240267290920763402) (lf 1044909887320358920) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1080978823360118928) (lf 3277119) (lf 16644571242)) (node (node (lf 1368103) (lf 1044926379994775590) (lf 1368103) (lf 1368103)) (lf 14832804045) (lf 94561892663303) (lf 137998105485324))) (node (node (node (lf 73735) (lf 1130494776672829472) (lf 73735) (lf 73735)) (lf 34638576115739) (lf 61030076604459) (lf 918828887084318764)) (node (node (lf 1812111379) (lf 1130534361910591562) (lf 1812111379) (lf 1812111379)) (lf 1679437) (lf 136905775456473) (lf 15033172026)) (node (node (lf 990879889489084564) (lf 7453151215494289850380) (lf 990879889489084564) (lf 990879889489084564)) (lf 119311307530389) (lf 3473749) (lf 1032282)) (node (node (lf 3288637449) (lf 8781695128555888640080) (lf 3288637449) (lf 3288637449)) (lf 1843297) (lf 12885377031) (lf 1130494775062216712))) (node (node (node (lf 352267) (lf 1130525563267301412) (lf 352267) (lf 352267)) (lf 1597507) (lf 132507192058063) (lf 131954281709680)) (node (node (lf 117108525670533) (lf 5903624711100845686792) (lf 117108525670533) (lf 117108525670533)) (lf 5436465223) (lf 69826975096895) (lf 131948912394298)) (node (node (lf 123705863938193) (lf 738671705970737172) (lf 123705863938193) (lf 123705863938193)) (lf 119311441748119) (lf 3408231) (lf 1117015867118059604)) (node (lf 94569476931722) (lf 7181492323) (lf 1138814) (lf 1130493675819008012)))) (node (node (node (node (lf 1597573) (lf 1130517865612050452) (lf 1597573) (lf 1597573)) (lf 4228243499) (lf 131407277777095) (lf 85767947239452)) (node (node (lf 7527046280383705464964) (lf 138001460478000) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 116561924366530) (lf 811091) (lf 123157382725728)) (node (node (lf 2214764553) (lf 7305658325498614562824) (lf 2214764553) (lf 2214764553)) (lf 1712209) (lf 3227927) (lf 123158187999322)) (node (node (lf 15235113123) (lf 747687701318516772) (lf 15235113123) (lf 15235113123)) (lf 1117015867454570708) (lf 3416479) (lf 16644030554))) (node (node (node (lf 4630618117) (lf 1130493676758532122) (lf 4630618117) (lf 4630618117)) (lf 134152566636692) (lf 7047274597) (lf 105565197271084)) (node (node (lf 3288473609) (lf 1130525565414785092) (lf 3288473609) (lf 3288473609)) (lf 58829174317131) (lf 958549) (lf 112162400583756)) (node (node (lf 10470252682) (lf 7969876220142187741192) (lf 10470252682) (lf 10470252682)) (lf 6107603027) (lf 3211591) (lf 126457528238156)) (node (node (lf 126455045701766) (lf 8191264187117543702566) (lf 126455045701766) (lf 126455045701766)) (lf 53332690034775) (lf 1474695) (lf 138000118751274))) (node (node (node (lf 1122439) (lf 1130512368859136032) (lf 1122439) (lf 1122439)) (lf 4094124061) (lf 13355992207350703931434) (lf 12886310956)) (node (node (lf 10134659219) (lf 1130534362850115672) (lf 10134659219) (lf 10134659219)) (lf 44535388872717) (lf 136905574121688) (lf 112157300195386)) (node (node (lf 2214846491) (lf 7231799293808627335180) (lf 2214846491) (lf 2214846491)) (lf 9003002018649834406084) (lf 3490139) (lf 15435907174)) (node (lf 860209) (lf 123710025179345) (lf 16644137018) (lf 1130511267736879112))) (node (node (node (lf 1400971) (lf 1130507971215212582) (lf 1400971) (lf 1400971)) (lf 5570617411) (lf 16040902862) (lf 15033860192)) (node (node (lf 954848892909928580) (lf 5903633718300100444168) (lf 954848892909928580) (lf 954848892909928580)) (lf 6375989323) (lf 14093884496544902398014) (lf 14362869846)) (node (node (lf 123156108116112) (lf 7969714098252183502870) (lf 123156108116112) (lf 123156108116112)) (lf 118211661586583) (lf 3457387) (lf 117654858448982)) (node (lf 33538393350187) (lf 13134604255219359170628) (lf 131950724382810) (lf 1130507969470382092)))) (node (node (node (node (lf 1597575) (lf 1130491477466808342) (lf 1597575) (lf 1597575)) (lf 7449600047) (lf 127008828350631) (lf 105563586117660)) (node (node (lf 647199) (lf 138003205521456) (lf 647199) (lf 647199)) (lf 1630279) (lf 2056439) (lf 12214550586)) (node (node (lf 270345) (lf 8560036922513145774088) (lf 270345) (lf 270345)) (lf 101553901350691461298487312) (lf 3178785) (lf 12885934170)) (node (node (lf 99517413499043) (lf 909817289648767012) (lf 99517413499043) (lf 99517413499043)) (lf 52232909905947) (lf 3539325) (lf 136354475262048))) (node (node (node (lf 13221568645) (lf 1130507970409906202) (lf 13221568645) (lf 13221568645)) (lf 855784546461073558) (lf 136355549880550) (lf 963869287847215148)) (node (node (lf 5436219409) (lf 1130522267014070342) (lf 5436219409) (lf 5436219409)) (lf 99739700883462732043010058) (lf 8523800679) (lf 117660629778490)) (node (node (lf 18143888236565) (lf 7674755336560062316552) (lf 18143888236565) (lf 18143888236565)) (lf 14295916691) (lf 3342663) (lf 16644735060)) (node (node (lf 319525) (lf 8560262118987189125158) (lf 319525) (lf 319525)) (lf 105784551419033653416149022) (lf 12080734308) (lf 138002266234954))) (node (node (node (lf 1122313) (lf 1130534359092019232) (lf 1122313) (lf 1122313)) (lf 11732696719070832476190) (lf 131957301805228) (lf 1035922479141044268)) (node (node (lf 10403111059) (lf 5460866824533992112136) (lf 10403111059) (lf 10403111059)) (lf 8707854109071898132676) (lf 1007707) (lf 123151745499194)) (node (node (lf 6375596059) (lf 7453178237092054122508) (lf 6375596059) (lf 6375596059)) (lf 9003002018649834291348) (lf 3490145) (lf 16107044970)) (node (lf 58827831877675) (lf 123709890896033) (lf 1138778) (lf 1130522262853320712))) (node (node (node (lf 80999653353768227677749252) (lf 1130522264866586662) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 14161584323) (lf 1657386792662138928) (lf 16107602032)) (node (node (lf 10256777031044682629126) (lf 7305604282303086018568) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 7449862223) (lf 3318163) (lf 1572970)) (node (node (lf 2885984291) (lf 765694403246637078) (lf 2885984291) (lf 2885984291)) (lf 9076770979996205891734) (lf 3441009) (lf 1117019165787209814)) (node (lf 11068316686594672508964) (lf 1892455) (lf 16644137066) (lf 1130525561656688652)))) (node (node (node (node (lf 1335443) (lf 137998776008726) (lf 1335443) (lf 1335443)) (lf 12148170915) (lf 9076870068535266394310) (lf 10469851164)) (node (node (lf 1695883) (lf 1130512370872401982) (lf 1695883) (lf 1695883)) (lf 12027736550504854511622) (lf 2056419) (lf 12886392922)) (node (node (lf 1269787) (lf 8560054936911655288840) (lf 1269787) (lf 1269787)) (lf 123709085556881) (lf 3195179) (lf 126456722964582)) (node (node (lf 94569074278532) (lf 8781650068370359042084) (lf 94569074278532) (lf 94569074278532)) (lf 12765696389844703002650) (lf 3441023) (lf 136355548889194))) (node (node (node (lf 11074183301) (lf 1130517866014703642) (lf 11074183301) (lf 11074183301)) (lf 1107989974220062870) (lf 136355549880550) (lf 98967590256684)) (node (node (lf 10805715081) (lf 1130517869235929162) (lf 10805715081) (lf 10805715081)) (lf 113263389532354) (lf 16712130743) (lf 131954281152570)) (node (node (lf 88521223397525) (lf 8781650052977196253192) (lf 88521223397525) (lf 88521223397525)) (lf 12544308436063486623764) (lf 3244369) (lf 14362329174)) (node (node (lf 319497) (lf 7969930296323065118788) (lf 319497) (lf 319497)) (lf 15034212566) (lf 1491079) (lf 1130485978969063432))) (node (node (node (lf 9195012228) (lf 1130511269615927332) (lf 9195012228) (lf 9195012228)) (lf 1581246) (lf 69826572574823) (lf 1474618)) (node (node (lf 5704491029) (lf 7231754255613330292744) (lf 5704491029) (lf 5704491029)) (lf 8707854107422429315212) (lf 2007277) (lf 8456454202)) (node (node (lf 1318945) (lf 7969669061156398088212) (lf 1318945) (lf 1318945)) (lf 65427317907527) (lf 3424613) (lf 1117019165116121164)) (node (lf 90068884532267570048622602) (lf 1013430876934635680) (lf 1138794) (lf 1130484879725854732))) (node (node (node (lf 95118293082253) (lf 1130507971483648042) (lf 95118293082253) (lf 95118293082253)) (lf 15235342531) (lf 132507057856721) (lf 116560312877140)) (node (node (lf 2214780949) (lf 738665108900970504) (lf 2214780949) (lf 2214780949)) (lf 16040730831) (lf 3195149) (lf 1008918479602712652)) (node (node (lf 11208532131) (lf 8560262110191096102934) (lf 11208532131) (lf 11208532131)) (lf 5973401685) (lf 3391859) (lf 136354475016282)) (node (lf 129753983303820) (lf 61029808365639) (lf 864785696924467228) (lf 1130491477332590612))))))
set_option maxRecDepth 524288 in
private def p18061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28dc51782350ca611ac23781af08e20b8c17f830b003e05fc2658a5514b6097411a825b04ca20645238049038a216c3f38865040a02ac10d465384ca125c250841b08222a8c1bc88191542194c32a8361039e22ea329caa31542128424b83790926132432c83b50ca52a8e26d89e10616121c2364aa1839e234254fc2ff01452936102820710d5292e0248889110229340ad8a4a953b00cc5054a9b81a2132a3f2c7e515361f7c09b87e2953704f409c87fc8fcb1ffc416813b0fc92a3e235846f08e20b8c10d4a89951e2a243f54a99806a282a54bc10510452a56441830111012a4e0bc840303512a4605780a90f751f160da81bd0f892a3e0fa81f110b52a36223887295170bc417a8873060221c2530c0490132298407b47f1816e0262168c07106020b043f882d1116904a609a8128951307b43f34a878946125c51a49d590e6100c45945998b1213fa2bec49109b227542be44ef89de13644ea8598939f273c2ad4a85916a294c4644a838fe2294c3fb4a0394060fc22c8c59109b129ce5398a76950300c450f4a7f82d20992529c30714a529f622e878494f7053c09c809900f2140c2c384fc94f300f40474a7780d600c40454a758dca117437046278f061b8c090862694e7014402d8a7189ba00c4019814a93ff0be44ff4a6f85e20bd445944f98a6e026427c850c94db09b414d4a6b880609b415049ff80d627fa12cc4a3092e08f4132825894d309b41b082a094c707a443e4a5d8282212a529c371078916ae17882f509ef224c180889083470c0445c405983462904517805309ee16ac12e8235103a04243e480bf00b1293606280c9099620ca02cc10300b200cc40245ab84ca212412c8235020e207227bca21149a28cc0d18a41145e014c12d825d046a16ac3f084f703da1f9c52981cd0f75294e05f8a3c949300d44ef44f7809208440338a4909ee1fd406181cd0f7607143f38a4f806a27aa27bc0b705d613da10dc21b013129260a987e3147204fc08187de8b5716ac40cc05314ba071405f8819147b00d402e45ab83e2019c0298049147a054c0e681c50b56030c05f85258a4a0bac3ea45ab83e2019c52480a3001201c42d5844700b21f4a524c15300920b8c0818a4914a60bec2924a4980b200cc01a8800947b014c51e81cd149e1f0441780bf006a298a51ec4a30926132c51c813f0016007c0b2822b00b2066c51e8a48949b293412e8235103e040c08488070f96299e01989f4949b09944258259046a2932532c05300b9298628785830a0d295e0e681cf0fb5068e4588a4702fe00ec035818700a628cc12d825d0146099411a8141034607ac52a81af14c2298c5328a57103d29961718053093e125c532841f05f6017452e8049039a1492532c0530826017452e81cd14a7012417184a1092e1f443e4852505f20bf44f987d306f21f6422383610edd14961058a530faa13de04c84730437142c10d84f70a49298e41a81cd00ba1f02530ca5100ba29740a98a5f839a1f0252ec1cd0f7d296e52c884102b6205252cc15302ae20a252bc05d02121f2a52ac06500ce20ca529c0b7015e1f520d1c17f0076128c2498a2d0456068a528c83502a6207a516c06b028628b2524c1031001291e5248031148d293e0e28834949b041c40f4a4b86c203da524c05311620164523ca3d148721740e687c4947b07140e587ca9467136c5198a4300d628f452281fd030f061c0f44a45947a21a40db887a947b227451e81cd0fb905060a08a38947b290c01d804f147a016a521ca331483136c51fc1ff040627a603789e8947b28cc26d809b116207fc51dc20313d306040f448b184b602ec13244f5858e0c0416982d1117a22c4466804d05ce09a427888d306060f041e283c706b227a2278c2e7009a055c04c85030a0e13c427a853b0a620c4c1d78298947301b40974a378946125c0288053146b08f412e4a339466067443481c5113928ce2518493045208ac01f819f02fe28c643d81bb113928be03781e493ff0b44160456d80e227fa28ec4f70a3906962ce858f0ad906760ce800d0349035e03680d7026528b601c808a94570bcc1778a29917a0c044634a2780a628960bf81ac9447014c0bf81ae9443099412d4a1f8172017250ec0bf00b1132e0368132831712cc1c384ca831306240c584aa943712cc2714a19896a28622c5c58b09b1286610e822a8b1b12fc5094555879a155427dc4fb0b1a136250bc1830049285626984ee942712c42654a118642120a2a2c5850a89283e2588435097613222a5c59b0a950cae00f802107d90c8e191809d0655078e037818103c528361d0816e9417013c02f4a09874605ba180c071060209ec1624a07896a08a2299c09d02dd144629985710a21281604f80a100490fd625683f5140713642af85850b21060e0c181850955280602a8301054927fe18182c493fb12f41df49fb809e030c02d416d817e05b24fcc3a305b90dd624c84a506e927de172831693eb02fc4f549f393c2278a4f8c0cf01dd27be1d182e093db115427144cf8962133a4f5c04f00b927a614c831313cf14b44f2c5870a750f5e1eb84e293c71f4c1cc87d893c30f4c17e83c093bf013c4eec0c100b5276e1d584e293b3135c15889d7873a13642a589d58b36162a2aec58f0ab9274e22a89d18746138a4e7c59b0b31273619a83370049) (ReplayFast.packedGroup 6 0x220c4498b19014601ac3f981ff03e216a258cc8931106094c26d80c3017a098c587c7f303fe2c260f88644960701c458782c095ef136c03781e503d2028c0c08b08824b014400384dd09b60044107812500e20c0418282c1058a028c236846f058e008c007826704ea0b8404184870822067c4328acb90e228ae0de889090cb13c443281b910e904961cc815700ca011c45f80b105d2026428185070b0e160c29d8531145611b4237847107ee298c459841b081e0492531c2e90162011c18c83af053d28ae0328399117e02c40ab804705d2026428385830a6214142c4851f0a2a140c2c3853b00a2027c04e8309116605d40ee86d1024e031400188c5853221861ac80fa82eb011c0ba800502f20a6c51588728da304d426e84db03d61b440458091007a0b5a368c8bf05d2137426d82dd0fe601d436883b1062500461cc8afd160e2a545818a62800f001c00884f3821220a2008c01105fe11b4279861f80e20b041628321002e028a279c01105fe11b423e83990103224c0e888c48023136c2798071060a0b0426e82c504ea0b84133800f002e008c1638b070602004400380a30176020c040819f1596218430f886511462b3c44a486195ca21844488acf83da086a279c00702122baa008c39904922bdc00a8011002e02840f48ace800f001c2798b15914e0974586c235161706fc43c44f3849222240ecc06f00f3061c0f48879030206e4433400780a20e6457b800715ca097411a8079162e28841808125918a070c439407980a22bdc0038ae50732137426d8b1300e20c141608b0b0589001e0288af707320494090812300ca011c14b82f3161a2c5418782ff162e2b2445080a7004e01c416082c5058e099c03c850109fe160c2c484f30a0a001c0ec8098962f0bfc24f849714420974237823508492c561cc805115ee0a5c58684db07322c4c038830505821374162827505c2099c16380510146020430f88b11145187e09084f103b6187a589c8a104ba08d45824b0d80a22c3417f8aff11062c4603882c108da2c3e19080a2961b014426e84db15fa01c418282c1160e0b1443f8b0b84ea0b8445880a2960b06fc4394af7873209245828ae300de061c0f48181160e2bda584c0bd04052c1e03781e900460c141624af795ee21ca582c24907320a5c5318b0301860bfc57f888300e2028a581c39909ba136c57e8071060a0b04162827505c229ee05d80a294c70bcc14b839900ca011c531830f05fe2bfc441884915de01c416080ad004e0b1c53d8b01841221f257fc2ff093e125c037818708da11bc23e842494c70e6426e84db15fa01c418282c1058a0b1c011826704ea0b840398a6309e207a457744f180ca02c42784a638412298a57ec88315f701bc57cc18703d221cc0c08af78372218a57ac41b11211dce2508497052e0de443f881d111222341b084e90ee52bce3fb89ff11912bc63fc89ff11992b2645388a30fde0e645644aef91121fac442839913fe220a576c8bd109e29bc175813905a12b6612484d1088e0e641cd86e903be07843dc84e504a22b62575c82907322092574c82b05e22092573ca9505e22232570caa715c12a5e54b884e95cb227c453830107322282571ca9507322222570c87f042222aa565cacb10912b7e16382c095bb0b1c189435f86be15f256dc00d035d2b660be817b0af92b5e1b0882495ab04bc4f1c9e310892b4e22382ba954f083c5534ad18a0e160c29882670046011c515829a959f0b14441460b8272182a1b1c2510af90ad610782490006001409682b503c10d7627480c90732110c09683bb048e0d8c1ae857c959b0d845304acb820a2072537ca6f117a0bb44634ac993fe2282322c2490c892b1e55e820910fd2b1644d840f11212b0e5618215042e21ba561c87b042622aa0d1c1a311850d6e1af835b0af92b0622386da8aff15fc24842558492095255fc359078e0efa2f6c4dd092e1284033806300d221243f58883152a0c044ff836106f20f7444283c90bd92af61078205111d106e20d846e954f085c4464aa587ee0a6a515c3f7035d0bde17b8a2a94bf0bbc04c45218a1607742a9852093d321744f4887c944b2114124888c8a6f14a429b47fd81320c644f285028fbf21f4124888e833701bc0c3412f8b72066c3ef812e8ff7289404c47df82822902249c4cb01a205320cdc19b0396073442e419b8b7201b424984a30fbe2a9c552819a8fbf01b40058132825f16e4087c0d700da137454d812f029a01cc3ef87fb021e205a2dcc83514be16e454e87fc957714c414d4ab98946125c11c45b981ba2ae42dc811302221f0441680bf00c12ae624984a304552ade0af8260956b002c018814d026128962b885088cbb14c42e1c26d053108a62e1849309461974114822b1536289432cc65910692ace41b80d710412ac640a8a9b0ff5150e2c78542955f11cc3734aad89b60c742414aab91420bc44554aa980da079c553c01f09952a9611580d102652a86129825e94b71ffc1324a47806202e44f54a2d906e01b406b88210266034408088088fff02ec51647df820a04043ff81410fbd288617f847d08d9278e41984471079086e10d8059146e06ec0e281cd10b21f1c01a805d017e288210dc21b037607140e6885915321f1a40cc1bb10e519660dd88308cab278c3e04653837621e210dc25b04ba)) (q (ReplayFast.packedGroup 6 0xbd403880470132140c28385870b0613f428d84f11132187c31288c913fe0be401387f68c4b136c187847309061bac23086e68c3f011c04c85070b0614c428285890a3e0a6c0e3800504d2219c0ee88af02fe010c0f5819e89e3234c10888b9008e2a4c43c4079802e095c444807100f1095e00b8257015e2262138c42908061b8212bc007002e230c12b88a704e2119602c887884e3005c0ec4257800e005c46982f100ca011c0aa8217013214142c485150a3e095c0cd8889088e092456c81e10002049a12bc017161507660de88988053110c2be4017800e0764014801704ae09c405380b100b22b22138c029000e076400b82570c52084403882f702ae019402380990a06141c28585870b06154c27e853b0a6215cc02c888f15ca085445182711591009e0f88026842b08542398465092301c4023839708b612421cbc071008e0e5a248c319062a0ebc163829904ce0b0a227c45b0eb1095e0ab80650492095c05380b1089e2bc212bc257089f13a436543978d8e0a7c13383af15ba0b0a12bc2f7041e011c04c85090ae2149c28385830a62140c2c3853b09fa0c0445e889d072e085412b439780e22bc4466827183e20be4013cadf004d005e0ec8017015e02c424840178052001c22786290422125c0ec8301093e10a417b815700ca011c04c85030a0e161c2c1853b1596005c17b806502ae18a410880470132141c2c18531072e13441af84030dca06f412582450f6209c21afc1cd10d9005e28d853100e20ec410a861f05f20d7c16082c5002e099c05184f1063e118422f87928c3f08440238a9310e9113e00381d9005209241ff84e90dd2125c180849f08521b9422d86eb09b6120c1afc2f90c3d08560238071076a0ec414c831304ce0b1c1614029800e00a410a82d38336016443f42158b02001c014862903b20d7c169820b8416085443642d380e207a401182c3058e0b1417c818103ca07ac24b8301093e10a417b815700ca011c26d80990a06161c27e853b004e219416980890906113c1d886250c4e0c5c43a84031169189622e845f14ea04843124629946622aa2c0c1bf10d512462d489ff1129113e26e84db05c2120c044862902421ba4372845b0dd50ffe43d81bd113900a60ec8071000e0bdc0ab8065008e0d7c014805303362b8c553809907fe0be456882c487ff0e5c1cc819b111a13a4365819b110a0bdc0328157008e2a9c04c85070b0614c444684e90f5e134426d8247048609c41ff8401092216042bc856f090621f4239844f0f410d7e03880a5015e029c0588aef03d2005405182f9112900a600382531586125c0ec8301093e10a403882f702ae019402384db0132140c2c384fd005213a41af81e503d2008c0c082c505860be431581210dd21b9422d84830dd5009e013807a8c570b1c0f580470132140c2c384fd092e127c21484db00fa219404484830c5318b4315845b0c5121963f481b90fcd0d7e274800705ee01940ab82531586011c04c85070b0614c424b81d90602127c214839709a22b8c3d7886b08061b94123824304e3011c363829f04e20d7a014c07100ca22340f281e903d6008c0c082c310d20b1c27a802900f61fe20ecc0070732231c0ec888304220bdc0ab8065008e2194008809890cb001c1cc81d91106219445081bf00b221ca432c5090ae2149c463821102ae0924274825683b30e6457d4011815e224a003c011000e01c4180830505820b1445c82c704ce076446487f380e20c1416280171621076617380b108da11bc23883f7062a279c3634007800e0bfc008846d08fa22640e888d0800f0044464800703b222243f98155162a29623f9c46f07ee004446188650da222e420d840f10f2070c46846d185ca011c53646c7808e0a6a0ecc01103b1001e00888c31192027c04e830911721b44453825d00f222240038b0d14b1001e00888c304da0b94058800700ca011c432829b07ee11ac23887f305ca026428185050b0e162429d851f0d8d219646182e50162019402385310b06141c04c87f3840a2262368c011061222e4136809d013e0b94058800700ca011c0aa80791112083c04c85030a0a141c2c385890b0614ec28f853105360fdc23584710d8f0c5416382b105920b2c0ef88af0fee07ac53c45a9815e029c3f644f1808e2aea174c1ef0af9049629d831480230e64092800709ba136c174801100e20b04162801704ea028c17080bb07ba1b2c1d886c680230ba4237846d00220e644508b1309b6121c2088a86820b041442842e980220ba41cc815700ca0b8c184830511662c4c45f8aeb016203241b08a61040a224a174c39909b60ba4236846f15fa01c41608b07058a0b1c4428a9504ce13c4243887d08222932174c09f060a2be4441401187320044092c2ff08da187c040c2ff08da11f4040408380de07a400a8af68023049426e84db0022083c174807106020c1416082c508da11bc1638023002e003c133827501460b8405d8083090e10440cf8865152d0ba6008820f024a0e640ab800700ca011c57588bf019202c417480990a06141428385870b12160c29d85150a3e14c428d81270b5211b4237847107ee298c459841b10e605e40d445a9917e0ba4058809f0142027418488b302ea1b440ee401187322bf40088071060a005c16241258732001c26d8051024a0bfc2368af71606) (ReplayFast.packedGroup 6 0xbd414b85030a0e161c2c1853b0a620c4c14c829f058e099c15f89d485430014003830706160a8444f889100b20b4e0de887085430014003830b05fa0a84451889500b20b460de887485430014003830b0c520c0c17e82e3075a019402384d109b60a84108848305a2016445087b3111e111c23986e70f42048c12280990a0e160c29886d1080213ba168c00706160bf426d8483000a18a4150821106060c1c1718065008e127c24b8429160a111c15a8099024609c4374845f0dcd0ad628385830a62140c2c3853b008e09b4368829908060d6443683bf08e618aa150c00706160014169800706160bf426d8483000a18a4181830705c6127c24b84290b02078409182710537100c312886c84e329d437141e184160a820efc1bd10d50016003800502eb02b405780b1020900ae45f88cd088e00aa082c84b13c2225203ac5150a3e14e403a402b852e127c24b827110e9001600384db020a07541248005055601c4180830305820f0401581750536224415682d103be078403981f11452118c0ff864c855b136c18782eb03de28a214dc301159505d60158007000a0c0c0828249041e136c17a82e702ea07643f981ef8f2611b20ecc24904a605ec4f082630d6905ee30f887482eb01c400383030582019408f84dd09ea2bc446689e110ae0524305402b800e001418183c1078e0f141ac8071058a09d413382c1058e0c04082820f02aa019402380990a06141c2c3858309fa14ec29885c3115a00ac448831305a207c403d4005800e001417183c502ea05ec4598a5306d20764412417b800e0414002817505c60f0412482f105ca0ab415986cf03be05ea0f0c253116a278413186bc83bf136c236846f063a22d4207848682eb0b8c1e082ed05ce22fc4f083cf10a204644604005820a083c0aa800700ca011c04c85050b12145428f8539000a05d403a88b314a60c1c41283c506d2076608588c082eb0014082820f000e05d41e2835902f6077c0ec81771166294c41241df883611bc448841103a222ea0bdc175078a22f40bd83690216233a0ecc00702ea0f041e383c506b20414107806502aa011c04c85050b12147c28185870a7609241d686e502f20784158817702f605f4234847113ee076418e86c283b32a14413417d837a070c562417b917a294c415417782aa019400b4175860e0c2c45e4005820a083c0328155008e026428385830a6214142c485390a3e14541248007075a13440ec80750f6e05d41e283590532147c28a806500060014137812703ba09444eb4175820a083c0328155008e026428285890a2a147c29c81d900ea1edc370805308b2141c2c185310a06161c29d8249000e0eb417e88bf02ea07840ee88930c4a07bc239829b062a09bc4ec40758492083c0aa806509a20e6c15a8447057207842e681df0dd20b1c000817702fa05ec0f584e5024e04d412880750afa1e9c3d5803b01251b860ec8105041e01940aa8047013214142c4851f0a2a2c1422c8497052e127c2148249041e055403284d10736111c0f086e103be00040bc817d02f6100409387ad06c5076600384db0dd60764463830b08da02043c9c46f0822121a375c6eb160918ae1e3831883b3014c082820f00ca055402380990a0e160c29885050b12147c28a85030b0e14ec1248007056a18ac36881d905320fdc16382b105960d6456d85cd03be0f140f5809d0616023c3fc46eb820a083c0328155008e026428385830a6214142c4851f0a2a140c2c3853b0492001c15a862b008e076414c82b106b207841e28179061621ea315c0470c560bf418588cc83b3011c14c8abf062504160aa800700ca04140388303058a008c0ec81e90c5b0aac54a82f505ce22343f9888483b30c0c03882c5004607a40ec45c3808e0a620ecc30307820f1c03882c504ce0b0416382ab008e2a54313852d0a62161c2c1853b0a0e0c4c04c88850fe62a9a082c007004e170c0ec8a6f05d60bc452988bf15d2278408241d98b86085c0aa800700ca011c04c85030a0e161c2c1853b0a6207640cd88830c5a22045298307103a0f141b4810b110d18b60cd804704da189c17e888510fa11cc18c8abf0531189e023862a83b3170c00381d90c4e001c31686e590e2294c183881b078a0da408588768d97225c085881e8c5b01bc26e84db03ca07a400a8181040628ac18383c50782028c041836901760f7a313c21702aa0a8658280650542189c436462b878a0d6414c462780de07a40c081c7838e2162150c26d008e026428385830a62100c36882a106b20f1417e861f837a22520ecc21700ca055402380990a0e160c298888310d6187c4408a53060e076440e461f808e09b420182a10da20d6444282fd0789170e0038027111a01bc0c383fe83b30f14064835914c1009e0aa8065008e0c2c0ec819b0836220423280270a62160c2838b010131076618583c5042607642328a5306d201e4278c88702162072232c257116622041728aff1169095e14b82ed05ce220c57f88be84270824109886c83b3055403280470132141c2c18531004e2b2c053c30b078a0d640aa806514a601e400b881c80f3136c236846f081e020c243402786160f141ac80470b862bf200bc0c914c1001e003801704ae01e401388a703b21192013c0a700ca05541248026814f029c0588af2804f234c10883011172))) (q (q (ReplayFast.packedGroup 6 0x21b42018a7d0f01001e18784db04de120c0038005008e04640cd81db056a05541b18629078a0f04239829f06b20f1c20042b584de04640cd8ae1000a0c3c26d848303b6001c03280470132140c28285870b1214ec29c82b50c5221fc23983b90bde0c5456f88a0856b09bc08c819b15c2019402380990a0a162428f85150a06161c29d8005061e136c24181db000e0ad412481e0856b2234239878d063213a41e383c11111046618784db04de120c0038297000a0194023849f092e2b0c214811901320554314829f111d046614b8497093e10a418784db0906141c2c1853102320d641e282710a820a7e239820a84e30a5c24b849f0852223c436889d113213a4201878484df001c187801702af0734103410b800a1b12001c065008e2af404c85070b0614c428285890a2a075400287df0b9204b4062800301920a64430881e800f0c3c00284db02ae066c00380590906076c085815506c618a443f830308e6081645084470f0d042e00281570336001c02c830f09b6120c0ed8ae100ca011c26880990a0a141c2c485830a2a147c298810b03c2092412582450c521ecc239878d0f0e111423086c7053e12e4137857c83c30014032812d0dba000410c81dc83b71f7c44e86db0dbe117436e410b861e136c241887f10fa2234239878d0f0e13a423088890da20c0c441400782ae0c2c00383630c4e2962003c3050616055c0cd8297000a011c24b84a1000e097411a83790216078410281c70ede076c36a41e180ca011c04c85070b0614c4287835d038e13cc15d8ad6838f22641b0881e82170a5c4448883103a09b452583610a2614dc14c4007860a0c2c0ab809d0142027c0028065008e042c55e80990a06141400385870b120fdc29d851508d62b6c2388319062a0b1c0e388c3114e0b2c12487f7025604d404641c78a0e160c2988005008e0afc450826d0a1a0a62085c3050616055c0cd800500ca011c43f888910fa08240854157852e0c3c002849f092e136c0e38483085207840aa81570c52082c239886d113214fc20183030f02111c582420b8f1a1e1c230878283c3071c1058065008e02640f085070b06146c1388a4515260d7a138c1c7041607840ea8065008e026414b8497093e10a418784db090600142c0861d037a21e4437887b0606092415a89d504e1187614b8497093e10a443687df113a100c36c4581800a0ffc0de886f09ea21ea1ffc88f09ea2272105cac3041629120f0c09f061e071c2c081e900460a5c03280470132140c2c3853b0a7e0ffc18681e10a8306f443d43ff85860b1c18a847307fd071e18581c702ae2c2a0e3c30b1616071c0ea8541149a08344364541838e0c141038b050577019402380990a0e160c29885050b1214e428185870a76001413686d105760a641fb835908d62a3c23881d706320f1c0944207837e21b20e3c09f00ca16040f481810a8214fc10381c68a83027c2c081e503d60c1402380990a0e160c298853f151e0fdc0de86d110e514fe4368529837227a2085c0990a06001c085858707ee14ec2358471063214361d9874689eb092427486de89e322041b8836909e10f3e45c888911a60c041248ac111850eee184810910450ee61368ad286bb0a64001826d01ee2092094c6df0dae0ecc36a41238336014c03284d109d2048c36f878b07720d641248243078e0f2454a87af06ba212440e80fb02de0314094436382aa055c45342bf800a042c12483b30dbd001e28385830a6214142c485150da21b1c00388a085430b8c002811f09ba29bc45a89ff13c20524576861c853705e436d86df025604b40ee844909ce0334065836284b314bc0f7c5890a7105d603882c08233011c08c415389d21d1a091c4e90775046614b8299053e099c136860b13aa231a085c0470a0a141c2c485830a2a14c414c800782aa0014032800304da04b41248afc800b001c0ba800705420014085805904b611bc2088aa304c900160028123000e0a841e0810b02f627841e7811914a6096208cc84f023222da002c2a1000a054c02c810a82a70c3c00bc4db03dd0016091800705420f041e383c506b2001414d862905d6082c5658a53002e0afc0a981bd10350afe23982eb00ca011c3fe401780ca047c5288017103d0a6e150830f0246084626d846d08de121c215840f05a62b12085c123000e0a841e28005113e294c1b4882102162292091c00705420f040028211024613d402c82bf02320a6a27ac297000e0f041e28005092e136c250846d08de104424383cf06ee2c5c44781d11151048e10882a1000a001c032804709ea18a417a85c3041614c42c185070132053c09181050a1a27840de88468a1b125c14b849f0852136c43a8483080609c227ac2a104220a5c24f849708da11bc212847d02f50afe45183cf11490a6e45189e11099084600382a107820f1c1e28359000a019402382e70536066c30f862900b221fc447821108e60c6429f85410b0614a4298850d053e0264091862485370b9c00382a107820f1c1e28359000a0194023862b0c52082c14d812301320ad415f429b892e0a5c24f8429053613d2315c0470c3d189e11a825c8c3f0b9c236846f08e210061fb84008b870bd414b83c506b2011c2e1826704da182c4ea829e8c1701c416245cd946e028a2e1c2f50c4d13d617a8a7508030a7c4f38318857f) (ReplayFast.packedGroup 6 0x209a001c26d05c6084c000830b004e0bfc0018047013e04b4099801f03d2035c068807900ce026428385830a62128c24b824109420c241bc8a39025e031402b801105320fdc34f82cb038e2a3c13181d7028205a409487f6825b0004185802705fe000c18482e3013a027c0238835107a20fc41d820900d2004400282c705920b2c1fb88390fc600f404781eb151d0496036813301a2035c092808100da04cc06880d7000204bc2238078824b01b409980d101ae042a091c00115a901f606b8133003e03440f4807c8107020c411407d800204bc03c810b088e0202003c09f0266007c0f480d101ae0004097807d0606001c0ac882b104a111c40e4007954e000409780c50246001c201810b9056040440940c581620b8c00280818102209203ec0d70946125c1208297093e10a404f8133003e07a455380d1018a008451c813501620c3c1718001025e011c2508027061a0de416182c7024a042c3b980670132140c2c384fd0a760c5418983c7079204a40eb807d025a116c42b81410ff104b63c283b30ed9049641481011021042e55380b1000204bc023810b0246019c04c85030a0e161c2c1853b0a620c4c24883af14c220aa091c88d080621aa085c297092e127c2148aa70162011c09180670215048e44684e90d65042e04c85030a0e161c2c1853b0a620e5a03cc079103904162518497047606ca066c101101d032e41d80d70266208c06880838202202a040c1011019015e000830b004e0c14171809f00ae20f446180d7026620940628acc80f304044024057800204bc1588010804f05640ae882901ae2102008c069008e001404c83f70a0611ac2c3847102490016023806909f21b42000c0050002029405780b1004e16a444a806b13fe004402b8a33019a224417d8083021621f202bc2ff0b99009e0028001015e02c401380ad020a223c44e81531131009e01382ff000202c405780cb111e092400280a50b5201ac2e480a2804f0004001c0b1015e2252000c003004e0004519805900f206f45454001804e000c02b825b000228843f9826513c2295c44982ef11310006000800305c6225400b82d0804f000c002802701020bdc091812d04921b6c36f846311a6278413186b8825b000c04082f700022aac31488a706020bd41504081804e000c171812d030e014c20d87f30102227c17688a081030b8c23687f3000a092404086db0b960abc05183210d99061e002817d9572097c34f412d804e000c1718001000a128c24b88a3002e092409688b5060222fc1778a8504821a5a096c00305c6005c00082f303b22322013c003000200142518497004e0bdc091812d05ea0bc4573806f030e068c4f082a104c6294c120869e825b128c24b888d11a601bc0c389e104c608e434f412380060bdc00088cd11920bd417882a1060222fa03cc5ab1139009e001807910fe048c54a82ab05de009c44441238c5a095a03cc2e3160e01e423240cb81962252001c1cd0005001e546887a8007000c0038059040d033602c886d113a127c24b84db052e100c21487810db206e44f481d5088e075c449865713fe07fa003c0030002225417f8a211136001c57a81c310d9001e14b8b170212207a001c001112a001c001889105f60014066889907fe032e041887c8007223c0aa8065008e001c44e82170132141c2c1853100020014065819b0005032e44e889504e20bf42e14007911e0554000889505fe001c0cd800315e9001e000889505fe223c0aa87b1000a019402384d1042621b404c85050b12145428f8007112213dc03c80cd10fa1f7c14d8898800f223c0aa8001112a0a5c57f8003800621f2000c30f00020b8c17382eb05ca28a41568210800307340038001019601645228acb10da14a41808893000a042e223874281970c3c26d80010906001c00280cb0216048c0cd817d025a11cc08c86dd079e092427883c4825b0004091819b15c201940238005000e0c3c26d8483019605f40aa80990a0a162428f8515023e076a091c0cb025a0004065830f09b6120c0038005024604640de86e510f1048e00085410195042e065830f09b600042418007000a042c0cd8ae102fa0554091417d8c52227c43f847306020812091c065008e026428485710aa214142c4851f0a2a066c04e830f09b600042418007000a047c0be8307079e048c0edc88d144a07820bec8bd110211cc12486dc8217032c085812d837a21ba085c005000e000418784db0906042c18381bd10f621e408cc47309d21e32085c49f092e22f4214829e81970c3c26d80010906001406581da819b0f141b883690d95032e037818710da07542944001800e0c3c000825d0196005c11a83ba8197032c105821081972244184841b04210006003830f000a019402384d10232042c0cd8017158e0c2c182830906c61ed445988b9113e220404c82490a0a1b6c36f85890892139c28a851f025a000406680cb05d20772085c007061e0464105810b10de05f4237410b83be092408541df861e001c08c820b03be01e4565420b86120b4a08cc459000a019402384d109b6223c44887b102aa0c0418480791126106c43e87df10da084c36d86df02fa026422484690db2141424384b70b1210ac20285150ace04b42c780cd019615fa003c30f000a127c24b84db052e09bc241800700b22914214829f0416)) (q (ReplayFast.packedGroup 6 0x2e405182ff07ba048c43a8847015e21e2091c10b036a219a087c0010f8a1f1a056c00109ba1f2c425889901720e6405182ff07ba02b444a40c796121fa204bc097018d02f6131886b012e02f2003c4a3092e001c44182490472097c3494105800227ac3e9405b9106224c26d8b0e800f001c02d89e1020a048c0878127006227ea093c9e1000219540be410f8492084c0aa806509b607fc08781f1015219242d3864b07320acc43c809902f21482091c9e1023104164f0810480b7001c17f821302aa0194000826302461f1c435886d108e013c06082490166171c35e86b905660e6404c88790a060f042c383c70a2e058c09b813910061fa401c805a8247001c025809704c6048c092c2490d69048e17f83c1078e098c109887d109202cc0be86b502aa019425184970242058c28c85710a12026415984650d42294c12040cd8096137426d81ff0292033409181250c8a2924544412580022c243dd41238492212c3f681390c1103360aa806510fa1fac42481390152058c30b86150a320acc3fd40978096098c109815500ca029c0668249023205f41cc885501661af415980968233042c44c40cd80e60c3c577817c814f137426d81ff0292029c12480cd0d720e6458487f6819b212c3f6889902720e6430740a78fd6212444480a182720e6430a409580021f2432a82490d71001e05080a710d6092404a800710da21ac43a84dd09b607fc16e87e9059607c432340c7821621e2053c0a1012a031c00380a6816f0b943f840a786160f141ac83ad0096084c26e84db03fe0b740538249016e22543fa81f10c9619241588646816f012c0aa806505ca03343f680b7013205dc28387e10b06197454140cd849202fc02782cb0c8e07c40f98a3d10b9029e18583c506b2084c0aa806510fa1fac44280a905ca026405385071102160c32e40c78096084c0aa80cd020a09240bc810b11920b9405f8065113202dc04c85050b12145428f81dd03d629dc3ff81351022031c093410582162222066c4dd09b607fc16e80cd0492043c0828895119207c41cc8648821f1fdc085c39902f9041616586470d9a07c41cc8898819b128c24b87eb111222141cc82cb04721aba04ac0a1009e2a0404a40cb8172012c0aa8065017a09240bc80cd0a0a162428a851f03ba07ac53b80cb026a04ac09380c915d5033605a889510a623240598a5e816b0b9404c80b7016a212a065c0b914e502f626e83dd1092222444280af873202b61e4870e812b098c26e84a3092e136c16e8149012a0c2c041c3c1078a0f7c1b58241010502560568249012a0e6435c40ad89ba0f743f588491112221416583c90dfd0286109815500ca00043e387d50f921f2c02580b705ca025e04c85090ae2149c0aa825480230e6427a80108107137426d82dd0292025c1248082812f221442487eb059604e430340958fee2154464813905961832041c6990d2e0ac434a4081848e090c272857c80cf091c121839b005313940144057914e213426e83dd11460f243be401191a6137400840478032028a008c3dd00222332013c9e30b71004612484f50dae0f2442b4007806227d2001c30b002d00060ab81090006097411a800102262ac2001c001000628b2002c2e305da106c44f40038002011c001807106020014029819b00f2001c0088095012e05440138303078a0f0430582c1019a0d6413382c701ae20d441d8845105a0f4c14c883f0a5a27940414011860201c41558001008e125c26d84a1002228a427b883b152a02bc06b813300ce008416282c305c60be418182c7013222d424181a306f2140c239811909d2161c3bc853b075e0c5a008c071008e020402b8133015a008406882c505860b8c17c8303058e02f408580110132019c031881d11121fac0a085ec8023140c2c3853b0022020e239831480af00040238835102a295442280af05ea026428185070a16161c2c185530a7614c42b980570c16099c14c835906c20f1442040818002011c06b883514aa211405782f50132140c283850b0b0e160c2a9853b0a6215cc02b860b0042099c46240578002211417a8835015e136c17c8303107e120c42082150231001e02983051622005a002c003060201c400080cb0006001418080710946125c250808101ae04cc1208021058a001c17c8303104e2334464837909d20d84358400580020c1430580210996015a001c003000a066c092812280fb224c43e844711390016001808100da01f2001c001000600140418053002e106c41d806d147204cc05180d1014102f640f8101100d020e0018005010201b406b8a390266004c06884db08de11b405180a1090e103c04140a189ba02f2002c00309ba02840368a390266004c0688005002e028c05ec0c3017a0532002c003000a0282066c001092e12840ac8151004e205c1e283c1018b0f441bb40ad815a02bc52e85a8800b01b4099801314720a5c24f849708de11b405183f7084a029423e80050782059c0874005842600040138b0505da00140bd40a18006000441a808108de10440e888428103000402bc835037a20c2001c09f061204b406b813301a2020c04f812d0266007c0f4807901a2035c000830b004e0bfc0508003020a0fdc208805680f32af4563887c80af031446581d11129000e04f812d0266034406b82ff0022000c0404011819a) (ReplayFast.packedGroup 6 0xcf2096c4d309d904ae25683ee825312b41f841278b0a15a2092c5850abd048e2958522823f15642ab41198ab2153a087c5590a91042e2bc856e820b15e42b040ff8b3615aa07ec59b0ac903ee2cb84d881af165426c40d18b261362066c4bd0315024e0358092811f01ac04740cb896a08b2063c0530359030603882c2817b014c0d840b980a606ba05bc06f03cd0186259835080ab0154153404f809e0182046c06b0119022e035808a812301ac04840b580a203f2059c05101f502be2598356815b12cc1a940a989660d3a053c4b306a9028625a822a813312d411740978962132204ac4b10999020e036813081030154154407980aa0a9203bc06f03d101d613d8a0080cf00043ee406580021f6202fc0010fad017600087d080b700043e7405780021f2a025c0010f9100b600087c6805700043e1402780021eea00bc0010f81005600087cc802700043ed4011828602ec035808d0116274c0b74007800e04e409b8946800f256409d8962800b00d44fa40038002128c24b84db0006047c06b825f047608a400287d3009e1a4c003819b1106075c3208a8103fd001e002881911250016001811f0946125c06b823b045201b40008069002a050451c8133026a04fc00f8013000e2acc3e6888f0fde202402480bf015200b4008819b10fe111c0f8862900ee01940028501014606cc44f858306160fdc2988a69114d004600880078006047c251849701ae08ec114825f002a009c0a084dd09b6001c16e802b05bd0056001801700060054027806d09ba28e409980d1143e0532013c069147204fc09a814101ae00043e587bf15221eec3de820900920564016802700ee13fc2c48505016e02643ea82ef13c21f62013c00103d607c455487c8802f035c00087bf0f862a6c07f87bc800f001c34f4015806601b426e8ab4800f0ac434e4003800e066c0018027002a000400b87c0802b066c41b882d02a220cc1078835016600043e08a99106a019441d804d033620cc52a882f03da2a3c0e484111085000e0018007002a00043e6801780a6005a001c015000e014c001801784be05b45388a1c8007005c1248015000e066c025825f0d72000432a89f30005012e00087cb0fa6136c3ee804b13c2120c02d4017800e066c00a825f00021f2400b8a7102d9005e000819b0f9202fc5324015800e066c52a80530002136c00a87cd1142223c43f80170c52111c02b80c100ba00cc01a803114e207f454487e50c01015e00a88a1000e066c43f8a55002e18a4223888f04c6136c24188a308e61c9200bc88f109a02cc0a7819b00f20194002889f009a09b404c85070b0614c400b82ff154a11ba00bc005109a053c44780b3033601e4032889f009a026428485710aa221fc3d984dd09a2228c00b830b07ba229c1cc83c900ae1b5c1db8449048a092c1ad401584c6001c0cd800100be00543e9405f800e098c03a808100be019c12480970182299203ec17f033d019e06082630336014c446807d10921ebc26e84d10292020c3f5405f800e098c03a819b0102019c124809700a6017a033c4db0906134443e888d0f5e2214239872b0e4a1c4c03386be8103001c13180750336014c04082ff018211b423e80950492277404bc4dd09b600cc0188a71006e1f9416f860f0c220ac4306409590fa222c0e48a3d10b50206003826300ea066c0298017013a0c2c053807d8062017203ac19b000204943e440658612106a003c0070cb100ae01b89de800f001c008c88f037621ba003c00709b6004401589e10906128c24b825f146208e435186a108ba1a9202dc0010f921f541248447155d00ae00384a3092e097c01588c7118613a411c86a48057097c00384a3092e025c08587b9047200aa025c0010f92195427a87d880571a7c1cd84d101021a82008c00100221f4c01580010fa6098c00ac05b006202e4082401184c6001c008807500fa005402588570f52128c24b84d100ca294c120869f0d420e6c040c4430d260204352406590ae1ea4423849f092e1344214884f08061c4435d872300ce1c7a025c2130002012c52387c680970254523815500ca02cc02582f10132141c2c18531000202841e2835902ee1efc5298a6b0fa10286037800105fa07940f58524812b000452387dc80fb098c003807d148e025204bc10b11a5025600087dd0caa1f64274871680fb098c26e814900fa042c42a407d89a201f408587b90fee020e09c86150c12186c033861680fb234c05087f880eb00043e5802b948e0052014c04b0351005603784db14760792008c263000e01f4523800704c6005426e84db03fe052401480c70022098c109802b05fa0f041e380cc8057001c131801509ba052401482490d7200442518497010605e402582490426055403282e3060e01d42c48505016a00ac45a40758492019428f807503ba07c43fc402989b607fc268888d0f5e21243f581390c2a17fc304861b0c2e0e6c1268247005101f600087dd0f92111c12486bc8023001c13180bd012e029c04a82130196004443c401580fa1f7c35e4007800e01bc0f48181015e136c003806f03ca07a40c08203015a02ec00a80a3061604640be83990ca502b6003806f03d2060405680af90e6224c0da8862815b001c26d806f03ca07a40c08203002a0004056830b014602e408787ca815b098c26e80ad021e)))) (q (q (q (ReplayFast.packedGroup 6 0x7de0eb81f6804f015c10d80268847256c4cb81f1132105ce04d8172883701c420d432d865a1ce215bc05700060adc521421b945e086c0f8804a857f0afc089810311e50a761e0829c8843124c0a4441b84ea009215bca2f056d0d4e0538307895202820e1c30700a9054610e815082ef05dc0b641bd838606f4242432f865e0d4c3b2441989860ffc2554415847a036e06d84aa85e71314179440f81c20092203c21f044200921ffc22307fd10061b683670955027604e846e87ff089401243f387661dc215dc2bb0e6d0e7e262833b044a12aa13ec08904f90b1e1c1839e846f1ae41da86b682cf08dc0e981cf0382242a069c0d301aa12aa055c3ab01550536163875a80ff059c051807f029904ce4e7813286ff1cdc1bf873c82bb27e40ae82bd0ad90f7600c83dc87e3130421043ef893a284a1f3c2890e610f7600480f306d504c6098858a865f0cbc198876287a7130425582c387d20b0a1adc35b00490f4614580a6879f010c1488023033d01ee144813f00f50f3619c822c87970bf403d43c9870e0252109c21314290f1e22e84330266273c13843c587560d721ddc0a1007e01f20aac3e502a90ee6059823c825704e417e812a876f061c1484313895a0c4a1d6c0dd06f604da1cfc3810e650e761bf873a823f047c1e5439b867212aa098c54b0261047e08f857a811f051c0a580bb011d0d8626a836085770e0c3a4424180d601c404d809f048108563a4821505761d8a1cbc3110cd10dce1b8868d075e1a221b8c3b307621a0a1b5c06d00d6052a0b9c17302910da626b84d50f110c2618482de82330ac408c436388560a5a1b0c4d309ae1e2a1afc161062d0d76228819a86b7130c1f584aa86af0ed41d8877486ab114c241412f825604bc2b14353865a1dc21a8c0bb01150d3e1288630867f0e8c19f413f827e158a1a1c3b302650d06261823c840f12bc103433f863a0f6a19ec03b01250c6624e809682a70f9c230815285f300ec046413f821e04fa175c2f905d50c5e1d98554862713541f28a02861f12ec214430d849e180a184c60b05f20b82182c4cb02950c0e19c80248603008400780f285ff06dc20342fd821e158a17dc0c306510bde182846c841b083430542f588ba11843a842f3867612aa178c0cf04790bbe3ca83b10f110bae182848285a30b443ab412d88be04b210ac37d0e7905361d2814c82b710b410a401189b60042024c15b0091046622e8118834b12cc0d242ad87560ab2174c42d042d0b8e02182908417138410542d58716284a0bcc17f017900a60bc802880f70a2403d4115822a2392169c2d1089e1d52168c45f08ba1d3a163c4310ea50b163b482890ebd06060c0819e85870fac012404f817e013a160c189017100f601e808a857f23b4084895e85770dfc1c0876685730e9c05341eb875207aa15bcacf00950ad649b82cd11c50ace252849906ed0abe213849908450ab622a808905c10506136814080a316fc2d784bf00a10aae08688ee8553041c47242a791de040c47342a5822e044c084895c80a712fc04b405180a6014410e823c8543281402a42838826288a063c189018d083619c8283095500a61068028853f12d44f6414d82922a6c0a6404780a2011c05941a58666054626284aa82570f94095411987620464247848b02a606940994119876204640a8429d898a0dca0a8c3b102a10a6e12e825e85330a644a982c9129d0a6616582cd12f50a5e25d8096852b0e24102428f851204aa097c10f025d09f61d582dc848f01ac037824684df01ac036826e84f70e841c281ea84f306542db427187ca04a2137c3a502d20522131c38304af0cbc09b425580d601bc0368955130e07c44c4424b881212aa123c45303fd090e06881050255090619482dc83cf079c2c84207840e04ba0c7c55d09f61234094418d831a063c255412d896e04b211fc021045a27340774237846e249c0df89a6846f073c0dd81cd122d01ee1f2807a845f010c012422d87d2130c255422b813a11b208cc1190b421534085845d02a61224099422984a62ada10bc3e3025108561f1845f0252101c07ec0fd0ab5084e1e6811f0b4108461d084e281eb0e8405440f181ea002c078420f88ba04b2105c0a90936284a104c28f001e0a52103c10f01ad081625e8a128407150c2ae812b091e04ba0fcc4c5047507ae199806083d312d427141e78a8a04da0b3c1670145079607480ca83c303a404c41df80d629ea0eec03d011905760ba860b04ea27ba07bc5990a5d0126024836102ba144407b414d874a0532055c45505bd018e0ce819f043e0282017c0ab005e0b3c03141db882a106425541d9874e286a0e8c3a909c5072613f827d0955071e1d182d683870bec02a41bd861201520dcc21d140d06d600489ea83670e9c27141b184d2053a0d7c187052506b623f84e28353008c14841a38306067a0cdc4b109c5062e061816e830f09e413b84aa82fb00ec0fc82d5011d05ee0618324802300e400841778166131411c416d846e127411f416389a613ba0aec2ef14d105661d58a0882af0ea45064001800219520aac4d50899054e26a844a82a3135c1ce407b895a0fca031c06300f50136026829c80d301a415c414f809a0a6207bc04901ed050603482b6827f12bc1a14139895e0d0209bc4af067d04ce26984ea8263135c1cf412f895e) (ReplayFast.packedGroup 6 0x138e24383b1076a1cea085c45d02150e8e1d1829e899b133432f4243895a090a212c04309b10b3e19983d28597029c2128337066a06640cb802485931044204846281ef03dc08482b585960ad416482cf11c1137e49d810912fd08b620680ca80a30144116428180a20a02107c051041d120602884808607014418142c380a20b0a1e9c05107a50ff602883fc86b701441ad422f80a208ba20cc05108310fce02883f28837014420d440780a2101a03fc05100fd08fe028823e83bf01440ef40a380a2028a012c0510049136602889cc89a31d6c39884af09a21d2226bc61304a2193a26ac38d0b19134618889be899b093431843ad8b1a0eb450c44c994ce0992257c73707ce1d3212cc2590e79103e02880e5081d036606c80b285970b2c46f405180a2178a212c4250195079607481e50952018224cc25d04c104c61278130889b11440f44145828a0992212c4a9014d02be07480ae87f303a4183844c87b706ec47f439d88a607a21bbc3a107b50dce3a9842f0e990c064d181bf123d031e253849d094612a40638424815f0ea405742f386e60e7434540bf817e0992159c75b08661d3214cc00504c90a06262837705661284254820e845b2734053420f845a0bca0d8c281041d03de14c830112a20b3c4be402f836203dc017439d8d220ed434242dd87620ebc39f42c7832a18fa147c3f9054d09661c08748829f0e741634141828209640a7413f851204fc147403d85ba00f416b449381121154184444580121112248c06b03f5123619980f488eb1c14230870688b311d438c4343893a125425184a9031906ce25981b285db0d5c3c742e789720d0a0a0c2ed028106c617381b087a30e9c1e840279482009a0e3c451038d02360a1808c882b0ccc22c423f803a08fa112c2250829054625a8150890f1ce43a383b30e81077605d81dc890300fc50b447582c2185a0c8c1ab0321079e25781e682630484098445b8976284a1cec39d0f3611843cf439d88ba117c3cc42c78f3a1e9422d87a283eb0b1c1ce873483db0d2c0fa407380e607b44a54427884e18c2221c2c10479109e0dc864287df0fbc50342cb925a0b2c4954301853225e20fac04106020a4a039c07303da25cc0fa8976883b072403c440d801a007c07743fd81ca0384161409181760242095c28902550c0e06a830286b70874107835a811b02ec01cc03901190fee1ab87968787007c005819e86db0c4423a435d874e0d721b5c45113a10d8e2298486851b0a3415c4327884e06e2174c021001e03b215fc533078507c624d84a90475045e08b81f084fb066407580ca823b115413e4115857e043408e811485c30d9c1b68188854f251415381cd11ad0aae19383a30651036e20b841d0955036606c80da845f061c11742a7928a071454c8942818b03141bc424b881a092a152ca07143207ce01f80ee83e307c447c810912dd07c608e82aa83db07c40f981ed129907c64a481f112e907be1708045075603c209ec5fd01be18d2034c2c9027a111c29e81ef00d104f616482e882230a9408882a6826b03a41d4836a800f16d42d185b10b760ac4038806b00da001c09a8983027a255a09ac07100d601b40038960819302cc11d4095819217c406481350b4a02542f985cf06c617441fd85ad0536093450c80dd01d217ac2578263021e135c06b43fb8192091c2214363819216f209ac0c9012a17cc04f809b00da04d40b0816f0bf60f041d889850242173a064c0c9003a0064004801b06c60a821fcc1f303e2259a04ac0c9013e007421585e5012a01e21c3c45513b5092604f838b070e0ef2064c1d3019106d61fd81b511b207b446e41b583e207cc47f40c98192026c0da40c9819210ac02985e48193032412485c5003602f404f806f08de0fe423f83fd0b8111fe484844712310fe600d80bd00e20fe42e044438bea10cc2fc40c986c61792024c0c900910fee46d88fd03ea246a124c3fb06c601b447b8249088617c42e7825b024209bc2d2424980da23dc037891d125209242e743fb8bba0fec2f24443813e0f0403688f700e2110c2f843fb8856025c04f801b097e11bc05e893507f6243a23ec453033510a6214843c88e71a3c0ca863a88d3291c0ff43f188820fc20e8c4b303a1119621480c7046212aa231c4b3047a10540d280b283ef09340fb41a9801a06a2179c2f30049116613d83a1070a113e02080a886170c2c236444d8752029a0e3c31d038d112e12486d287f3112c4d583f91365112e1fe83fb1385045e0838117023623ca224c4b30421111600e8290888724cc1cc8930886328e400b42a9801610c2088c11102be0a94154443180420a42216c19d00fa109e10e803f01410ffe38e81610c350c6622981fc862b033c05a42e985ca0c52136c319140d086e0748a18841f12d410d41d5954204b20d3caa1041d055612981a7047104b609689cf05d1042e1f2810502160554094414f85da09b40a741b388a206ca0aac155032607540fe438988a612020c6c18d00ed056e25b815a8023137c0084095897a0252055c08901550b6e06780b2847f008c11f42d985b6138416c418f895a063a04ac3890129088611080a087e7030c54f420180ee08020b9c06d00d605ca16fc06b00e20b7a179c3ff05e50e6e261842486af0d5c1f9877e86730ce4142422d898a0e6a10dc21d0459)) (q (ReplayFast.packedGroup 6 0x12d40c58264807701e450780110076025c24b835d00c6099427c848480c70994299817a807701e450780750582020403c807507860634008808d098e12d41df82dd00ca018c160806506ba03045078471033e0c7c075803b02f20d4c0f180b1816202740ab8264816302c448a82b51266100c49f40b1837e26b44d489b5135e26e44d08269016201a2031c00d03060d1c031418d941e0044132825f0a6602cc0bd8a23150e0d7203cc18d03f607540a6843700f107ee1c981d5831a064c21d80530d521ab435381d50d5506360c6845b0566110403c418d80ea0e4c25d84a704bd0236021834b00c501d603a8099140e063422a8265011a0d0c0fd418d940e127425184a9096a06340fe4075802201d40ff821108a609942248321092e0b5421e421180ea10ec511816683ff01d40ff843b01460e4c029830083ff114c132816f0186027424141dd84b211ac0e3c9cb018f0b4c16840a3899e0dcc03cc25905ba0efc4e44075802201e40388075018e071c229826505d605ac05141c78332065c03884f3004209d426c80f5071611041598013054a289c14240c780f200440cb819900e213cc13a822d04ca136c270829680f306640cb8011096a01e4123845304ca136419080c7089205ac251807705f2028414581c6818f114c299816f03be030c0ff8a4109060d0c12540798332065c008826d03ba136c22a8265088a0aa414884d9054a09cc5138079018e116c22082af07e60c2c1bb40c787160d2c22080c680f309b40ee801109b6066422a82a9032e111426c82a5144e01e422d844102cd01e613681dd08aa004426d81990552065c22284d9054a289c1488273051a0e4c03c830e83bb065c00884b504ba084413284a31482028403581dd05170a2c27442cb869a0a2c12084e884db06640cb8011096a09b426d84e108aa099414b835301c6089c165820b01ea113c220849b066a1074502846d083d0b2e00884e106a6136c1c580e3068e13942f282a4852f06640cb84b502de026c14682cb09b2089c05484ab09760e4a136c197002212d412e83a10422099412f84a1148222c403b80f505f20f6416b425d832e08b6132853303be01dc0ff40ad860e02b20cdc1f509e1004612e84790021034e533809880230974008826d088d004612e8011017b0fbc2234011852e097411680b705ee06e40698391086a066c04c80bd0022109c24381b485ef09740dc8498852f097406983190686281a12ec29904ba0a5c17b84cf03e6087427242f787220fa404b429784ba099419080d284bb097414b82f703e6089c08a429784ba099406984b508a60f541bf843d00be07a4192835508120a5c272432587ae030c299815906490f5612e84fc83170f5c0c5425d81a60e4421a825f092a09720cdc391071a0f540f984a303350c86123832089ff00fc0d1440388061cba278c4f1037606fc49144f1922607344d244eb87de13921f4c49d03e5041e4c6810712fd034e06983e9088f06e427243e98532034c17b837f0722111c15984de85ef02d410e83de850b0fa415782f70509138e272847f843a130c275447989920262223c0d3088110760e48a0508390a5e25a847881a7033c069829700a6025c24e8a07060305e40b341c1860213c40e0847e8603074c0df83011376111c4d84487839a072c0df898e81a7034c17ac1b90535012647888f512062414024890685bb138c24382dd0e95034e25a843b0976097c280819905ea102420884ff05b603bc54380d28a0312ec25342f58876097c17a84ff9432097217ac4bb04be0bd411382db14690bd625a8a270816016450c80d304410b4e16982f488ff11fc48844fd8b1a0a6a27dc02704bd01060208043013113c649c891f088e2502164ca4f13d603ac04c42618696087e145821e819f2a7454c809880f312ec14b822b02de0984253825d096a06e450c8327043a08fc067823d032e0d1c07182c9140a01e42058464894f13b412e44958372087425f8a2309d50a3625383e9051911e650c82210986034a17ac2f50eb9047e08f8478882f0c2c23243df940e028401f89f0867f105c11e431f864e067c0dc42d185a21d620aec31d02ba0cfa045c7ff01160c7c1ef441b80d607fa10fc21f01410476156841b0239037e06f8602843f12a410f43d188a22842119c49d046507961d481e486b70cd41e84315806229c2172c4db040100c60058a3909ba00c4019830480d30b9403442a5896a0d6a110c21d054902d618a8221016907ae07481ea876f12d413e83b6880f12d4199827b082a038c1e9428d87d613c2106c1df041a0b6210fc21f09d20a3420341a78b3a069a063c0a1092a031a27cc53308dd13de503809901ca101a27ac407081e02820f9ca0701420f0c0f9422d843e08b217cc2f903f912ce22a81d8859f12cc16744f3880e13c627480a0869f0d3c301438981a603ba1b1c4a708850be617c81fe86430e241f9836286370c8418d80a289df0cac1cf42c18046003c0cf41f183e20b02276c21d037210b427544198966136420c4233895208cc1bc423f801e08fa275c23d019f087405980cf014113a607584e8889f0e8425283e9089e0a4407a444f889e01821dac4a506de0e6a198c25b047104c619883b502611036152840d01f20a02274c0e30049139e11283b886db11741b6448d870a1232272c29b0df5) (ReplayFast.packedGroup 6 0x2c612d8002815f04b40aa815a815b096c0fc408d811a194203cc0790c3101ce03981010369028e05186508153041c086811b12e1028e12686c081430f8c20280fd0251023e265808e8133079c049c25706590236128861880f3058438d4039895a280a008c35707f60bb41d7877a800b00440028264802300e453f829b007228640468039053628640498011028a0e72008c29b14320044262821d064e06e425a8079040a01f427f8367047901e614d8011098a0c9c10e8039043612d450c81b905760e5403c807d09fe08f41da80a280f3004414d84c5012600e450c821d064e06e425a819f00fa13fc0c2823d06de01e40a281e881270a6c50c80dd0372064c00884c50072086c10e8327096a02640d7809300e202ac2f2820506f6174c2ed85d500f6177a049c29b043a004401c821b096a026403a83cd0876014c049409985360c9c10e8011098a00e410d84b5143206e427f807d094a08f4200836f0b1a11041cd809388d60aec1ca8441029a071a046c265028613ea021c395008501d627b8197033213d201cc011011a0a5404c84a30142024c030826500ea29040b5843d0072077c2338aac8127024c04cc08d0022026450c832704ca02a4262821d096a0e8c056822107be0cec06280b1088502b61db848c815302640dc8011098a0874054842d047902a600881b9098a087419384b507be0ccc0d14099811a004414a84e4811b02340498265148202ec0b740938946028452d84fa80c31104030408d802212d404684bd019a025c14d81b914320c9c10e80a8811b023400884e514320c9c04980ad048e01d40d98099087902b627281b90126065c04684550022131410e8327143212d405781af015a0c0c04c83df088502b603580ad0481026626280b1013102be27281b9012611040cb808d08aa004410e8a19074e069416582df051a02ba049c01109ca286404981b8815b01c404d809f05560b62046c011096a0a6c0dc8a19064e0874262808d019a014c054c38907be08f42058a22811b004414d84c5043a0c9c50c81b9011a12d405481c9015a02d40e1839507120f7c1ba40b58022023414d81b914320c9c05480ad098a02c610e84b507120f7c19f40ad843a131425a81c90666038c0c18481054201bc038844101b6076c0e085de81530a6c1938a19002202a4046829b0372004405684c5096a0ccc0c1843f015f02e40b340ad80220a6c1938a19011a02a410e81a5051a175c2ef85e10bce174c08c85d8815303bc00c8098811b004425a808d097a0334507829b043a08841ef833b0885024e10e809303e5026610e84b5072a1032049c4c5096a0ccc27f408d84ca004425a816f013602341ca833309ca06e450c821d098a06940c18349051a0fb41ce82c0811b097c132816f013614cc00884b509ca06e450c8327043a131404689f101f208d41998463090209fc14e408d898a08f40bf828106060a0c0e480db037901861598012808707ac15d805e8077130420b8378800b001406940118076004414c809880771324008c0110076010c049813504c20fe2021c01114fe004401d838d075203a41fc81e101420aa425181e904ca05940be8304807700440218a7f1426127405080e903ea163405a845b007602ba021c011015a01840548a7f04b2017c2238043011a00ec149801d004209dc2728a19054a053416d84de815304d4074821e80c302b400880a9041211140d480e903ca109403040af88d6031c49e8109130102b60088a7f088e023400880ad015e0dfc02f83ab053e00ec15984e503ba10b423f40ad802229fc00880af06fe00ec19184d0811b00ec22040638eb61cc418887488077018c008803b011a024c054813501d2078413080a1079e128c23e408d80220e441c9808d026a0982046c0e9075205a40a382a9099500ee03180110076284c24b849d078a028407482088077018c008808d015a03a40f2803b00c102b6031837f0412017c22640a987520eac104406380c600441fc809394fe0e32031c0630022133c1fc807501261394267837f085a11fc051c373127606fc4db409380c6133c2234063811a00441fc8a7f03ea017c1ce80bd00c6283c2c681790335018e272832700c5023600883a9074a0e340468a19016a0452046c145002100ee2508335008606cc1484011802200ec05f82c880830104038827509e501d6190826480c701f423f843c807701d40dc80990022018c01d407988f610a201dc011007601d450384a901ea0e2c2234075853601e4008803b00ea286452d808d06960f3c228815c811b00ec03a8011011a03d424d84ec811b004401d838b00ea10b423f8081887a059a03cc29b002201d403c808d0b1a1104040408d8696286414d4079802200ec03a807901ea126c50984e501ea126c25284a107420d4c11380eb096a01f42734079802201e401d838b09c901e603c8011007601d41c58081856610b423f846b018e26ec0df894080f3004401d838b0881018e1a584ea80770bd403c801100760e4c12c805f036601d41e78081002200ec1c98075015a018c051408180f2004401d839304b2017c0d9807505820b8c01d843d00ea00441c980ad00c703ac03e84e2807701e4507847100ea004401d8a130b1a126c24b849d02f20b041ae80a1010203ac14880930302082c05489fd0182018c16e80b080c7))) (q (q (ReplayFast.packedGroup 6 0x244f5807100d601b41948023075205240a581ed068e02dc01982dd005e0082011c09f0136011c00c800901da05bc088400b897e002c04b842b14260e2c1bd82950046001450c80dd0372064c016804d0a8e0414024404d81260eb2024c2710ded00b600286ec8047198c005802314fe00a61b084bf14260dec14a81090051008e00584bf14260e2c14a84ad0cca29fc0114029895a035c08780df0131008e1b0867f0d02181433081310cf9002e02480050de6008c0248a19037200140c980dd0016014c21a842b00521bdc378827105fa098a014c7050e0e1c2c3818475096e09c41d881328017002c024802309aa12fc09780970372065c0cc8a1906060d640678005023a0ff403a815104ce0a8c02e807700961be41fb804d0a6a1474014802d0822019c37b845d0df900d621984b708be00d42bb8477038a029a024c6630016008c25f80491426025c21a842b06f609940278051041219ac339866907c60a2409f8113124207140dd813514462432028c45306360d5404e8a3e8093198c011800b0cf619dc2c6837b00a610ac024866b02120154143828900a219a202ac2030cea02c40d34051815602241d582ad01a60af417d84208093134c25680d10cd60124144866908aa042c33a4049840e123c12140238016012410e8a1901d2008c028821d097e014c066843500190146024821b000a05c400580cf0962087407484bf143206e40c9802300a208fc218802b00ee025c06683ff08b2012c21583bf0626091411b806480a312fc21d83c9001901260248663097e025c21a8a1306f619ec33780cd04ca057c12f825306e2084c25b84b90d0d01260058663006719dc33d866f00a610ac2c6837b019a00cc33684b907660f1c33a4033895a0714019804908aa0e5c179811e80930efc1b8810903a202140244033806619b2024ca0b00c900ce1d984b909a60c5c1148162803f08740dc8a1901ca038403e83b88017002c379800b003e00cc10e81f3043a12fc0dc8a1901ca00ee03e83308067002c00f84bf14260dec256821b019a0d8437e86ef09ae0d7c309401f8016198a006c0b905e20ee2005c00504ca00cc507800b033a12c4027801f019a04e452184ef007603dc05c800d007a03cc007403b833a097c11a80f6803f1634029804f141e067421584bf09620e341d4803b14860f1406c811501ee02e400f800d03120d1c047403b88e60b1c0ca863d0cea18dc25b8461006a167c173403384ca0674029842b0b1a12c402780330876097c07b84110826102c11a805900760d940228675099a0c4a022c473058e06540e281cb0c720ec449240338b1a00cc1c6403d8226040c478401f897e12c400f80b9044900ce13280530b1a10ec00583a9033a12fc258804f04be03dc0d584110826102c02c846503a2014422b4025897e12c40f8816c8017002c132402193320734483400b833a1634258804f0a6628bc0058a0f004a0e34078835903be03dc04180b91486003401182e1052601540b780c3004201cc09e4025941e11c451785330b1a013c0af834f033a0dec066846f06c20afc0b780a501860f440ba80f7007a02e40d482dd026a267c4ce899b00d2264a007c967039a23a2005c00b009e067407b400b8b1a002c1c6819d145e014c21d80330a660bec02784130816020c52183610a660d3c029842b097e12c41fa8287001e115c12f82310419003e1cf80f1001e0124022817506720092041c0f1032a07140e5813d11d5012600781ef041e08c412f400b809e067407b819d145e014c21d80330a66163402784bf09621044209840b0016136c22b825f025a119420c81df068e0d14022400b819a014c21d840b057e0d8420983f70a661634027815f069e06741bd84b1007a290c00581d902ea020c0598049039a0b744cc403d895a11cc1638195062e18da007c351012202ec00781590c1600f209cc1950c6104d64ca81cd120103de07b848707b623ea07bc1c5036e072c485402f81ee06543194021854e25944b5896d12d20a3c017400b803e002c010839f08320e32097c43b00a50366059832b01b104b6174835a810f12241f282ef1429014619b8345068e0144043830482530efc00889c8806f0f2c01b41278ec20a243b5406388d60c8c0a68437029e018c4e341218c421d1409086c881cf01bc20d40b1891604ba042c08501cd010622981b9032e123422480410161049610e80190193096c064411d8986087405ec3df0179046e262821d140e0f7c511823c821b038408e40d5843a12d426183df04420d0406a840b1532017c25540cb803600240d0409d813a02240b740c185b60d0205bc2d902860ae2053c1bb02b500de1448138806b0f8c092812705fe085a019c3eb021900c64f58315148e00d400682e5094600cc06584dd094200dc0538801027a02dc42d885f001e136c18480c110c61f9c1668031105e04ec31181d70c1901a613580688233006c03583dd09c2080208ac4a5093e0d8a073c3a90016039c182410d84460642084c30d0cbd041e070821d096a065c207822f036202aa080c06f02e6138420d40fd80de124207ac0f50e5103e6380872705621c5207ac2190ca103a613e8a07032e13ca06dc0eb059d034e1d58492818f186412786c0818b087400280ad87be02b205fc005066102f612d823a816b1ddc3b4837d0f21) (ReplayFast.packedGroup 5 0x17c00c80dd0332064c005802300521c04393807b0e6d008e0dc821d02e20f7c06a80a88023086c008400f8032003c0008034801f001c00e81b9032e066450c80dd0016006410e8001001a125c011838f042a003c01487010e1204fc1f18720805312d41d5810d035a04a2007c007143203740dc819300020da4063800e8047001c00c800104360da406384ad004500760148019000e087400e82c1006613140188a19081e05fc1984031803200a400e8001011a064c3288369095a03ec09181cf006100d6217872080670f0c0008007043a10bc39084c307760ee2018c6c103ee1c9a014c001000e006410e8031098a00a40dc8a190326039403e823904a60da40518313031e00e43d1859d010d00a600c8001003a064c0468028806300040038031043606e450c801f0326037426183690146003a018c001095a02341b480238e361cb4386807907020c5a005c019000e0874000800b004606e450c803f0e5200c4219821d096a06e42628075032e064c10d8033079a136c03b846900c100ce21c846b029e23541c3818713820b140578126806301f4262833080470004159800b0002001c00c8023143200c408e81b9007e087407182cf0882282c00940318372286401f84390236282c03180130965008e0058019000e087400080f50042008c00e8193078600fc110807d05860b3c1f8822b0062015a017c0e301b5008e07a84390045002e00082b3001500460dc821d153212d427483bf0022019411f400b8032001c000802d043606e450c838f042a00bc03a800b09862a641df801100ca041c0d880f9138900be07a801f137a130c21c402d800e006400080c70372064c014c3130e4d009601a8720804705c403c898a80432864003401d8372001a00cc005000d003e25680390b22123c1f185450ed202d409b400b843608541c784390251001e33c80018016006425f8001043a001400382950191001e00380190012006c0dc819f143203bc0028100800f033400284bf024900063318001097e284c005826f071600a42d9400180160024065809b13d6006c0008a0f0045000600580710002002400e829300d6026c04f832905b2006407980cb001e04640b78006801f002c03880010012008404d809f00a610ec2c6801901e6032c4f584b1056e03dc205841307820114119800f080200f2010c58d071a0006066800b00421bc404d800913d6027c038806d097e011c1de8001005a025c21a825b004900b6065807100d601bc07e86670c5e09e412a821908460e644cc40218016032c04d800913d6006c0298021086a008e05c80f680430334005809f0b1a026c02382490196)) (q (ReplayFast.packedGroup 4 0x3c0f94011806e1c02007c00d000e087450c81b9018203ac03e400d800e08740068005002206e450c80e101ca004c0cb80b9001d004e2628007043a00ea008c007001a046c003800b001a001400080110082004a008c00b001a10540038005098a087401d81b8801b0064005800100420dcc000800701ba087425a80110372065c00684970026114c1b58449065e1c9c380812b0e11004e39480250e5900460008007037200fc54e807d0101003e12d81768017001c00e81b9032e066450c800f0606087425a80110016004c07083d31532073c02b40138026001c10e800f003202b2005c013000e0874007800b003a114c0dc8199096a065c0088a190606000401680e107a601dc23480428027001c10e800f003a06e40cc80111432000400c821b005e05c450580790055004600381b91432003c0c980dd00320004008837306b21c9c1388563021e156c07f87090e361cb4390838304c612dc230815300f605040504011800e00740dc8197033228640078303098a064c0008019043a12d410d843d14160dcc00984ab07c20da40638038801f003c2618007003a06e40cb8a190032087400084b5153200441c7821500be008c0e9802901c2041c11784af125d00a60b883df022d008e0008007003a28640dc8197001e00441c78a99042a) (q (ReplayFast.packedGroup 3 0x39a001c00b000e087400084b5001a003c008821b03722864070801300ea065c1e684db14fe01dc26584690096005c12d807f0006005415e827508960f9c02d4013943203940dc84c3043a01f405f4011801e00340058007000200440628a19043a101c54e800500820182008c00f001a002c003821d03e6130c10e83a104f6101c20a8385153a06e403e8239004e022c19e400f801a130c00580070002003c10d81b91432039400f8193032e037454c832f14fe1c9c008810d020e0c74030401180221c22007c00d0986001c10e8019017a001c00781b9043a003450c8a99000212d4074823f024210c2007c007043a) (ReplayFast.packedGroup 2 0x1000a000a000c0010d35000e32d80018006000400286f4800719c4000c001000e000c0dc85f7001217cc2e88193012a173c53f85a5049e0c4a004c001000e000c0dc8193012a006c004819f0bee09c42ae85750bf6002c12385f8801702541b685e908aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18061 : (runProg 6 (evenMask 217) (s18061,get4 s18061 0) p18061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h36 h46 h54 h64 h76 h79 h87 h88 h93 h94 h100 h109 h114 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u28 (R u20 (R u12 Z1402 12) 20) 28)
  have u26 := (R u28 (R u20 (R u12 Z1408 12) 20) 28)
  have u32 := (R u28 (R u20 (R u12 Z1411 12) 20) 28)
  have u60 := (R u28 (R u20 (R u12 Z1414 12) 20) 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s18061 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z6116,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1127 u94 94),Z2630,(R Z4933 u117 117)⟩,⟨⟨Z288,Z6468,Z288,Z288⟩,(R u65 Z1703 65),(R (R Z2926 u88 88) u128 128),(R (R Z5381 u26 26) u127 127)⟩,⟨⟨(R u12 Z548 12),Z6798,(R u12 Z548 12),(R u12 Z548 12)⟩,(R u71 Z2016 71),Z3375,(R (R Z5606 u32 32) u60 60)⟩,⟨⟨(R u65 Z843 65),Z7289,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u12 Z2249 12),Z3839,(R (R Z5828 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6200,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1271 121),Z2661,(R (R (R Z5000 u36 36) u60 60) u100 100)⟩,⟨⟨(R u71 Z329 71),Z6580,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1791,(R u121 Z2959 121),(R (R (R Z5439 u27 27) u32 32) u117 117)⟩,⟨⟨Z609,(R Z6831 u88 88),Z609,Z609⟩,Z2072,Z3524,(R (R Z5645 u32 32) u60 60)⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z7575,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,(R u126 Z2386 126),Z3885,(R (R Z5870 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6284,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1393,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R Z5209 u27 27) u32 32)⟩,⟨⟨(R u71 Z367 71),Z6660,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1921 u109 109) u117 117),(R u121 Z3058 121),(R (R (R Z5519 u32 32) u60 60) u93 93)⟩,⟨⟨Z680,Z6883,Z680,Z680⟩,(R Z2161 u46 46),Z3696,(R (R (R Z5680 u36 36) u100 100) u109 109)⟩,⟨⟨(R u28 (R u20 Z979 20) 28),Z7817,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z4352 u27 27),Z5968⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z6376,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2836,(R (R Z5330 u26 26) u93 93)⟩,⟨⟨Z472,Z6725,Z472,Z472⟩,Z1976,(R u126 Z3207 126),(R (R Z5577 u93 93) u117 117)⟩,⟨⟨(R u12 Z771 12),Z7062,(R u12 Z771 12),(R u12 Z771 12)⟩,Z2207,Z3780,(R (R Z5752 u60 60) u127 127)⟩,⟨Z1049,Z2507,(R (R Z4504 u36 36) u100 100),Z6036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6136,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u7 Z1137 7),Z2640,(R (R Z4966 u32 32) u93 93)⟩,⟨⟨Z293,Z6484,Z293,Z293⟩,Z1729,(R u57 Z2939 57),(R (R Z5389 u26 26) u127 127)⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z6806,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,(R u71 Z2022 71),Z3386,(R (R Z5615 u32 32) u60 60)⟩,⟨⟨(R u65 Z851 65),(R Z7309 u88 88),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2274,Z3868,(R (R (R Z5833 u60 60) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6224,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1336 u92 92) u94 94),Z2665,(R Z5050 u127 127)⟩,⟨⟨(R u7 Z337 7),Z6596,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1815 u100 100),(R u121 Z2963 121),(R (R (R Z5449 u27 27) u36 36) u100 100)⟩,⟨⟨Z621,Z6849,Z621,Z621⟩,(R Z2081 u100 100),Z3613,(R (R Z5650 u32 32) u60 60)⟩,⟨⟨(R Z943 u27 27),Z7609,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u126 Z2393 126),(R Z4200 u93 93),Z5894⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6304,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1461,Z2738,(R (R Z5227 u93 93) u109 109)⟩,⟨⟨(R u1 Z398 1),Z6680,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1925,(R (R Z3119 u92 92) u128 128),(R (R (R (R Z5530 u36 36) u60 60) u93 93) u100 100)⟩,⟨⟨(R Z702 u94 94),Z6903,(R Z702 u94 94),(R Z702 u94 94)⟩,Z2175,Z3713,(R (R (R Z5691 u36 36) u60 60) u100 100)⟩,⟨⟨(R u20 Z983 20),Z7849,(R u20 Z983 20),(R u20 Z983 20)⟩,Z2463,(R (R Z4390 u93 93) u109 109),Z5984⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6400,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u1 Z1663 1),(R (R Z2872 u117 117) u127 127),(R (R (R Z5352 u26 26) u36 36) u100 100)⟩,⟨⟨Z485,Z6734,Z485,Z485⟩,(R u7 Z1986 7),Z3231,(R (R (R Z5583 u93 93) u117 117) u127 127)⟩,⟨⟨Z800,Z7087,Z800,Z800⟩,Z2220,Z3787,(R Z5781 u60 60)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R u121 Z2547 121),(R Z4548 u60 60),Z6052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6160,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u7 Z1145 7),Z2646,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z297,(R Z6508 u88 88),Z297,Z297⟩,(R (R Z1761 u100 100) u114 114),(R u57 Z2948 57),(R (R Z5402 u26 26) u127 127)⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z6812,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,Z2044,Z3427,(R (R Z5627 u32 32) u109 109)⟩,⟨⟨Z859,Z7506,Z859,Z859⟩,(R (R Z2292 u76 76) u100 100),Z3876,(R Z5845 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6244,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1378,(R u20 Z2673 20),(R (R (R Z5196 u26 26) u36 36) u100 100)⟩,⟨⟨(R u7 Z341 7),Z6628,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1879,(R u126 (R u121 Z2992 121) 126),(R (R Z5480 u27 27) u127 127)⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z6863,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,(R u57 Z2095 57),Z3645,(R (R (R Z5661 u36 36) u60 60) u100 100)⟩,⟨⟨(R Z967 u84 84),Z7621,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2404,(R Z4272 u26 26),(R Z5910 u88 88)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6328,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u62 Z1520 62),(R u126 Z2812 126),(R (R Z5245 u32 32) u60 60)⟩,⟨⟨(R u65 Z418 65),Z6704,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1954,Z3124,(R (R Z5541 u93 93) u127 127)⟩,⟨⟨(R u7 Z713 7),Z6911,(R u7 Z713 7),(R u7 Z713 7)⟩,Z2185,Z3754,(R (R Z5699 u36 36) u100 100)⟩,⟨(R u20 Z989 20),Z2487,(R (R Z4464 u32 32) u60 60),Z6004⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6424,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u1 Z1675 1),Z2878,(R (R (R (R Z5357 u26 26) u36 36) u100 100) u114 114)⟩,⟨⟨(R Z489 u76 76),Z6750,(R Z489 u76 76),(R Z489 u76 76)⟩,(R u7 Z1993 7),Z3318,(R (R (R (R Z5590 u32 32) u36 36) u100 100) u109 109)⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z7200,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,Z2233,Z3823,(R (R Z5794 u60 60) u109 109)⟩,⟨Z1079,(R Z2582 u54 54),(R (R Z4644 u60 60) u109 109),Z6076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6180,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u20 Z1195 20),Z2656,(R (R Z4989 u32 32) u60 60)⟩,⟨⟨(R u7 Z317 7),(R Z6524 u88 88),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1787 u36 36),(R u121 Z2955 121),(R (R (R Z5427 u27 27) u93 93) u117 117)⟩,⟨⟨(R u12 Z564 12),Z6817,(R u12 Z564 12),(R u12 Z564 12)⟩,(R Z2055 u36 36),Z3472,(R (R Z5634 u32 32) u117 117)⟩,⟨⟨Z907,(R Z7519 u88 88),Z907,Z907⟩,Z2310,Z3880,(R (R Z5864 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6264,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1389 u92 92),(R (R Z2714 u84 84) u114 114),(R (R Z5200 u26 26) u109 109)⟩,⟨⟨(R u71 Z361 71),Z6644,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1894,(R u57 Z3030 57),(R (R (R Z5513 u32 32) u93 93) u109 109)⟩,⟨⟨Z654,Z6872,Z654,Z654⟩,(R u121 Z2123 121),Z3663,(R (R (R Z5672 u36 36) u100 100) u109 109)⟩,⟨⟨(R u20 Z973 20),Z7631,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2425,(R (R Z4298 u26 26) u117 117),Z5942⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z6352,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R (R (R Z1602 u79 79) u93 93) u127 127),Z2825,(R (R Z5290 u60 60) u109 109)⟩,⟨⟨(R u65 Z427 65),Z6717,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1972,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R Z5561 u93 93) u109 109)⟩,⟨⟨(R u7 Z722 7),Z6940,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2189,Z3763,(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127)⟩,⟨Z1034,Z2498,(R (R Z4488 u36 36) u100 100),Z6020⟩⟩,⟨⟨⟨Z269,Z6440,Z269,Z269⟩,(R u65 Z1695 65),(R (R Z2904 u54 54) u64 64),(R (R (R (R Z5361 u26 26) u36 36) u60 60) u100 100)⟩,⟨⟨Z535,Z6789,Z535,Z535⟩,(R u71 Z2007 71),Z3328,(R (R (R Z5595 u32 32) u36 36) u100 100)⟩,⟨⟨(R u1 Z823 1),Z7266,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2241,Z3830,(R Z5815 u127 127)⟩,⟨Z1121,Z2619,(R Z4724 u60 60),Z6100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6120,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1128 u88 88) u94 94),Z2632,(R (R (R Z4940 u26 26) u36 36) u100 100)⟩,⟨⟨Z289,Z6472,Z289,Z289⟩,(R u65 Z1704 65),(R (R Z2928 u88 88) u128 128),(R (R Z5382 u26 26) u109 109)⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z6799,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,(R u71 Z2018 71),Z3382,(R (R Z5609 u32 32) u109 109)⟩,⟨⟨(R u65 Z845 65),Z7301,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u12 Z2255 12),Z3854,(R Z5829 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6208,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1276 121),Z2662,(R Z5008 u117 117)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z6584,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,Z1805,(R u121 Z2960 121),(R (R Z5440 u27 27) u32 32)⟩,⟨⟨Z615,(R Z6835 u88 88),Z615,Z615⟩,(R Z2077 u100 100),Z3534,(R (R Z5646 u32 32) u127 127)⟩,⟨⟨(R Z915 u114 114),Z7576,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u126 Z2388 126),(R Z4060 u26 26),(R (R (R Z5871 u60 60) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6288,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1450,Z2731,(R (R (R Z5210 u27 27) u36 36) u100 100)⟩,⟨⟨(R u71 Z369 71),Z6664,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1922 u109 109) u117 117),(R u121 Z3059 121),(R (R (R Z5521 u36 36) u93 93) u100 100)⟩,⟨⟨Z689,Z6887,Z689,Z689⟩,(R Z2162 u46 46),Z3708,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117)⟩,⟨⟨(R u20 Z980 20),Z7822,(R u20 Z980 20),(R u20 Z980 20)⟩,(R (R Z2452 u79 79) u127 127),(R (R Z4354 u27 27) u117 117),Z5972⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6380,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R Z1656 u88 88) u94 94) u128 128),Z2839,(R (R (R (R Z5340 u26 26) u32 32) u36 36) u100 100)⟩,⟨⟨Z476,Z6726,Z476,Z476⟩,Z1977,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5578 u93 93)⟩,⟨⟨(R Z782 u32 32),Z7076,(R Z782 u32 32),(R Z782 u32 32)⟩,Z2208,Z3782,(R Z5759 u60 60)⟩,⟨(R (R Z1072 u87 87) u117 117),(R u57 Z2509 57),(R (R (R Z4506 u36 36) u60 60) u100 100),Z6040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6144,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1139 7),Z2643,(R (R (R Z4967 u36 36) u93 93) u100 100)⟩,⟨⟨Z294,Z6488,Z294,Z294⟩,Z1743,(R u57 Z2940 57),(R (R Z5390 u26 26) u109 109)⟩,⟨⟨(R u12 Z555 12),(R Z6807 u88 88),(R u12 Z555 12),(R u12 Z555 12)⟩,(R u71 Z2023 71),Z3388,(R (R Z5616 u32 32) u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z7442 u88 88),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2280,Z3873,(R (R (R Z5834 u109 109) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6232,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1337 u92 92) u94 94),Z2666,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R u7 Z338 7),Z6600,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1871,(R u121 Z2964 121),(R (R (R Z5451 u27 27) u36 36) u100 100)⟩,⟨⟨Z623,Z6857,Z623,Z623⟩,(R Z2082 u100 100),Z3620,(R (R Z5651 u32 32) u127 127)⟩,⟨⟨Z958,Z7612,Z958,Z958⟩,(R u126 Z2394 126),(R Z4240 u117 117),Z5898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6308 u88 88),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1464,(R Z2740 u54 54),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u1 Z404 1),Z6684,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1928,(R (R Z3120 u92 92) u128 128),(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127)⟩,⟨⟨(R Z703 u94 94),Z6905,(R Z703 u94 94),(R Z703 u94 94)⟩,Z2177,Z3733,(R (R (R Z5692 u36 36) u100 100) u127 127)⟩,⟨⟨(R u28 (R u20 Z984 20) 28),Z7851,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,(R (R Z2475 u46 46) u64 64),(R (R Z4392 u93 93) u109 109),(R Z5988 u88 88)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6404,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u1 Z1666 1),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z5353 u26 26) u36 36) u100 100)⟩,⟨⟨Z486,(R Z6737 u88 88),Z486,Z486⟩,(R u7 Z1987 7),(R Z3232 u64 64),(R (R Z5585 u93 93) u127 127)⟩,⟨⟨Z804,Z7088,Z804,Z804⟩,Z2222,Z3801,(R (R Z5788 u60 60) u127 127)⟩,⟨Z1076,(R u121 Z2548 121),(R Z4584 u60 60),Z6056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6168,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1146 7),Z2649,(R (R (R Z4979 u32 32) u36 36) u100 100)⟩,⟨⟨Z298,(R Z6512 u88 88),Z298,Z298⟩,(R (R Z1762 u100 100) u114 114),(R u121 Z2950 121),(R (R (R Z5418 u27 27) u32 32) u93 93)⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z6814,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,(R Z2052 u36 36),Z3430,(R (R Z5629 u32 32) u109 109)⟩,⟨⟨Z864,Z7509,Z864,Z864⟩,(R (R Z2293 u76 76) u100 100),Z3877,(R Z5847 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6248,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1381,(R u20 Z2679 20),(R Z5197 u26 26)⟩,⟨⟨(R u7 Z342 7),Z6632,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1885,(R u126 (R u121 Z2997 121) 126),(R (R Z5502 u27 27) u127 127)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z6866,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,(R u121 Z2112 121),Z3647,(R (R Z5663 u36 36) u100 100)⟩,⟨⟨(R Z969 u87 87),Z7622,(R Z969 u87 87),(R Z969 u87 87)⟩,Z2407,(R Z4276 u26 26),Z5918⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6332,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1553,(R u126 Z2813 126),(R Z5283 u60 60)⟩,⟨⟨(R u65 Z421 65),Z6708,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1957,(R u62 (R u57 Z3125 57) 62),(R (R Z5549 u60 60) u93 93)⟩,⟨⟨(R u7 Z716 7),Z6912,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2186,Z3756,(R (R (R Z5700 u36 36) u60 60) u100 100)⟩,⟨(R u28 (R u20 Z990 20) 28),Z2489,(R (R Z4472 u36 36) u100 100),Z6008⟩⟩,⟨⟨⟨Z247,Z6428,Z247,Z247⟩,(R u65 Z1689 65),Z2888,(R (R (R Z5358 u26 26) u36 36) u100 100)⟩,⟨⟨(R Z490 u76 76),Z6760,(R Z490 u76 76),(R Z490 u76 76)⟩,(R u7 Z1995 7),Z3321,(R (R (R Z5591 u32 32) u36 36) u100 100)⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z7203,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,Z2236,Z3824,(R (R Z5795 u109 109) u127 127)⟩,⟨Z1082,(R Z2585 u54 54),(R Z4668 u60 60),Z6080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6184,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1206 u32 32),Z2658,(R (R Z4990 u32 32) u127 127)⟩,⟨⟨(R u71 Z318 71),(R Z6528 u88 88),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1788 u36 36),(R u121 Z2956 121),(R (R (R (R Z5431 u27 27) u32 32) u36 36) u100 100)⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z6818 u88 88),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,Z2059,Z3501,(R (R Z5636 u32 32) u60 60)⟩,⟨⟨(R Z911 u84 84),Z7554,(R Z911 u84 84),(R Z911 u84 84)⟩,Z2313,Z3881,(R Z5866 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6268,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1390 u92 92),(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z5201 u26 26)⟩,⟨⟨(R u71 Z362 71),Z6648,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1897,(R u121 Z3046 121),(R (R Z5516 u32 32) u93 93)⟩,⟨⟨Z657,Z6879,Z657,Z657⟩,(R u121 Z2125 121),Z3689,(R (R Z5673 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z7632,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,Z2427,(R (R Z4300 u26 26) u117 117),Z5956⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z6356,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z2826,(R (R (R (R Z5315 u26 26) u27 27) u36 36) u100 100)⟩,⟨⟨(R u65 Z428 65),Z6719,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1973,(R u126 Z3197 126),(R (R (R Z5562 u93 93) u109 109) u117 117)⟩,⟨⟨(R u7 Z723 7),Z6953,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2200,Z3775,(R (R (R Z5705 u36 36) u60 60) u100 100)⟩,⟨Z1038,(R Z2501 u128 128),(R (R (R Z4492 u36 36) u100 100) u114 114),Z6024⟩⟩,⟨⟨⟨Z270,Z6448,Z270,Z270⟩,(R u65 Z1698 65),Z2905,(R (R (R (R Z5362 u26 26) u36 36) u100 100) u127 127)⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z6793,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,(R u71 Z2010 71),Z3331,(R (R (R (R Z5596 u32 32) u36 36) u60 60) u100 100)⟩,⟨⟨(R u1 Z828 1),Z7267,(R u1 Z828 1),(R u1 Z828 1)⟩,Z2242,Z3831,(R (R Z5816 u60 60) u127 127)⟩,⟨(R (R Z1123 u88 88) u94 94),Z2620,(R (R Z4732 u60 60) u127 127),Z6104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6124,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1132 7),Z2634,(R Z4942 u26 26)⟩,⟨⟨Z290,Z6476,Z290,Z290⟩,Z1706,(R (R Z2929 u88 88) u128 128),(R Z5383 u26 26)⟩,⟨⟨(R u12 Z551 12),Z6800,(R u12 Z551 12),(R u12 Z551 12)⟩,(R u71 Z2019 71),Z3384,(R Z5612 u32 32)⟩,⟨⟨(R u65 Z847 65),Z7304,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2269,Z3861,(R (R Z5831 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6212,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 Z1277 121),Z2663,(R Z5047 u117 117)⟩,⟨⟨Z334,Z6588,Z334,Z334⟩,(R Z1813 u100 100),(R u121 Z2961 121),(R (R (R Z5442 u27 27) u32 32) u127 127)⟩,⟨⟨Z618,(R Z6836 u88 88),Z618,Z618⟩,(R Z2078 u100 100),Z3550,(R (R Z5647 u32 32) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z7584 u88 88),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,(R u126 Z2390 126),(R Z4116 u60 60),(R (R Z5872 u60 60) u127 127)⟩⟩,⟨⟨⟨Z87,Z6292,Z87,Z87⟩,Z1455,Z2732,(R (R Z5222 u32 32) u93 93)⟩,⟨⟨Z387,Z6668,Z387,Z387⟩,(R (R Z1923 u109 109) u117 117),(R u121 Z3060 121),(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109)⟩,⟨⟨Z691,(R Z6890 u88 88),Z691,Z691⟩,Z2164,Z3710,(R (R (R (R Z5685 u36 36) u60 60) u100 100) u109 109)⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z7837,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z4356 u27 27) u117 117),Z5976⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6384,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z2849,(R (R Z5342 u26 26) u32 32)⟩,⟨⟨Z483,Z6731,Z483,Z483⟩,(R u7 Z1981 7),Z3229,(R (R Z5580 u93 93) u127 127)⟩,⟨⟨Z798,Z7083,Z798,Z798⟩,Z2216,Z3784,(R (R Z5766 u60 60) u109 109)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R u57 Z2512 57),(R (R (R Z4508 u36 36) u60 60) u100 100),Z6044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6148,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1141 7),Z2644,(R Z4968 u93 93)⟩,⟨⟨Z295,Z6492,Z295,Z295⟩,Z1756,(R u57 Z2942 57),(R (R (R Z5396 u26 26) u109 109) u127 127)⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z6810,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,Z2024,Z3390,(R (R Z5623 u32 32) u60 60)⟩,⟨⟨(R u65 Z854 65),Z7484,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2290 u76 76) u100 100),Z3874,(R (R Z5836 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6236,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1339 u94 94),Z2667,(R Z5055 u127 127)⟩,⟨⟨(R u7 Z339 7),Z6604,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1873,(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z5453 u27 27) u36 36) u100 100) u127 127)⟩,⟨⟨Z625,Z6858,Z625,Z625⟩,(R u57 Z2086 57),Z3642,(R (R (R Z5652 u32 32) u60 60) u127 127)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z7615,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,Z2401,(R Z4248 u60 60),Z5902⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6316,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u62 Z1509 62),(R Z2741 u54 54),(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u1 Z405 1),Z6688,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1931,(R Z3121 u92 92),(R (R Z5534 u93 93) u109 109)⟩,⟨⟨(R Z704 u94 94),(R Z6906 u88 88),(R Z704 u94 94),(R Z704 u94 94)⟩,Z2180,Z3738,(R (R (R (R Z5696 u36 36) u60 60) u100 100) u114 114)⟩,⟨(R u28 (R u20 Z987 20) 28),(R (R Z2477 u46 46) u64 64),(R (R Z4408 u93 93) u117 117),Z5996⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6408 u88 88),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u1 Z1672 1),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z5354 u26 26) u36 36) u100 100)⟩,⟨⟨(R Z487 u76 76),Z6744,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u7 Z1990 7),(R Z3233 u64 64),(R (R (R Z5588 u32 32) u36 36) u100 100)⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z7090,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,Z2225,Z3803,(R Z5791 u109 109)⟩,⟨Z1077,(R (R Z2556 u114 114) u117 117),Z4595,(R Z6060 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6172,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1148 7),Z2651,(R (R Z4983 u32 32) u109 109)⟩,⟨⟨(R u7 Z304 7),(R Z6516 u88 88),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1764 u100 100) u114 114),(R u121 Z2953 121),(R (R Z5420 u27 27) u93 93)⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z6815,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,(R Z2053 u36 36),Z3443,(R (R (R Z5630 u32 32) u60 60) u109 109)⟩,⟨⟨(R u20 Z877 20),(R Z7514 u88 88),(R u20 Z877 20),(R u20 Z877 20)⟩,(R (R Z2294 u76 76) u100 100),Z3878,(R (R Z5848 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6252 u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1384,Z2697,(R Z5198 u26 26)⟩,⟨⟨(R u7 Z343 7),Z6636,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1888,(R u126 (R u121 Z2998 121) 126),(R (R (R (R Z5509 u32 32) u36 36) u93 93) u100 100)⟩,⟨⟨Z652,Z6868,Z652,Z652⟩,(R u121 Z2117 121),Z3649,(R (R Z5665 u36 36) u100 100)⟩,⟨⟨(R u20 Z971 20),Z7624,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2413,(R (R Z4284 u26 26) u109 109),Z5926⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6340,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1574 u27 27) u32 32),(R u126 Z2818 126),(R Z5284 u127 127)⟩,⟨⟨(R u65 Z422 65),Z6712,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1969,(R u62 (R u57 Z3129 57) 62),(R (R Z5551 u93 93) u109 109)⟩,⟨⟨(R u7 Z719 7),Z6918,(R u7 Z719 7),(R u7 Z719 7)⟩,Z2187,Z3759,(R (R (R Z5701 u36 36) u100 100) u127 127)⟩,⟨Z1023,Z2493,(R (R Z4476 u36 36) u100 100),Z6012⟩⟩,⟨⟨⟨Z267,Z6432,Z267,Z267⟩,(R u65 Z1692 65),(R (R Z2899 u54 54) u64 64),(R (R (R (R Z5359 u26 26) u36 36) u100 100) u117 117)⟩,⟨⟨(R Z492 u76 76),Z6765,(R Z492 u76 76),(R Z492 u76 76)⟩,(R u7 Z1996 7),Z3322,(R (R (R (R Z5592 u32 32) u36 36) u100 100) u114 114)⟩,⟨⟨Z811,(R Z7204 u88 88),Z811,Z811⟩,Z2238,Z3827,(R Z5800 u60 60)⟩,⟨Z1088,(R Z2586 u54 54),(R (R Z4688 u60 60) u114 114),Z6084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6188,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u121 Z1265 121),Z2659,(R (R (R Z4994 u36 36) u100 100) u109 109)⟩,⟨⟨(R u71 Z322 71),(R Z6532 u88 88),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1789 u36 36),(R u121 Z2957 121),(R (R Z5432 u27 27) u32 32)⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z6822,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,Z2070,Z3505,(R (R Z5637 u32 32) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u114 114),Z7558,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,(R Z2316 u46 46),Z3882,(R (R Z5868 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6272,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1391 u92 92),(R (R (R Z2716 u84 84) u100 100) u114 114),(R Z5203 u26 26)⟩,⟨⟨(R u71 Z364 71),Z6652,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1898,(R u121 Z3047 121),(R (R (R Z5517 u32 32) u93 93) u117 117)⟩,⟨⟨Z663,Z6880,Z663,Z663⟩,(R Z2157 u46 46),Z3690,(R (R (R Z5678 u36 36) u60 60) u100 100)⟩,⟨⟨(R u20 Z976 20),(R Z7728 u88 88),(R u20 Z976 20),(R u20 Z976 20)⟩,(R (R Z2449 u79 79) u109 109),(R (R Z4308 u26 26) u60 60),Z5960⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6360 u88 88),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z2827,(R (R (R Z5323 u26 26) u27 27) u117 117)⟩,⟨⟨Z440,(R Z6720 u88 88),Z440,Z440⟩,Z1974,(R u126 Z3198 126),(R (R Z5563 u93 93) u109 109)⟩,⟨⟨(R u7 Z725 7),Z7038,(R u7 Z725 7),(R u7 Z725 7)⟩,Z2202,Z3776,(R (R (R Z5706 u36 36) u100 100) u127 127)⟩,⟨Z1044,(R Z2504 u128 128),(R (R Z4496 u36 36) u100 100),Z6028⟩⟩,⟨⟨⟨Z271,(R Z6452 u88 88),Z271,Z271⟩,(R u65 Z1700 65),Z2910,(R Z5373 u26 26)⟩,⟨⟨(R Z543 u76 76),Z6794,(R Z543 u76 76),(R Z543 u76 76)⟩,(R u71 Z2012 71),Z3372,(R (R (R (R Z5597 u32 32) u36 36) u100 100) u127 127)⟩,⟨⟨(R u1 Z830 1),Z7278,(R u1 Z830 1),(R u1 Z830 1)⟩,Z2243,Z3833,(R (R Z5819 u109 109) u117 117)⟩,⟨(R (R Z1124 u88 88) u94 94),Z2623,(R Z4921 u26 26),Z6108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6128 u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1135 7),Z2635,(R Z4955 u27 27)⟩,⟨⟨Z291,Z6480,Z291,Z291⟩,Z1712,(R (R Z2930 u88 88) u128 128),(R Z5385 u26 26)⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z6803,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,(R u71 Z2021 71),Z3385,(R (R Z5613 u32 32) u117 117)⟩,⟨⟨(R u65 Z849 65),Z7308,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2271,Z3866,(R (R Z5832 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6216,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1322,Z2664,Z5048⟩,⟨⟨(R u7 Z335 7),Z6592,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1814 u100 100),(R u121 Z2962 121),(R (R (R (R Z5448 u27 27) u36 36) u100 100) u114 114)⟩,⟨⟨Z620,(R Z6837 u88 88),Z620,Z620⟩,(R Z2079 u100 100),Z3610,(R (R (R Z5648 u32 32) u60 60) u117 117)⟩,⟨⟨Z917,(R Z7586 u88 88),Z917,Z917⟩,(R u126 Z2391 126),(R Z4197 u93 93),Z5878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6300,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1459,Z2735,(R Z5224 u93 93)⟩,⟨⟨(R u1 Z392 1),Z6672,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1924,Z3105,(R (R (R Z5525 u36 36) u93 93) u100 100)⟩,⟨⟨(R Z701 u94 94),Z6895,(R Z701 u94 94),(R Z701 u94 94)⟩,Z2166,Z3712,(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127)⟩,⟨⟨(R u20 Z982 20),Z7848,(R u20 Z982 20),(R u20 Z982 20)⟩,Z2454,(R (R Z4369 u32 32) u93 93),Z5980⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6392,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1659,Z2857,(R (R Z5349 u26 26) u32 32)⟩,⟨⟨Z484,Z6733,Z484,Z484⟩,(R u7 Z1984 7),Z3230,(R (R Z5581 u93 93) u117 117)⟩,⟨⟨Z799,(R Z7084 u88 88),Z799,Z799⟩,Z2219,Z3786,(R Z5772 u60 60)⟩,⟨(R (R Z1074 u93 93) u117 117),(R u57 Z2518 57),(R (R (R Z4512 u36 36) u100 100) u127 127),Z6048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6152,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1143 7),Z2645,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨Z296,(R Z6500 u88 88),Z296,Z296⟩,(R (R Z1759 u100 100) u114 114),(R u57 Z2945 57),(R (R Z5397 u26 26) u114 114)⟩,⟨⟨(R u12 Z557 12),Z6811,(R u12 Z557 12),(R u12 Z557 12)⟩,Z2030,Z3425,(R (R Z5625 u32 32) u109 109)⟩,⟨⟨(R u65 Z856 65),(R Z7490 u88 88),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2291 u76 76),Z3875,(R (R (R Z5837 u60 60) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6240,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1340 u92 92) u94 94),(R u20 Z2670 20),(R (R Z5195 u26 26) u32 32)⟩,⟨⟨(R u7 Z340 7),Z6620,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1874,(R u62 (R u57 Z2971 57) 62),(R (R Z5456 u27 27) u109 109)⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z6859,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,(R u57 Z2089 57),Z3644,(R (R Z5658 u36 36) u100 100)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z7620,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,Z2402,(R (R (R Z4266 u26 26) u36 36) u100 100),Z5906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6324,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u62 Z1510 62),(R Z2744 u54 54),(R (R (R Z5235 u32 32) u36 36) u100 100)⟩,⟨⟨(R u65 Z415 65),Z6700,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1937,(R (R Z3123 u92 92) u128 128),(R (R Z5538 u93 93) u117 117)⟩,⟨⟨(R u7 Z707 7),Z6909,(R u7 Z707 7),(R u7 Z707 7)⟩,Z2183,Z3739,(R (R (R Z5698 u36 36) u100 100) u117 117)⟩,⟨(R u28 (R u20 Z988 20) 28),Z2485,(R (R Z4416 u60 60) u93 93),Z6000⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6416,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u1 Z1674 1),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z5356 u26 26) u36 36) u100 100)⟩,⟨⟨(R Z488 u76 76),Z6749,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u7 Z1992 7),(R Z3234 u64 64),(R (R (R Z5589 u32 32) u36 36) u100 100)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z7198,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,Z2230,Z3806,(R (R Z5792 u109 109) u117 117)⟩,⟨Z1078,(R Z2581 u54 54),(R Z4640 u109 109),Z6068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6176,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1149 7),Z2655,(R (R Z4987 u32 32) u117 117)⟩,⟨⟨(R u7 Z315 7),(R Z6520 u88 88),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1765,(R u121 Z2954 121),(R (R (R Z5423 u27 27) u93 93) u109 109)⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z6816,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,Z2054,Z3469,(R (R (R Z5631 u32 32) u109 109) u127 127)⟩,⟨⟨Z895,(R Z7516 u88 88),Z895,Z895⟩,Z2308,Z3879,(R (R Z5852 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6260,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1388 u92 92),(R (R Z2713 u100 100) u114 114),(R Z5199 u26 26)⟩,⟨⟨(R u7 Z344 7),Z6640,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1893,(R u57 Z3029 57),(R (R Z5512 u32 32) u93 93)⟩,⟨⟨Z653,Z6869,Z653,Z653⟩,(R u121 Z2119 121),Z3651,(R (R (R Z5670 u36 36) u60 60) u100 100)⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z7628,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,Z2423,(R (R Z4292 u26 26) u114 114),Z5930⟩⟩,⟨⟨⟨Z141,Z6348,Z141,Z141⟩,(R Z1577 u32 32),(R (R Z2821 u114 114) u117 117),(R Z5287 u109 109)⟩,⟨⟨(R u65 Z424 65),Z6713,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1971,(R u62 (R u57 Z3130 57) 62),(R (R Z5559 u93 93) u109 109)⟩,⟨⟨(R u7 Z720 7),Z6926,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2188,Z3762,(R (R (R Z5702 u36 36) u100 100) u117 117)⟩,⟨Z1032,Z2495,(R (R (R Z4484 u36 36) u100 100) u109 109),Z6016⟩⟩,⟨⟨⟨Z268,Z6436,Z268,Z268⟩,(R u65 Z1694 65),(R (R Z2900 u54 54) u64 64),(R (R (R Z5360 u26 26) u36 36) u100 100)⟩,⟨⟨(R Z519 u27 27),Z6772,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u7 Z1997 7),Z3326,(R (R (R (R Z5594 u32 32) u36 36) u100 100) u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z7227 u88 88),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2239,Z3828,(R Z5809 u60 60)⟩,⟨(R Z1098 u54 54),Z2613,(R (R Z4716 u60 60) u117 117),Z6092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6192 u88 88),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1270 121),Z2660,(R (R (R Z4998 u36 36) u100 100) u117 117)⟩,⟨⟨(R u71 Z326 71),Z6576,(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1790 u36 36),(R u121 Z2958 121),(R (R (R Z5435 u27 27) u32 32) u109 109)⟩,⟨⟨Z599,Z6827,Z599,Z599⟩,Z2071,Z3519,(R (R Z5643 u32 32) u117 117)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z7565,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R Z2318 u46 46),Z3883,(R (R Z5869 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6276,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1392 u92 92),(R (R Z2717 u84 84) u100 100),(R (R Z5207 u26 26) u127 127)⟩,⟨⟨(R u71 Z365 71),Z6656,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1918 u109 109) u117 117),(R u121 Z3048 121),(R (R Z5518 u32 32) u93 93)⟩,⟨⟨Z679,Z6882,Z679,Z679⟩,(R Z2159 u46 46),Z3691,(R (R (R Z5679 u36 36) u100 100) u127 127)⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z7808,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z4322 u27 27) u36 36) u100 100),Z5964⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z6372,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z2830,(R (R (R (R Z5328 u26 26) u36 36) u93 93) u100 100)⟩,⟨⟨(R u12 Z453 12),Z6723,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1975,(R u126 Z3204 126),(R (R (R Z5565 u93 93) u109 109) u127 127)⟩,⟨⟨Z758,Z7049,Z758,Z758⟩,Z2206,Z3778,(R Z5745 u60 60)⟩,⟨Z1047,(R Z2506 u128 128),(R (R (R Z4500 u36 36) u100 100) u117 117),Z6032⟩⟩,⟨⟨⟨Z287,Z6460,Z287,Z287⟩,(R u65 Z1701 65),Z2916,(R (R Z5374 u26 26) u109 109)⟩,⟨⟨(R u12 Z547 12),(R Z6795 u88 88),(R u12 Z547 12),(R u12 Z547 12)⟩,(R u71 Z2013 71),Z3373,(R Z5601 u32 32)⟩,⟨⟨(R u65 Z840 65),Z7288,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u12 Z2246 12),Z3835,(R (R Z5821 u60 60) u109 109)⟩,⟨(R (R Z1126 u88 88) u94 94),Z2625,(R Z4924 u32 32),Z6112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18061 ok18061)
