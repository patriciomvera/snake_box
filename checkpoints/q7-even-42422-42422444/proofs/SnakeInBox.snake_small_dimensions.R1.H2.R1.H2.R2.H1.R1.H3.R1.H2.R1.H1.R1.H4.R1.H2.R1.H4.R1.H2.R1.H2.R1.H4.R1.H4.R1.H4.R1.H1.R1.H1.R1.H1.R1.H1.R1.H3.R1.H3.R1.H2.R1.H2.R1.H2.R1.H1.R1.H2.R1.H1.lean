import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s28803 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15704580202) (lf 90117) (lf 90117)) (node (lf 103915728511147) (lf 900814489246040108) (lf 103915728511147) (lf 103915728511147)) (node (lf 120959836651660) (lf 1130522263792844822) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986798679) (lf 6272568606372032331796) (lf 7986798679) (lf 7986798679))) (node (node (lf 106507) (lf 116557292945492) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 9150611981338590085174) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401673) (lf 138000118448170) (lf 5973401673) (lf 5973401673)) (node (lf 3326223) (lf 7453232285785140805654) (lf 3326223) (lf 3326223))) (node (node (lf 204821) (lf 900814488306286616) (lf 204821) (lf 204821)) (node (lf 106115691405487) (lf 1035933475868033088) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859683) (lf 5534689829625983565832) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 122058140024926) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 116561118134336) (lf 15235063971) (lf 15235063971)) (node (lf 47834058006599) (lf 1130488177992351752) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 855785093397463048) (lf 136904835899593) (lf 136904835899593)) (node (lf 3219847) (lf 8191327243009885143088) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335431) (lf 94566456066055) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 8412697176895033917484) (lf 3154468903) (lf 3154468903)) (node (lf 1695943) (lf 137999850668070) (lf 1695943) (lf 1695943)) (node (lf 1121531563521933528) (lf 909815095591780372) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 253969) (lf 119852807929867) (lf 253969) (lf 253969)) (node (lf 9076653868811560468630) (lf 900822185827434554) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 134703463465030) (lf 136903762026697) (lf 136903762026697)) (node (lf 3490077) (lf 8191327228716233981974) (lf 3490077) (lf 3490077))) (node (node (lf 84023517438318590189256710) (lf 1026937269984591896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691389089) (lf 1026930674659786824) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930162520101) (lf 7010438362724686807048) (lf 59930162520101) (lf 59930162520101)) (node (lf 3473749) (lf 999917875270238296) (lf 3473749) (lf 3473749))) (node (node (lf 1026915284114751620) (lf 14227783764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 972852294557827080) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693613) (lf 891787498379329544) (lf 7315693613) (lf 7315693613)) (node (lf 128651921014795) (lf 1044943977549987910) (lf 128651921014795) (lf 128651921014795)))) (node (node (node (lf 10000343173) (lf 900822189115768890) (lf 10000343173) (lf 10000343173)) (node (lf 1369121227842879504) (lf 8486340043499488362550) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 138004279853160) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 828759098391920660) (lf 2007261) (lf 2007261))) (node (node (lf 1187857) (lf 1053962168901124186) (lf 1187857) (lf 1187857)) (node (lf 103916399648939) (lf 8634058113476532584506) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245066955) (lf 138001863278660) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178801) (lf 101165405175834) (lf 3178801) (lf 3178801))) (node (node (lf 85232590957989897410068490) (lf 102266124582956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 9150639019429028773972) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 8559982879317617229832) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490145) (lf 972867685371740196) (lf 3490145) (lf 3490145))) (node (node (lf 58827831877675) (lf 136354072559706) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 134699570298892) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007699) (lf 7453151215494289850380) (lf 1007699) (lf 1007699)) (node (lf 9060401176) (lf 8560199085085080240196) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 1368199) (lf 954868679756480523) (lf 1368199) (lf 1368199)) (node (lf 417811) (lf 8633977046484216512566) (lf 417811) (lf 417811)) (node (lf 9002984002601856041108) (lf 138001058676774) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3449251) (lf 8191246162823429537812) (lf 3449251) (lf 3449251))) (node (node (lf 1812127763) (lf 136348502573176) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 8412670166292385923136) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 138003608223824) (lf 8523603999) (lf 8523603999)) (node (lf 3522875) (lf 909817295420342308) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 119858981978166) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 9150612001129799385178) (lf 15369543875) (lf 15369543875)) (node (lf 15503777959) (lf 738665111048454152) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 8191327237512327004198) (lf 3285391) (lf 3285391))) (node (node (lf 8633913990596238000266) (lf 9150404810258172526636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 134700107169812) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 7453232280287582666764) (lf 2056371) (lf 2056371)) (node (lf 11543863340) (lf 8560289168072744091736) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 548875) (lf 16644137080) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 9150485875051465343020) (lf 97318390243469) (lf 97318390243469)) (node (lf 14765555852) (lf 1130493676758532122) (lf 14765555852) (lf 14765555852)) (node (lf 16712130743) (lf 675621313334919188) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155211) (lf 1026937269984591883) (lf 1155211) (lf 1155211)) (node (lf 135802505339063) (lf 1053942376819408950) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106505241) (lf 1130507971886301232) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293463) (lf 7453277321781414592534) (lf 3293463) (lf 3293463))) (node (node (lf 696341) (lf 100061329932312) (lf 696341) (lf 696341)) (node (lf 105565935583414) (lf 954873077937373256) (lf 105565935583414) (lf 105565935583414)) (node (lf 7181492323) (lf 6272559592575707807752) (lf 7181492323) (lf 7181492323)) (node (lf 3424585) (lf 107762877595716) (lf 3424585) (lf 3424585))) (node (node (lf 15235113123) (lf 126456722931776) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 1103473177297993736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930564976683) (lf 101164197216264) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441021) (lf 999903583229689918) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597579) (lf 954863185889493046) (lf 1597579) (lf 1597579)) (node (lf 11879702695) (lf 9150611975841031946284) (lf 11879702695) (lf 11879702695)) (node (lf 1513254010252492816) (lf 16443179168) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056315) (lf 1044923084413141012) (lf 2056315) (lf 2056315))) (node (node (lf 647199) (lf 126452897726550) (lf 647199) (lf 647199)) (node (lf 136352328261814) (lf 900822188511789114) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006204616) (lf 16845832272) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227943) (lf 891800697484918810) (lf 3227943) (lf 3227943))) (node (node (lf 12215050374) (lf 116556688949272) (lf 12215050374) (lf 12215050374)) (node (lf 106115557105825) (lf 981901273039814740) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930162274341) (lf 7969669054559328321544) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408215) (lf 7453250307880231714852) (lf 3408215) (lf 3408215))) (node (node (lf 10846928735012479320070) (lf 128657088397396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 1130531058946473992) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925295) (lf 909801896888844296) (lf 1925295) (lf 1925295)) (node (lf 94560952975371) (lf 122058139484240) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 11074117765) (lf 102260353220619) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783085) (lf 7822284278442500816950) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544182333624451366932) (lf 1130500274499485732) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826975096895) (lf 891813891221798932) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3288473609) (lf 119855223881739) (lf 3288473609) (lf 3288473609)) (node (lf 105015911276699) (lf 9150639005135377612858) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675162) (lf 138001997496390) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326257) (lf 8191210137324945391642) (lf 3326257) (lf 3326257))) (node (node (lf 119859250946186) (lf 11543429164) (lf 119859250946186) (lf 119859250946186)) (node (lf 14161600707) (lf 1035947767908483158) (lf 14161600707) (lf 14161600707)) (node (lf 56631493189671) (lf 891800696276959240) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391845) (lf 855785095410728998) (lf 3391845) (lf 3391845))) (node (node (lf 90068884532267570048622602) (lf 136354743648356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119310502125765) (lf 87970863341588) (lf 119310502125765) (lf 119310502125765)) (node (lf 13651140118577370775602) (lf 7231817308207136849932) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 119856096296984) (lf 8560262135479863541828) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 9739988966106397196292) (lf 1026926274868150283) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388627) (lf 8412670160794827784246) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1130514568285077542) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 1044916484390387732) (lf 3227913) (lf 3227913))) (node (node (lf 5570256915) (lf 12214255640) (lf 5570256915) (lf 5570256915)) (node (lf 69823350956091) (lf 981890277923536960) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451359) (lf 1130531064717836382) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309887) (lf 101166211137574) (lf 3309887) (lf 3309887))) (node (node (lf 1573025) (lf 136351656640566) (lf 1573025) (lf 1573025)) (node (lf 13490495621) (lf 1117012562812010586) (lf 13490495621) (lf 13490495621)) (node (lf 66527500755045) (lf 828753600028393480) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424627) (lf 7453367404769078444074) (lf 3424627) (lf 3424627))) (node (node (lf 26941055131661) (lf 837764094462738476) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385788735498) (lf 1103503964429336596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056518695862450) (lf 828759097855049740) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12483387450)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857688062918700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 792728653582860428) (lf 8634031084182186917932) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 138001058578458) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264484952) (lf 6125012668180596998164) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1155085) (lf 1053958868151468043) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 864793388808405050) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 134701986218032) (lf 5973385241) (lf 5973385241)) (node (lf 3522841) (lf 999900282413105174) (lf 3522841) (lf 3522841))) (node (node (lf 116558232961156) (lf 981886979388424216) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 981894675970048072) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 7305577260705321746440) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 972886381901316166) (lf 3293515) (lf 3293515))) (node (node (lf 6778363941) (lf 116561655005256) (lf 6778363941) (lf 6778363941)) (node (lf 127007083520195) (lf 1130500272620437512) (lf 127007083520195) (lf 127007083520195)) (node (lf 109412288167125515646877738) (lf 7453340364479616499720) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359103) (lf 107764488208452) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7158066364012550996100) (lf 981884783653765174) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226795) (lf 1053936879261270060) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 134703731703882) (lf 6107619411) (lf 6107619411)) (node (lf 1007675) (lf 738671708118220820) (lf 1007675) (lf 1007675))) (node (node (lf 1433745) (lf 136347495612427) (lf 1433745) (lf 1433745)) (node (lf 1531963) (lf 8634031091878768312378) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 134705745166440) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195179) (lf 7453232287984164061210) (lf 3195179) (lf 3195179))) (node (node (lf 1261056275853262856) (lf 136347495612440) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 869299194305052832) (lf 116556688965716) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13134568224772871192612) (lf 6125012661583527231496) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3440987) (lf 7453340379872779288612) (lf 3440987) (lf 3440987))) (node (node (lf 127005875298467) (lf 15301640278) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 137999447851020) (lf 57729259986953) (lf 57729259986953)) (node (lf 128658297176238) (lf 999873890375827464) (lf 128658297176238) (lf 128658297176238)) (node (lf 102263909990424) (lf 7453367415764194721854) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 13221798021) (lf 1053944574500093963) (lf 13221798021) (lf 13221798021)) (node (lf 12953460909) (lf 8486367065097252634678) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530437) (lf 1130514568150859812) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162371) (lf 999900282278887444) (lf 3162371) (lf 3162371))) (node (node (lf 10805715085) (lf 125352782102539) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150620029082) (lf 900825484362317888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 1103509465343000646) (lf 14832853205) (lf 14832853205)) (node (lf 3473717) (lf 909811792493494298) (lf 3473717) (lf 3473717))) (node (node (lf 19059130388) (lf 128654404042796) (lf 19059130388) (lf 19059130388)) (node (lf 8338874188302428700867) (lf 1035953265466703958) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257891) (lf 999887087334047752) (lf 15638257891) (lf 15638257891)) (node (lf 3539301) (lf 101166210482214) (lf 3539301) (lf 3539301))) (node (node (lf 102815948431523) (lf 136355146301546) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502109321) (lf 1103473178103300116) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007251) (lf 765699906978791436) (lf 2007251) (lf 2007251)) (node (lf 126453166161944) (lf 1044943972181082182) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 110510650499205) (lf 105562176995392) (lf 110510650499205) (lf 110510650499205)) (node (lf 20669939748) (lf 981884780365398070) (lf 20669939748) (lf 20669939748)) (node (lf 103367511432038939215151174) (lf 1130525563401519142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 7453178242589612261398) (lf 3244301) (lf 3244301))) (node (node (lf 14161191059) (lf 14227767320) (lf 14161191059) (lf 14161191059)) (node (lf 34638576148527) (lf 105561572687936) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967062734) (lf 720652915320127496) (lf 14967062734) (lf 14967062734)) (node (lf 3440961) (lf 101166882226224) (lf 3440961) (lf 3440961))) (node (node (lf 2617548835) (lf 116560715481146) (lf 2617548835) (lf 2617548835)) (node (lf 15369674949) (lf 9150639029324633423974) (lf 15369674949) (lf 15369674949)) (node (lf 15638257893) (lf 7010528434717234380808) (lf 15638257893) (lf 15638257893)) (node (lf 3375481) (lf 8191264189316566958122) (lf 3375481) (lf 3375481))) (node (node (lf 26941055082509) (lf 837764097147093036) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772377291) (lf 1130496975025029142) (lf 15772377291) (lf 15772377291)) (node (lf 2023543) (lf 7453340366678639755276) (lf 2023543) (lf 2023543)) (lf 1106006)))) (node (node (node (node (lf 1335429) (lf 1026915279751708679) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 1026915279752052780) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1130514567479771162) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456473) (lf 765699907515662356) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11611021453) (lf 1117009265149542484) (lf 11611021453) (lf 11611021453)) (node (lf 9076653869361651925158) (lf 8633941019886220738618) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 1130525564072607792) (lf 8120901705) (lf 8120901705)) (node (lf 3375389) (lf 8560181045397803286550) (lf 3375389) (lf 3375389))) (node (node (lf 30238650343447) (lf 109956934729752) (lf 30238650343447) (lf 30238650343447)) (node (lf 21475369008) (lf 109959619199048) (lf 21475369008) (lf 21475369008)) (node (lf 15772442819) (lf 8559955857719852957704) (lf 15772442819) (lf 15772442819)) (node (lf 3342673) (lf 999910178688843850) (lf 3342673) (lf 3342673))) (node (node (lf 94569074278532) (lf 126457259802696) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177416278150) (lf 1130512367248523272) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15772246187) (lf 882780299124572168) (lf 15772246187) (lf 15772246187)) (node (lf 3473791) (lf 909835988728627270) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2483101701) (lf 1116992772475125814) (lf 2483101701) (lf 2483101701)) (node (lf 1564847) (lf 7822257256844736544822) (lf 1564847) (lf 1564847)) (node (lf 14295916691) (lf 134704671227992) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 7453232284685629177876) (lf 1007725) (lf 1007725))) (node (node (lf 1433735) (lf 9329164374) (lf 1433735) (lf 1433735)) (node (lf 11585104751532957909018) (lf 1053944574500323386) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844703002698) (lf 1103500668712976446) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3375405) (lf 7453277323980437848090) (lf 3375405) (lf 3375405))) (node (node (lf 6107160603) (lf 1035953265466703896) (lf 6107160603) (lf 6107160603)) (node (lf 4765294659) (lf 9150566961834990714964) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 7231817306008113594376) (lf 128108474179749) (lf 128108474179749)) (node (lf 3318163) (lf 7453376408669798318116) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981061849222) (lf 1032278) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745221) (lf 1103486371706159116) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 8560289124092278980616) (lf 974947) (lf 974947)) (node (lf 109960491499544) (lf 891820483728162884) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 319495) (lf 102263037575179) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 900819986804178998) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 1130525563267301412) (lf 121510599237781) (lf 121510599237781)) (node (lf 3252619) (lf 7305793440084505690132) (lf 3252619) (lf 3252619))) (node (node (lf 11879587985) (lf 128651317035015) (lf 11879587985) (lf 11879587985)) (node (lf 12953559227) (lf 9150485886046581620800) (lf 12953559227) (lf 12953559227)) (node (lf 6376087639) (lf 1130531063375659082) (lf 6376087639) (lf 6376087639)) (node (lf 3359035) (lf 792723705108496420) (lf 3359035) (lf 3359035))) (node (node (lf 2080595991) (lf 105565330604086) (lf 2080595991) (lf 2080595991)) (node (lf 11953868501719538221060) (lf 126452293746774) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504007367) (lf 7010501413119470108680) (lf 15504007367) (lf 15504007367)) (node (lf 3457383) (lf 7453340380972290916390) (lf 3457383) (lf 3457383))) (node (node (lf 129205167022243) (lf 819749695953223724) (lf 129205167022243) (lf 129205167022243)) (node (lf 972888033719779464) (lf 138001058529300) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023635) (lf 972865489838211084) (lf 2023635) (lf 2023635)) (node (lf 136347495104523) (lf 1044946171204337738) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 109960357789828) (lf 1053952273028038728) (lf 109960357789828) (lf 109960357789828)) (node (lf 1499191) (lf 100064014549046) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1130511270018580522) (lf 5973401685) (lf 5973401685)) (node (lf 3211535) (lf 972865490509299734) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 15435874328) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705567) (lf 8486529200181396406336) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520355442768) (lf 7453115184498247565320) (lf 193520355442768) (lf 193520355442768)) (node (lf 3457347) (lf 108864000491590) (lf 3457347) (lf 3457347))) (node (node (lf 6644097059) (lf 128655343566906) (lf 6644097059) (lf 6644097059)) (node (lf 8412670170696942895236) (lf 1130480481410842632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 7453277314084833198088) (lf 15638257865) (lf 15638257865)) (node (lf 3473785) (lf 7453340386469849055280) (lf 3473785) (lf 3473785))) (node (node (lf 11068262641749675245580) (lf 8633941012189639344172) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13624713357) (lf 1130512368188047382) (lf 13624713357) (lf 13624713357)) (node (lf 8121147447) (lf 972854491232206860) (lf 8121147447) (lf 8121147447)) (lf 15301640203))))) (node (node (node (node (node (lf 155653) (lf 15704612970) (lf 155653) (lf 155653)) (node (lf 97318390292621) (lf 8043681230626878980140) (lf 97318390292621) (lf 97318390292621)) (node (lf 13557596300) (lf 1130525562327777302) (lf 13557596300) (lf 13557596300)) (node (lf 7986798647) (lf 828744804740546580) (lf 7986798647) (lf 7986798647))) (node (node (lf 221195) (lf 116557561380948) (lf 221195) (lf 221195)) (node (lf 101717107957927) (lf 1026920779055136822) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901719) (lf 1130525563669954602) (lf 8120901719) (lf 8120901719)) (node (lf 3162391) (lf 828755799991205910) (lf 3162391) (lf 3162391))) (node (node (lf 5704458261) (lf 954857684640038936) (lf 5704458261) (lf 5704458261)) (node (lf 106115691372719) (lf 9150639008433912496192) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 5682263782215928414216) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 127555698163816) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 12885606464) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 137999447818248) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016073) (lf 882806691161735176) (lf 16712016073) (lf 16712016073)) (node (lf 3375485) (lf 891817192172601406) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1597575) (lf 837769590141796363) (lf 1597575) (lf 1597575)) (node (lf 4228243499) (lf 8634058105779951190060) (lf 4228243499) (lf 4228243499)) (node (lf 1827023) (lf 134701584220202) (lf 1827023) (lf 1827023)) (node (lf 1121531563521933496) (lf 87970862989332) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 385041) (lf 119856096297046) (lf 385041) (lf 385041)) (node (lf 136902151184567) (lf 8043681238323460374586) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354006204616) (lf 138001998348358) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522845) (lf 738678310154043418) (lf 3522845) (lf 3522845))) (node (node (lf 84023517546408279781031942) (lf 1035944469373550616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691323553) (lf 9150639012831959007304) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930430971973) (lf 7231799291609604079624) (lf 59930430971973) (lf 59930430971973)) (node (lf 3490133) (lf 1044953871544025176) (lf 3490133) (lf 3490133))) (node (node (lf 125355869642884) (lf 119860995244116) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 1130522262853320712) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639370194860933164) (lf 7969885227341442498568) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 1105944) (lf 111063023091786) (lf 1105944) (lf 1105944)))) (node (node (node (lf 11074084997) (lf 954865381221548043) (lf 11074084997) (lf 11074084997)) (node (lf 11215908654132681342992) (lf 9150422830154240180278) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 1103473179177041956) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007229) (lf 792714903646765076) (lf 2007229) (lf 2007229))) (node (node (lf 1140957193) (lf 1117012562409111563) (lf 1140957193) (lf 1140957193)) (node (lf 103916399648923) (lf 981886981804605498) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 1130525565414785092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211569) (lf 972878684917268506) (lf 3211569) (lf 3211569))) (node (node (lf 120409073868947) (lf 105564659515436) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 1053958869493825620) (lf 14161584323) (lf 14161584323)) (node (lf 1099005867796758692) (lf 738678308946083848) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3514795) (lf 8191327236412815376420) (lf 3514795) (lf 3514795))) (node (node (lf 58827831894059) (lf 14630764634) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874249) (lf 137998105182220) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007667) (lf 666609716033650700) (lf 1007667) (lf 1007667)) (node (lf 5771558923) (lf 972885277557784644) (lf 5771558923) (lf 5771558923)))) (node (node (node (lf 1630343) (lf 105562176667712) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 9150485880549023481910) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 1130507971215212582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 909808493958610964) (lf 3514795) (lf 3514795))) (node (node (lf 3422740499) (lf 136347898544139) (lf 3422740499) (lf 3422740499)) (node (lf 35738356244535) (lf 8634031095177303195712) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909938767) (lf 138004279394384) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211583) (lf 90170691551268) (lf 3211583) (lf 3211583))) (node (node (lf 6375858207) (lf 125356540198966) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 1026940570264436826) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 7969732104954111623176) (lf 135805189808295) (lf 135805189808295)) (node (lf 3482023) (lf 7453277332776530870314) (lf 3482023) (lf 3482023))) (node (node (lf 8633913991695749628042) (lf 819749698637578284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979639883) (lf 81372115501076) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 828755799320117260) (lf 1859795) (lf 1859795)) (lf 12214919222)))) (node (node (node (node (lf 286739) (lf 1106046) (lf 286739) (lf 286739)) (node (lf 103915728511117) (lf 900814491930394668) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1130494776270176282) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 7969669061156398088212) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269899) (lf 1026937272601968724) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 1116992771602710582) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882073) (lf 1103490772168654896) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326231) (lf 891813891356016662) (lf 3326231) (lf 3326231))) (node (node (lf 10000416900) (lf 981884780365135896) (lf 10000416900) (lf 10000416900)) (node (lf 105565935583406) (lf 8634031099575349706824) (lf 105565935583406) (lf 105565935583406)) (node (lf 15504023779) (lf 828743704423596040) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 999906880153960516) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 128655746220096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1130494775062216712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 58830516477995) (lf 972878683709308936) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473789) (lf 1044939579503476798) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1335443) (lf 100064618528822) (lf 1335443) (lf 1335443)) (node (lf 12819243183) (lf 1026915281496997932) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 16845832352) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 828752501322055700) (lf 1040507) (lf 1040507))) (node (node (lf 81605370723245044590002182) (lf 128651921014870) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16644513974) (lf 954865381355978810) (lf 16644513974) (lf 16644513974)) (node (lf 16644776136) (lf 134704671424600) (lf 16644776136) (lf 16644776136)) (node (lf 3260711) (lf 909815095994433562) (lf 3260711) (lf 3260711))) (node (node (lf 13745439023113) (lf 119852807929880) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288670369) (lf 1026937269984608340) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134568226422340206660) (lf 8191029983444245594120) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3424599) (lf 891813892295540772) (lf 3424599) (lf 3424599))) (node (node (lf 10847144907794593103878) (lf 136353669906516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 1103463281961631756) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892559) (lf 8191264170624869285896) (lf 1892559) (lf 1892559)) (node (lf 94567328481304) (lf 127555697705040) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 13221601413) (lf 981886979388424203) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 864791189785149494) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 1130507971080994852) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884832141406) (lf 909828289731313684) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 5435957257) (lf 119856096591962) (lf 5435957257) (lf 5435957257)) (node (lf 105015911211163) (lf 1053944575842664506) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 972886379418288198) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375413) (lf 882790194729222170) (lf 3375413) (lf 3375413))) (node (node (lf 981886983751221386) (lf 119858310889516) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235342531) (lf 1053962166686400598) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 909815094786473992) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424613) (lf 882806693175001126) (lf 3424613) (lf 3424613))) (node (node (lf 90068884532267569981440010) (lf 15301853284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128106595147973) (lf 137999447916564) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023669) (lf 7305604284502109274124) (lf 2023669) (lf 2023669)) (node (lf 125351036649483) (lf 8560289157077627813956) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 79791760533807327459983364) (lf 1116998268757737479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550824099) (lf 8486457137089800208438) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 134701315129382) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 8191327227616722354196) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 12482723864) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 1035933474257289280) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658223678075989245982) (lf 5460866824533992112136) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3350935) (lf 909818394931970086) (lf 3350935) (lf 3350935))) (node (node (lf 12886220944) (lf 12214845494) (lf 12886220944) (lf 12886220944)) (node (lf 125908377215173) (lf 9150639028225121796196) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 7010510420318724866056) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506547) (lf 7453376411968333201450) (lf 3506547) (lf 3506547))) (node (node (lf 59926672416811) (lf 8043618180232095678508) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698537163) (lf 1130488178931875862) (lf 14698537163) (lf 14698537163)) (node (lf 2040053) (lf 7453277316283856453644) (lf 2040053) (lf 2040053)) (lf 12886040640)))) (node (node (node (node (lf 1106053) (lf 954857688331354156) (lf 1106053) (lf 1106053)) (node (lf 846773498580123788) (lf 9150539918246993887276) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5302214727) (lf 1130507970409906202) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161192) (lf 7453178241490100633620) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3020038157) (lf 1053958870366240852) (lf 3020038157) (lf 3020038157)) (node (lf 105015642742935) (lf 8043645209526441345082) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 138000521101360) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 7453340372176197894166) (lf 3195163) (lf 3195163))) (node (node (lf 14228299908) (lf 1053944574500093976) (lf 14228299908) (lf 14228299908)) (node (lf 175926223028272) (lf 1026930672914841672) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 7453151213295266594824) (lf 15772475619) (lf 15772475619)) (node (lf 3342667) (lf 999907979665588294) (lf 3342667) (lf 3342667))) (node (node (lf 6778298373) (lf 13422477384) (lf 6778298373) (lf 6778298373)) (node (lf 927851487757353094) (lf 138001058430984) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13355992207350703931434) (lf 8191210127429340741640) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3383707) (lf 972885284000301124) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 1026920779927552054) (lf 1089541) (lf 1089541)) (node (lf 1433771) (lf 1116987274044571692) (lf 1433771) (lf 1433771)) (node (lf 5839151171) (lf 138002266587210) (lf 5839151171) (lf 5839151171)) (node (lf 2056427) (lf 7969732111551181389844) (lf 2056427) (lf 2056427))) (node (node (lf 1695889) (lf 136348770959446) (lf 1695889) (lf 1695889)) (node (lf 34638576115755) (lf 9150539925943575281722) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909905947) (lf 1130512370872401982) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244331) (lf 828755800259641370) (lf 3244331) (lf 3244331))) (node (node (lf 1261056275853246472) (lf 8456421400) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 869299194036617376) (lf 8412697198885266473044) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13134568226422339960868) (lf 6272586614173472079880) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3490139) (lf 7305793448880598712356) (lf 3490139) (lf 3490139))) (node (node (lf 127005875364007) (lf 15435874390) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 1103473177566429196) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908913) (lf 1044909887320621064) (lf 1908913) (lf 1908913)) (node (lf 105557411430411) (lf 7453376422963449479230) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 1105927) (lf 1116994970222805003) (lf 1105927) (lf 1105927)) (node (lf 11879686289) (lf 8633941017687197483062) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 134701180911652) (lf 119311307530389) (lf 119311307530389)) (node (lf 3187075) (lf 1044936278552674324) (lf 3187075) (lf 3187075))) (node (node (lf 11879456909) (lf 125353654730852) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150619963546) (lf 8043681241621995257920) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810651) (lf 134703731048522) (lf 1810651) (lf 1810651)) (node (lf 3506485) (lf 8191264180520473935898) (lf 3506485) (lf 3506485))) (node (node (lf 19059130380) (lf 136350985551916) (lf 19059130380) (lf 19059130380)) (node (lf 1613893) (lf 1117018059967332438) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1044923083607834632) (lf 16577798375) (lf 16577798375)) (node (lf 3359079) (lf 972878685722574886) (lf 3359079) (lf 3359079))) (node (node (lf 129204227498147) (lf 15704506474) (lf 129204227498147) (lf 129204227498147)) (node (lf 128106595131529) (lf 1130496974890811412) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007219) (lf 101165808320524) (lf 2007219) (lf 2007219)) (node (lf 128649974185995) (lf 8191327255104513048646) (lf 128649974185995) (lf 128649974185995)))) (node (node (node (lf 79174032212100) (lf 954873081225707592) (lf 79174032212100) (lf 79174032212100)) (node (lf 20669939732) (lf 1026920777310191670) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038939215151126) (lf 1130500274902138922) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293453) (lf 8191048005539336503318) (lf 3293453) (lf 3293453))) (node (node (lf 10403111059) (lf 704536) (lf 10403111059) (lf 10403111059)) (node (lf 34638576148511) (lf 8412697187890150195264) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827022) (lf 6493884492663606050824) (lf 1827022) (lf 1827022)) (node (lf 3506497) (lf 909823892490108976) (lf 3506497) (lf 3506497))) (node (node (lf 2885984291) (lf 12482953274) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 1117019159881777254) (lf 14295801989) (lf 14295801989)) (node (lf 136904835916005) (lf 7453250292487068925960) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408249) (lf 8560199070791429079082) (lf 3408249) (lf 3408249))) (node (node (lf 59926672416805) (lf 7822284272944942678060) (lf 59926672416805) (lf 59926672416805)) (node (lf 129207314768067) (lf 1130500273559961622) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523817079) (lf 7453367388276404027404) (lf 8523817079) (lf 8523817079)) (lf 704523)))) (node (node (node (node (lf 1597573) (lf 1026915282369413164) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 1053936877918928940) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 137999044706330) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456441) (lf 101165808386068) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11610988677) (lf 116557293273172) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925142) (lf 9150449853951027707962) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 1130531061630828592) (lf 5973286937) (lf 5973286937)) (node (lf 3391773) (lf 909809593470238742) (lf 3391773) (lf 3391773))) (node (node (lf 47830836387863) (lf 1026930672914726936) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691421881) (lf 8412697192288196706376) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442787) (lf 5682272789415183171592) (lf 15772442787) (lf 15772442787)) (node (lf 3375445) (lf 118757993939024) (lf 3375445) (lf 3375445))) (node (node (lf 125355869642914) (lf 128656283091016) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177349128326) (lf 1130514566271811592) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1126029114627145898) (lf 7969876220142187741192) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3506559) (lf 108863999836230) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630585349) (lf 100064618856502) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 837769592020877366) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 134705073881182) (lf 14698569923) (lf 14698569923)) (node (lf 25502367852) (lf 747678907372978196) (lf 25502367852) (lf 25502367852))) (node (node (lf 1695879) (lf 1026940568519524363) (lf 1695879) (lf 1695879)) (node (lf 11585104751532957843482) (lf 1116994970223034426) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696389844703002650) (lf 1130525565012131902) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3440941) (lf 882806692369694746) (lf 3440941) (lf 3440941))) (node (node (lf 6107389979) (lf 125352782102552) (lf 6107389979) (lf 6107389979)) (node (lf 5033746499) (lf 981901275455766612) (lf 5033746499) (lf 5033746499)) (node (lf 1099005867797004484) (lf 7453178234893030866952) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375457) (lf 891802891542118436) (lf 3375457) (lf 3375457))) (node (node (lf 1035927981531652230) (lf 125358956118106) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 1130507969470382092) (lf 48933166948361) (lf 48933166948361)) (node (lf 974931) (lf 5682263784414951669772) (lf 974931) (lf 974931)) (node (lf 116557292929048) (lf 7969885260326791331908) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 581639) (lf 102263910547514) (lf 581639) (lf 581639)) (node (lf 450611) (lf 8043681236124437119030) (lf 450611) (lf 450611)) (node (lf 119311307415701) (lf 1103475378334548006) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293443) (lf 7969876226739257507860) (lf 3293443) (lf 3293443))) (node (node (lf 1204243) (lf 128651921178730) (lf 1204243) (lf 1204243)) (node (lf 12685107373) (lf 900825487046672448) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 134704670638160) (lf 8523604059) (lf 8523604059)) (node (lf 3391803) (lf 101166076919844) (lf 3391803) (lf 3391803))) (node (node (lf 4228112411) (lf 109963377180726) (lf 4228112411) (lf 4228112411)) (node (lf 13490495683) (lf 1117021358502264918) (lf 13490495683) (lf 13490495683)) (node (lf 15504007335) (lf 7231862342004387381256) (lf 15504007335) (lf 15504007335)) (node (lf 3359083) (lf 7969849215037097885734) (lf 3359083) (lf 3359083))) (node (node (lf 6862972516324592599178) (lf 8043600165833586163756) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044945627757707400) (lf 1103486372243030036) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023603) (lf 6272631652368769122316) (lf 2023603) (lf 2023603)) (node (lf 9060728856) (lf 999917870841004112) (lf 9060728856) (lf 9060728856)))) (node (node (node (lf 109960827576454) (lf 1117002667811340360) (lf 109960827576454) (lf 109960827576454)) (node (lf 34638307680295) (lf 981884782781349942) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106603593) (lf 1130512369530224682) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 999887088273571862) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 15704342552) (lf 14161240211) (lf 14161240211)) (node (lf 96111964126363120197550110) (lf 8634103152771341254720) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 23623090264) (lf 630578719991365640) (lf 23623090264) (lf 23623090264)) (node (lf 3227973) (lf 111063023747146) (lf 3227973) (lf 3227973))) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1103463281693196296) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 792708306576998408) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506553) (lf 7453376415266868084784) (lf 3506553) (lf 3506553))) (node (node (lf 11068532857727317475340) (lf 9150449846254446313516) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14832722061) (lf 1130514567211335702) (lf 14832722061) (lf 14832722061)) (node (lf 8523800679) (lf 8191327223218675843084) (lf 8523800679) (lf 8523800679)) (lf 15301959780))))) (node (node (node (node (node (lf 286725) (lf 16644104312) (lf 286725) (lf 286725)) (node (lf 95119232770189) (lf 8412616112101741101100) (lf 95119232770189) (lf 95119232770189)) (node (lf 14765605004) (lf 1130531059885998102) (lf 14765605004) (lf 14765605004)) (node (lf 7986667575) (lf 7010438369321756573716) (lf 7986667575) (lf 7986667575))) (node (node (lf 352267) (lf 981901273039798283) (lf 352267) (lf 352267)) (node (lf 105015777091751) (lf 1035927978309894198) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401625) (lf 1130531061228175402) (lf 5973401625) (lf 5973401625)) (node (lf 3227927) (lf 7453250300183650320406) (lf 3227927) (lf 3227927))) (node (node (lf 5704458261) (lf 94563771711512) (lf 5704458261) (lf 5704458261)) (node (lf 105015911309487) (lf 1053947874377547840) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 720657313366704136) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 909831589071503422) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 119859653066816) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1103472077786349576) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020816129425608) (lf 891813890416492552) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391869) (lf 909831590682116158) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1204363) (lf 837769595577647158) (lf 1204363) (lf 1204363)) (node (lf 4228243495) (lf 981879285223211052) (lf 4228243495) (lf 4228243495)) (node (lf 5436465225) (lf 138000119103530) (lf 5436465225) (lf 5436465225)) (node (lf 1121531563521802424) (lf 972865490375082004) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 647179) (lf 125353386082390) (lf 647179) (lf 647179)) (node (lf 12886417590) (lf 8412616119798322495546) (lf 12886417590) (lf 12886417590)) (node (lf 14564360392) (lf 138002266783818) (lf 14564360392) (lf 14564360392)) (node (lf 3162407) (lf 765699907918315546) (lf 3162407) (lf 3162407))) (node (node (lf 100065692762246) (lf 1053958868151468056) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115557171377) (lf 1053952272424058952) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930430971941) (lf 7305586267904576503816) (lf 59930430971941) (lf 59930430971941)) (node (lf 3539285) (lf 1044957170078908510) (lf 3539285) (lf 3539285))) (node (node (lf 1368103) (lf 125358553464916) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1103503963624030216) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 8191246156226359771144) (lf 1925351) (lf 1925351)) (node (lf 196619) (lf 972888582535184458) (lf 196619) (lf 196619)))) (node (node (node (lf 13221568645) (lf 954865384912748602) (lf 13221568645) (lf 13221568645)) (node (lf 1369129474381430800) (lf 837769594705231926) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1531272257522516036) (lf 1130494776941264932) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1810621) (lf 7969786154746709934100) (lf 1810621) (lf 1810621))) (node (node (lf 3288473613) (lf 1117012563684425818) (lf 3288473613) (lf 3288473613)) (node (lf 103916399583387) (lf 1026922978078392378) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 1130514570432561222) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244337) (lf 999900282681540634) (lf 3244337) (lf 3244337))) (node (node (lf 102264984453258) (lf 109962706092076) (lf 102264984453258) (lf 102264984453258)) (node (lf 15235326147) (lf 1117009264277127252) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 101165808287752) (lf 1892455) (lf 1892455)) (node (lf 3539297) (lf 7453250308979743342630) (lf 3539297) (lf 3539297))) (node (node (lf 90067113590792198824411146) (lf 126459138850916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745161) (lf 1103503963892465676) (lf 57730333745161) (lf 57730333745161)) (node (lf 811059) (lf 7453160222693544607756) (lf 811059) (lf 811059)) (node (lf 9328836632) (lf 999906875724660804) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 1122313) (lf 105562445103168) (lf 1122313) (lf 1122313)) (node (lf 12550856883) (lf 900819989488533558) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834291348) (lf 1103490771497566246) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3383707) (lf 8191264177221939052564) (lf 3383707) (lf 3383707))) (node (node (lf 5570224147) (lf 136348771008632) (lf 5570224147) (lf 5570224147)) (node (lf 35738356244527) (lf 9150539929242110165056) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451415) (lf 1103503968992739416) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244351) (lf 972867690203643940) (lf 3244351) (lf 3244351))) (node (node (lf 12886220944) (lf 126456051843126) (lf 12886220944) (lf 12886220944)) (node (lf 14295834821) (lf 1035947769519194202) (lf 14295834821) (lf 14295834821)) (node (lf 9076843046387410583718) (lf 8191093033839028895752) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359091) (lf 909828291207708714) (lf 3359091) (lf 3359091))) (node (node (lf 1417261) (lf 7379535393577343860780) (lf 1417261) (lf 1417261)) (node (lf 58829979607107) (lf 137998642053140) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 7453250294686092181516) (lf 1859763) (lf 1859763)) (lf 12214255627)))) (node (node (node (node (lf 548883) (lf 1138814) (lf 548883) (lf 548883)) (node (lf 103915460010125) (lf 954857684774584364) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 1130496975293464602) (lf 5436465227) (lf 5436465227)) (node (lf 136356019617974) (lf 8191029990041315360788) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1400971) (lf 1035944471856726100) (lf 1400971) (lf 1400971)) (node (lf 105015642841255) (lf 7379562422871689527354) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385289) (lf 1130512369932877872) (lf 5973385289) (lf 5973385289)) (node (lf 3408153) (lf 909828289865531414) (lf 3408153) (lf 3408153))) (node (node (lf 14228299922) (lf 1053942375476805656) (lf 14228299922) (lf 14228299922)) (node (lf 105565935550638) (lf 9150539933640156676168) (lf 105565935550638) (lf 105565935550638)) (node (lf 15772459235) (lf 7010429355525432049672) (lf 15772459235) (lf 15772459235)) (node (lf 3244363) (lf 1044942876427747396) (lf 3244363) (lf 3244363))) (node (node (lf 1351717) (lf 136352327729216) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1130496974085505032) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355992207901063921738) (lf 999900281473581064) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3506557) (lf 891820490707484740) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1597587) (lf 100064886964278) (lf 1597587) (lf 1597587)) (node (lf 1450159) (lf 1035922480751755308) (lf 1450159) (lf 1450159)) (node (lf 5839167571) (lf 138001461280830) (lf 5839167571) (lf 5839167571)) (node (lf 1007723) (lf 7231862348601457147924) (lf 1007723) (lf 1007723))) (node (node (lf 1187979) (lf 128652189450326) (lf 1187979) (lf 1187979)) (node (lf 136352328261814) (lf 8043735281518988918842) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006204616) (lf 138003206307928) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309863) (lf 972865490777735194) (lf 3309863) (lf 3309863))) (node (node (lf 48929945346057) (lf 125351037157400) (lf 48929945346057) (lf 48929945346057)) (node (lf 869299194305118384) (lf 1053958868151484500) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568226422340206628) (lf 8559964864919107715080) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3359067) (lf 909828290805055524) (lf 3359067) (lf 3359067))) (node (node (lf 10847144912193109417990) (lf 14228111444) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745223) (lf 1103464381473275916) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892527) (lf 8560199052099731406856) (lf 1892527) (lf 1892527)) (node (lf 100064886702104) (lf 999917876880851032) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 11074183301) (lf 981886982677020730) (lf 11074183301) (lf 11074183301)) (node (lf 12953460911) (lf 8043645207327418089526) (lf 12953460911) (lf 12953460911)) (node (lf 1531272257522401300) (lf 1103490771363348516) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1720444884832141374) (lf 101165002522644) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 5436219409) (lf 1117018059967332363) (lf 5436219409) (lf 5436219409)) (node (lf 102816351084699) (lf 1116994970625966138) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224362949183415074970) (lf 1103503967784779846) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391797) (lf 8560172040397571784730) (lf 3391797) (lf 3391797))) (node (node (lf 1812111373) (lf 125355869110316) (lf 1812111373) (lf 1812111373)) (node (lf 14161633475) (lf 1117012562409111638) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238713586335814) (lf 87970057682952) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3457381) (lf 891813892429758502) (lf 3457381) (lf 3457381))) (node (node (lf 96218878664867) (lf 136354877866086) (lf 96218878664867) (lf 96218878664867)) (node (lf 128107668906183) (lf 1103472078591655956) (lf 128107668906183) (lf 128107668906183)) (node (lf 2056437) (lf 7453178237092054122508) (lf 2056437) (lf 2056437)) (node (lf 125353654517784) (lf 972886377069412422) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 9740205138888510980100) (lf 1116998269764829248) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550824083) (lf 8634031089679745056822) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 137999850012710) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 828747003898052630) (lf 3178765) (lf 3178765))) (node (node (lf 10403094675) (lf 12885426200) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956079) (lf 1053947873035206720) (lf 69823350956079) (lf 69823350956079)) (node (lf 14967062734) (lf 5534653800828964536328) (lf 14967062734) (lf 14967062734)) (node (lf 3375425) (lf 101166479573034) (lf 3375425) (lf 3375425))) (node (node (lf 12886220944) (lf 105565599039546) (lf 12886220944) (lf 12886220944)) (node (lf 117111478853765) (lf 1053967665586847844) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755017) (lf 7453232278088559411208) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539315) (lf 909820588586516522) (lf 3539315) (lf 3539315))) (node (node (lf 24741897609229) (lf 8633913990591875072044) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 137999447932950) (lf 14698504387) (lf 14698504387)) (node (lf 2007269) (lf 909828289194442764) (lf 2007269) (lf 2007269)) (lf 13422878792)))) (node (node (node (node (lf 1138821) (lf 94567328825388) (lf 1138821) (lf 1138821)) (node (lf 846771849111306380) (lf 954857687458938924) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989323) (lf 1130511268944838682) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 738678309751390228) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 9887652990688889487364) (lf 1117009264881107028) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135802505322647) (lf 8412580091001303466042) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972287513) (lf 1103500667773452336) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277083) (lf 8191210135125922136086) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 954868679756480536) (lf 1237015) (lf 1237015)) (node (lf 21475369022) (lf 1053952271081717832) (lf 21475369022) (lf 21475369022)) (node (lf 15504007363) (lf 666607517010395144) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 1044943975939375174) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565667) (lf 119860189937736) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 1130507969201946632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442827) (lf 7305793433487435923464) (lf 15772442827) (lf 15772442827)) (node (lf 3408255) (lf 999906881764573252) (lf 3408255) (lf 3408255)))) (node (node (node (lf 872488965) (lf 1035927978913873974) (lf 872488965) (lf 872488965)) (node (lf 12819226791) (lf 7084387493895012302902) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 16442982480) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 8191093040436098662420) (lf 2056411) (lf 2056411))) (node (node (lf 1433739) (lf 9060728918) (lf 1433739) (lf 1433739)) (node (lf 34638576050203) (lf 954865384040333370) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1130514569895690302) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 7453250302382673575962) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 1053962166686400536) (lf 1269787) (lf 1269787)) (node (lf 869298094524989600) (lf 8486484175180238897236) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 128108474425541) (lf 828747002958528520) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539291) (lf 7453367401470543560740) (lf 3539291) (lf 3539291))) (node (node (lf 819750800901554310) (lf 15704342614) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874309) (lf 1130494775330652172) (lf 57729796874309) (lf 57729796874309)) (node (lf 1900720) (lf 8191327221019652587528) (lf 1900720) (lf 1900720)) (node (lf 109960223064088) (lf 7969885257028256448574) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 73735) (lf 1116994971498381370) (lf 73735) (lf 73735)) (node (lf 12953460881) (lf 9150449851752004452406) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 137999715794980) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 7453340371076686266388) (lf 3195139) (lf 3195139))) (node (node (lf 10805715081) (lf 1117021358502264843) (lf 10805715081) (lf 10805715081)) (node (lf 9224218816401005428890) (lf 8412616123096857378880) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810645) (lf 138002265931850) (lf 1810645) (lf 1810645)) (node (lf 3522869) (lf 1044919782925271066) (lf 3522869) (lf 3522869))) (node (node (lf 156132396138508) (lf 11543756844) (lf 156132396138508) (lf 156132396138508)) (node (lf 55531042054213) (lf 125352782102614) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257863) (lf 6125057697579801018376) (lf 15638257863) (lf 15638257863)) (node (lf 3408231) (lf 999900283486847014) (lf 3408231) (lf 3408231))) (node (node (lf 129205167038635) (lf 16644030584) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906121) (lf 134702523645972) (lf 128107668906121) (lf 128107668906121)) (node (lf 2056439) (lf 891800696545394700) (lf 2056439) (lf 2056439)) (node (lf 128652189450264) (lf 8560262136579375169606) (lf 128652189450264) (lf 128652189450264)))) (node (node (node (lf 900799099506311300) (lf 109960223178824) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 169328146415636) (lf 1053942375477067830) (lf 169328146415636) (lf 169328146415636)) (node (lf 103367511432038939215052822) (lf 138001058709546) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326221) (lf 101165808402454) (lf 3326221) (lf 3326221))) (node (node (lf 12013723795) (lf 14630469656) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705591) (lf 9150566950839874437184) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967062734) (lf 828739306377019400) (lf 14967062734) (lf 14967062734)) (node (lf 3522881) (lf 104465953980478) (lf 3522881) (lf 3522881))) (node (node (lf 2886000675) (lf 119859250413626) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 1117021358905032810) (lf 15369543813) (lf 15369543813)) (node (lf 128108608659657) (lf 8191120055436793167880) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424633) (lf 909828291610361904) (lf 3424633) (lf 3424633))) (node (node (lf 59926672416781) (lf 864785692227010604) (lf 59926672416781) (lf 59926672416781)) (node (lf 8634058124478159274122) (lf 138001058545686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147495) (lf 7453376395475658784780) (lf 8121147495) (lf 8121147495)) (lf 1138774)))) (node (node (node (node (lf 1138823) (lf 1053936877918584839) (lf 1138823) (lf 1138823)) (node (lf 3288719399) (lf 1116987273641639980) (lf 3288719399) (lf 3288719399)) (node (lf 1695947) (lf 1130525562596212762) (lf 1695947) (lf 1695947)) (node (lf 136905775325369) (lf 855771900063236116) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 774698310208405636) (lf 116556688949259) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9076626847213796245654) (lf 864793391492759610) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 138001461477438) (lf 8120901657) (lf 8120901657)) (node (lf 3440925) (lf 8191264178321450680342) (lf 3440925) (lf 3440925))) (node (node (lf 47832447000599) (lf 1117002666804314136) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691421857) (lf 9150566955237920948296) (lf 106115691421857) (lf 106115691421857)) (node (lf 8634112179769926238370) (lf 6272568599774962565128) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391829) (lf 122056528871504) (lf 3391829) (lf 3391829))) (node (node (lf 1026915284114751620) (lf 136352864600136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 137997836746760) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 8191237149027105013768) (lf 7315742821) (lf 7315742821)) (node (lf 3539327) (lf 972886383511928902) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2483134469) (lf 864793387331960843) (lf 2483134469) (lf 2483134469)) (node (lf 11215908654132681342992) (lf 8043618185729653817398) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 138003608764510) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 7453250299084138692628) (lf 2056413) (lf 2056413))) (node (node (lf 1695919) (lf 1026940571136852058) (lf 1695919) (lf 1695919)) (node (lf 11585104749883086422042) (lf 102263037804602) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696389844702937114) (lf 1130531062570352702) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3506477) (lf 891813891624452122) (lf 3506477) (lf 3506477))) (node (node (lf 50029859659795) (lf 128651317035032) (lf 50029859659795) (lf 50029859659795)) (node (lf 97322144410151951708749891) (lf 9150611997831264501844) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099005867797004452) (lf 693629114774667272) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408225) (lf 7969885242734605287460) (lf 3408225) (lf 3408225))) (node (node (lf 8486322024707295297670) (lf 126458467762266) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 1103490769752735756) (lf 57729259970569) (lf 57729259970569)) (node (lf 974899) (lf 720657313635139596) (lf 974899) (lf 974899)) (node (lf 116553869885451) (lf 8560181070686570725444) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 1122439) (lf 900825487650652224) (lf 1122439) (lf 1122439)) (node (lf 483379) (lf 8412616117599299239990) (lf 483379) (lf 483379)) (node (lf 9003002018649834406084) (lf 1130496976098770982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 891794095449096212) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 128651317035019) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 954868679890862144) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 118755510911056) (lf 6376054863) (lf 6376054863)) (node (lf 3440955) (lf 882795697656070180) (lf 3440955) (lf 3440955))) (node (node (lf 6375596059) (lf 116560447045686) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 128651317035094) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 7305649318299359805448) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457387) (lf 909818389563260966) (lf 3457387) (lf 3457387))) (node (node (lf 8633859947400709554314) (lf 8412535047308448284716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258696) (lf 1130512368053829652) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2056419) (lf 7453223273088327909388) (lf 2056419) (lf 2056419)) (node (lf 11543085063) (lf 1044953867785797712) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 109960827576452) (lf 1117002666804314123) (lf 109960827576452) (lf 109960827576452)) (node (lf 34638307581975) (lf 8486529194683838267446) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 1130514568553513002) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 828752501456273430) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 16643981336) (lf 1220629) (lf 1220629)) (node (lf 96114251522628260181950494) (lf 1026926276613275712) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 23623090256) (lf 7969624018563054534664) (lf 23623090256) (lf 23623090256)) (node (lf 3162439) (lf 12349341776) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 12483280954) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 1130484879457419272) (lf 47833655337027) (lf 47833655337027)) (node (lf 16712016101) (lf 7969786148149640167432) (lf 16712016101) (lf 16712016101)) (node (lf 3539321) (lf 7969885249331675054128) (lf 3539321) (lf 3539321))) (node (node (lf 11068532859376786243596) (lf 864785694911365164) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14832672909) (lf 137998776270870) (lf 14832672909) (lf 14832672909)) (node (lf 8523800663) (lf 5682272796012252938260) (lf 8523800663) (lf 8523800663)) (lf 15435874315))))) (node (node (node (node (node (lf 548869) (lf 16643981323) (lf 548869) (lf 548869)) (node (lf 103915460059277) (lf 8633977040986658373676) (lf 103915460059277) (lf 103915460059277)) (node (lf 120959836651660) (lf 137999447965722) (lf 120959836651660) (lf 120959836651660)) (node (lf 16712130791) (lf 7453160227091591118868) (lf 16712130791) (lf 16712130791))) (node (node (lf 614411) (lf 1026937272333533268) (lf 614411) (lf 614411)) (node (lf 105015777091735) (lf 9150639002936354357302) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 138001058758704) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277079) (lf 828759098526138390) (lf 3277079) (lf 3277079))) (node (node (lf 172037) (lf 94566456066072) (lf 172037) (lf 172037)) (node (lf 864796144299327662) (lf 1116998269160849472) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6778806339) (lf 6124985639985762959368) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 891820489096872004) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 125357211287616) (lf 15235080355) (lf 15235080355)) (node (lf 56630151012419) (lf 1130493675550572552) (lf 56630151012419) (lf 56630151012419)) (node (lf 1925227) (lf 909828288926007304) (lf 1925227) (lf 1925227)) (node (lf 3416479) (lf 972881985465417790) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 900819990092513334) (lf 1335435) (lf 1335435)) (node (lf 11879702699) (lf 8486529189186280128556) (lf 11879702699) (lf 11879702699)) (node (lf 5436416017) (lf 134701986873392) (lf 5436416017) (lf 5436416017)) (node (lf 1121530463204868280) (lf 999887088139354132) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 385055) (lf 125353654517846) (lf 385055) (lf 385055)) (node (lf 136352328261814) (lf 9150485882748046737466) (lf 136352328261814) (lf 136352328261814)) (node (lf 16644776148) (lf 16443179088) (lf 16644776148) (lf 16644776148)) (node (lf 3211559) (lf 101165808435226) (lf 3211559) (lf 3211559))) (node (node (lf 10134634630) (lf 1117009263874179096) (lf 10134634630) (lf 10134634630)) (node (lf 106115557171361) (lf 1117002667207360584) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731139018789) (lf 7453160220494521352200) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359063) (lf 7453232293481722200100) (lf 3359063) (lf 3359063))) (node (node (lf 56628540137507) (lf 126458065109076) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852103) (lf 1130525561388253192) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925327) (lf 8560181037701221892104) (lf 1925327) (lf 1925327)) (node (lf 1138712) (lf 118759604551760) (lf 1138712) (lf 1138712)))) (node (node (node (lf 10000375941) (lf 102263641784378) (lf 10000375941) (lf 10000375941)) (node (lf 1369129474381414416) (lf 7379562420672666271798) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1531272257522515988) (lf 1103478676735262756) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 137455329837244) (lf 882806691967041556) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 5435957261) (lf 119855828156506) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276715) (lf 1035930177333149754) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675210) (lf 134703462613062) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260721) (lf 7453340374375221149722) (lf 3260721) (lf 3260721))) (node (node (lf 119857170497674) (lf 116559775957036) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624729795) (lf 1026940568519524438) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 882793497022201864) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375461) (lf 7453277330577507614758) (lf 3375461) (lf 3375461))) (node (node (lf 90068884478223274941366282) (lf 128658162139236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527523827993837576) (lf 134700913033236) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 679987) (lf 6051225687487578062860) (lf 679987) (lf 679987)) (node (lf 119852807421963) (lf 1044942872669454404) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 40133852209157) (lf 981890277923356683) (lf 40133852209157) (lf 40133852209157)) (node (lf 12282388643) (lf 8043735279319965663286) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 1130512369261789222) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 972858889278717972) (lf 3178761) (lf 3178761))) (node (node (lf 3422773267) (lf 11543085080) (lf 3422773267) (lf 3422773267)) (node (lf 35738356244511) (lf 954868682575216704) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451407) (lf 1130525566756962392) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277119) (lf 999889287967916068) (lf 3277119) (lf 3277119))) (node (node (lf 1319056) (lf 128655075131446) (lf 1319056) (lf 1319056)) (node (lf 15369576645) (lf 1053962168028708954) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 6272640657369000624136) (lf 1908841) (lf 1908841)) (node (lf 3391859) (lf 7453340383171314171946) (lf 3391859) (lf 3391859))) (node (node (lf 26941055131685) (lf 7822257251347178405932) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175256455500754599946) (lf 1103500665894404116) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 8191120057635816423436) (lf 1728691) (lf 1728691)) (lf 12214951990)))) (node (node (node (node (lf 548899) (lf 819749699509993516) (lf 548899) (lf 548899)) (node (lf 846773498580123812) (lf 8043735273822407524396) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465223) (lf 1130500273828397082) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 720660612706942996) (lf 2039929) (lf 2039929))) (node (node (lf 1663115) (lf 1053958870097805396) (lf 1663115) (lf 1663115)) (node (lf 105015642841239) (lf 7822284280641524072506) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 1130514568956166192) (lf 8120901717) (lf 8120901717)) (node (lf 3490073) (lf 101165136740374) (lf 3490073) (lf 3490073))) (node (node (lf 116558232961156) (lf 954865381221548056) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015844192430) (lf 954873080621727816) (lf 105015844192430) (lf 105015844192430)) (node (lf 15369789635) (lf 7231790284410349322248) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 108862389223494) (lf 3260747) (lf 3260747))) (node (node (lf 6778298403) (lf 12885934144) (lf 6778298403) (lf 6778298403)) (node (lf 98531217821735768159698950) (lf 1103478674856214536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355992207901063921706) (lf 1044936277747367944) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 3539325) (lf 909834889216999492) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597603) (lf 981884780365135883) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 9150638997438796218412) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 138001998151750) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 7305649324896429572116) (lf 1007707) (lf 1007707))) (node (node (lf 1187975) (lf 136348502523990) (lf 1187975) (lf 1187975)) (node (lf 16644571321) (lf 8486457139288823463994) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 138003608961118) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 7453223280784909303834) (lf 3162411) (lf 3162411))) (node (node (lf 1261056275853262868) (lf 128649974693912) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 869299194305118368) (lf 1117009263874195540) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134550210374361710628) (lf 720660611901636616) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391835) (lf 101166076264484) (lf 3391835) (lf 3391835))) (node (node (lf 88859811120685952352403462) (lf 14630469718) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1130488178260787212) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772475599) (lf 972852292208951304) (lf 15772475599) (lf 15772475599)) (node (lf 102258473893899) (lf 1044953873154637912) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 13221666949) (lf 1026922976333217803) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766673) (lf 8412580088802280210486) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237843) (lf 1130512369127571492) (lf 121510599237843) (lf 121510599237843)) (node (lf 14093884496544902398014) (lf 972878684514615316) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 9731940489) (lf 125353386295396) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150620029098) (lf 7822320312737077985344) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 1130525565549002822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424565) (lf 7453376403172240179226) (lf 3424565) (lf 3424565))) (node (node (lf 156132396138508) (lf 126455380754476) (lf 156132396138508) (lf 156132396138508)) (node (lf 15235375299) (lf 119855223881814) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238713586335782) (lf 972865489569775624) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3506533) (lf 909828290939273254) (lf 3506533) (lf 3506533))) (node (node (lf 102816082665643) (lf 15436071014) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107668906181) (lf 738671711003901972) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007267) (lf 693631313797922828) (lf 2007267) (lf 2007267)) (node (lf 126452897726488) (lf 999907975236288582) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 9740205143287027277830) (lf 1116998270033264704) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 837769598262853778) (lf 954863185017077814) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65426780905495) (lf 1103503965637296166) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195149) (lf 7010456384819777716246) (lf 3195149) (lf 3195149))) (node (node (lf 12013707411) (lf 13422362648) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956063) (lf 1116998268757917760) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827034) (lf 5682227753418909384712) (lf 1827034) (lf 1827034)) (node (lf 3408193) (lf 909820593955225642) (lf 3408193) (lf 3408193))) (node (node (lf 1335331) (lf 109963645616186) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 1117018060370149476) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738633) (lf 8191102041038283653128) (lf 66527500738633) (lf 66527500738633)) (node (lf 3252619) (lf 7969903260431649685546) (lf 3252619) (lf 3252619))) (node (node (lf 59926403964941) (lf 9150422824656682041388) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772246211) (lf 1130494776001740822) (lf 15772246211) (lf 15772246211)) (node (lf 2007253) (lf 101164465651724) (lf 2007253) (lf 2007253)) (lf 14228185172)))) (node (node (node (node (lf 1204357) (lf 981879286095626284) (lf 1204357) (lf 1204357)) (node (lf 846773498580074636) (lf 981879282807259180) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 1130512368456482842) (lf 6375989319) (lf 6375989319)) (node (lf 206716307046488) (lf 747685509006147604) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 9731940485) (lf 1117009263874179083) (lf 9731940485) (lf 9731940485)) (node (lf 7010591510958326464662) (lf 8486367067296275890234) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 1103503966308384816) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293467) (lf 882787995705966614) (lf 3293467) (lf 3293467))) (node (node (lf 30238247673875) (lf 954873077803057176) (lf 30238247673875) (lf 30238247673875)) (node (lf 175926223028272) (lf 1117002666804428872) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 7969660047360073564168) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 111061412479050) (lf 3244369) (lf 3244369))) (node (node (lf 125905692565637) (lf 125357748158536) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035937878814244998) (lf 1130511267736879112) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15772442795) (lf 7453367386077380771848) (lf 15772442795) (lf 15772442795)) (node (lf 3441023) (lf 1044942878038360132) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1409359877) (lf 1053942377691824182) (lf 1409359877) (lf 1409359877)) (node (lf 1433767) (lf 7379535399074901999670) (lf 1433767) (lf 1433767)) (node (lf 14295916739) (lf 16845635664) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 8560027921910960783380) (lf 2056379) (lf 2056379))) (node (node (lf 1695883) (lf 8456421387) (lf 1695883) (lf 1695883)) (node (lf 11585104751532957909034) (lf 981886979388653626) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 50033349713947) (lf 138001460625470) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 8191120065332397817882) (lf 3309867) (lf 3309867))) (node (node (lf 3959676955) (lf 119855223881752) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 8634058127770183745620) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 7010456377123196321800) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277151) (lf 882795692287361060) (lf 3277151) (lf 3277151))) (node (node (lf 1035923583015338118) (lf 16643981398) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 1130496974353940492) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007735) (lf 8560262102494514708488) (lf 1007735) (lf 1007735)) (node (lf 109955994812427) (lf 8560262132181328658494) (lf 109955994812427) (lf 109955994812427)))) (node (node (node (lf 188423) (lf 102263642112058) (lf 188423) (lf 188423)) (node (lf 864788446912544912) (lf 864791192469504054) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237829) (lf 1103503965503078436) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227907) (lf 7969849205141493235732) (lf 3227907) (lf 3227907))) (node (node (lf 11879456905) (lf 1117021359777448042) (lf 11879456905) (lf 11879456905)) (node (lf 9224227823600260169882) (lf 8633977051981774651456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1130525565817438282) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 765702107344224292) (lf 3359031) (lf 3359031))) (node (node (lf 19059081228) (lf 102266795671606) (lf 19059081228) (lf 19059081228)) (node (lf 55531042021381) (lf 1117019159478976598) (lf 55531042021381) (lf 55531042021381)) (node (lf 15638257831) (lf 828752500516749320) (lf 15638257831) (lf 15638257831)) (node (lf 3424615) (lf 1044936279760633894) (lf 3424615) (lf 3424615))) (node (node (lf 129205167055019) (lf 7822239236948668891180) (lf 129205167055019) (lf 129205167055019)) (node (lf 1044953874296258756) (lf 101165002874900) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2023651) (lf 909815095054909452) (lf 2023651) (lf 2023651)) (node (lf 136348502523928) (lf 8560289158177139441734) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 900799099506311300) (lf 1026930675263766600) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 20669825044) (lf 1116992771199778870) (lf 20669825044) (lf 20669825044)) (node (lf 1777753) (lf 1130507971483648042) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 909815095725998102) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 15301640216) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705583) (lf 981890280339488832) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376071249) (lf 7010393326728413020168) (lf 6376071249) (lf 6376071249)) (node (lf 3547567) (lf 107764488863812) (lf 3547567) (lf 3547567))) (node (node (lf 3422871587) (lf 125356808634426) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 1103458883646619656) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016103) (lf 828759097586614280) (lf 16712016103) (lf 16712016103)) (node (lf 3449251) (lf 101166881570864) (lf 3449251) (lf 3449251))) (node (node (lf 59926403915789) (lf 8412580083304722071596) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832722117) (lf 1130507970141470742) (lf 14832722117) (lf 14832722117)) (node (lf 8121147479) (lf 7969885229540465754124) (lf 8121147479) (lf 8121147479)) (lf 14630871130)))) (node (node (node (node (lf 1204359) (lf 1116987273641295883) (lf 1204359) (lf 1204359)) (node (lf 4228259887) (lf 94566456410156) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 1130531060154433562) (lf 14966972615) (lf 14966972615)) (node (lf 136904835801273) (lf 891800697082265620) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 139275) (lf 119855827861590) (lf 139275) (lf 139275)) (node (lf 9076653869361651826838) (lf 7822320309438543102010) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426767385) (lf 134703329247300) (lf 66526426767385) (lf 66526426767385)) (node (lf 3473693) (lf 999881586957221910) (lf 3473693) (lf 3473693))) (node (node (lf 84022336846697872777953286) (lf 116554004594712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691389105) (lf 981894678385999944) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 828744803935240200) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 127554087092304) (lf 3424597) (lf 3424597))) (node (node (lf 125355399856260) (lf 13422805064) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 1103500665089097736) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742765) (lf 8560172030501967134728) (lf 7315742765) (lf 7315742765)) (node (lf 125353386082315) (lf 999907981276201030) (lf 125353386082315) (lf 125353386082315)))) (node (node (node (lf 9463472261) (lf 864793392365174842) (lf 9463472261) (lf 9463472261)) (node (lf 1369129474381430828) (lf 8412553067204515938358) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 981901281160872082) (lf 134705744969832) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056381) (lf 8191120062033862934548) (lf 2056381) (lf 2056381))) (node (node (lf 927837190414745734) (lf 1053962166686400523) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105016045559963) (lf 8486484160886587736122) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388194831515674) (lf 1130512371275055172) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522861) (lf 909828290133966874) (lf 3522861) (lf 3522861))) (node (node (lf 50031738740763) (lf 100067101294636) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 9150621005030519259220) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 8191047997842755108872) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440993) (lf 8560181053094384680996) (lf 3440993) (lf 3440993))) (node (node (lf 1400875) (lf 128657491050586) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 1130512367516958732) (lf 57730333810761) (lf 57730333810761)) (node (lf 1007715) (lf 828743704692031500) (lf 1007715) (lf 1007715)) (node (lf 116557561364504) (lf 909834882237677636) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1237127) (lf 954868683179196480) (lf 1237127) (lf 1237127)) (node (lf 417827) (lf 8486403093894271664182) (lf 417827) (lf 417827)) (node (lf 9003002018649834406036) (lf 1130500274633703462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3350935) (lf 7969885233938512265236) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 136347898544135) (lf 1812111379) (lf 1812111379)) (node (lf 105565801365676) (lf 8043735284817523802176) (lf 105565801365676) (lf 105565801365676)) (node (lf 8523604055) (lf 134705073340496) (lf 8523604055) (lf 8523604055)) (node (lf 3506491) (lf 891802896910827556) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 12214517814) (lf 4228112407) (lf 4228112407)) (node (lf 14295802051) (lf 136347898544214) (lf 14295802051) (lf 14295802051)) (node (lf 16577781927) (lf 7453223270889304653832) (lf 16577781927) (lf 16577781927)) (node (lf 3342701) (lf 999890383050244134) (lf 3342701) (lf 3342701))) (node (node (lf 8633913991695816810634) (lf 8633895976193365557292) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1044953874296242312) (lf 1130514567077117972) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2056403) (lf 828753600296828940) (lf 2056403) (lf 2056403)) (node (lf 11543085067) (lf 1044957166320730192) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1138699) (lf 109960223506504) (lf 1138699) (lf 1138699)) (node (lf 65425170161703) (lf 8634103147273783115830) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106603545) (lf 134701583564842) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293455) (lf 7453223278585886048278) (lf 3293455) (lf 3293455))) (node (node (lf 172051) (lf 1032216) (lf 172051) (lf 172051)) (node (lf 106115691405495) (lf 9150620994035402981440) (lf 106115691405495) (lf 106115691405495)) (node (lf 23623041104) (lf 8190984947447971807240) (lf 23623041104) (lf 23623041104)) (node (lf 3211591) (lf 118759605141592) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 109964048269376) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 1130485978969063432) (lf 56629748359235) (lf 56629748359235)) (node (lf 15638241481) (lf 8191147077034557440008) (lf 15638241481) (lf 15638241481)) (node (lf 3187075) (lf 972874282441506864) (lf 3187075) (lf 3187075))) (node (node (lf 97318390292645) (lf 7822320301741961707564) (lf 97318390292645) (lf 97318390292645)) (node (lf 14765605060) (lf 1103500666028621846) (lf 14765605060) (lf 14765605060)) (node (lf 8523800631) (lf 720658413683654676) (lf 8523800631) (lf 8523800631)) (lf 15436177510))))))
set_option maxRecDepth 524288 in
private def p28803 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x437c31b830f050a30821f1c0cf0cbd01e61f1823921be08ec5e5805d0c6601cc03c80b30b6215e42da50cf80be433a1f1c1a307c6429c884823921be45548bc90f91849446e319911b0b6143e611c821d00b218cc0ba90f9081616c42a2903f22590f8e01680250472437c8aa9179043a069402c81a30c6a18cc31b830b0622252c4a887df2182102c1f185b107ea151489d8c7ca2f308e486f86350c6e0c3c14390c922a345445f65177838e45d605590e30d6145ce3bf86aea2e318d43198c7d208e31ea8b7c08d046218dc31981df03c607940b790f8a2db02ac8b5d111218945a63b786a8a2cf2fc45e98b8d0256047a8b2c321203d2f2e00b803f0082429c5d8cbb1179605346035163850e457a8b0c76f0cd1457e02f8128a2bb18d43198b9b208e2e628a7c059229d456e02b80ab2226048a8acc7930db1455e1a08408a2ab03245c15153a126184a8a8c159180d446635891190481453e01b8068a29b18dc2f085d521be0a7418750bfa17e09028a5c2792189400e2e4863b20061d92332c6650c9d45263329096a28f021402c8175225a45160e391438d4e45063c086b0a2234444354513f80b244b289ec41f225144ee6348b9b225a032481f510b8cee1dfc3364705818a1a960f882408cbf022401f809c8cbb1c1c055865f0d01194e35286ad0ca619743338705221544e633d80aa8cb302ac33b867b0ca6196433387012217442c036513781560e2c33d91358ede1c02897d0c30c6e0c2c187831104f2091436086530cee1a9405581ad225d44ce352912ca263016402d8c66a25f04fc605512d82ea06aa895c33b08da0e3a894c63509e9449e01581e2a24b016431b8633035243140b78c730462078a861c08b2185448e8238ccea243036c07090a71819447e60b9047183144760348003023d446e20590c08cdf19bc88cc7810d85445e0208072a22b1dbc34251138d0a44463b7867aa21f443460e816117d544360ac815d1805442e003838aa213020c0428c0ca20f03340648b9ca177022485d510580c201ca85ed0bd0ccd440e2368122a20308d40308285036943fe3b08694a1fb18dc18f8285061143ee13c831121e943e610e80590c6e02ac860867b0622196418486a904f206a287bc159023d43d611e903d035143ce3bf86a4a1e31e0434950ef8c7e18dc3198213042e023411890eaa1db085c875c17d03c543a620d84f4a1cf1dfc37e50e5881e016c0ae80ab0cf6196438084d90711438e3c08678a1c318dc1158323061542c631f8637216142e62f085d500be018414e90b8a1bf18dc190830aa1bb033c03950db8092027286cc0eb0249435e34387610d55435608f80690d071a0c3bf8666834718dc319808d0345408e0479022a1a7197435650d1807e01ca867c2870249433635680ab0cba19fa861c6370c6a430a0d1c23103bd066e0cd80190345432e31b86352193022c0a450c787a242d2862c1750351430e079814aa18308f485fc0ab0d8242f63bf8676a177011c04e50b98c6e02e418750b781620c3a85ac05d00f142ce22d810ea16302c406b8335061542be7fc8610a15b018c19f8396a157006c01781988ccb1e4433287838f0618ea854c0d500e5429e31b8635214b022c0a54ffb8be63fea851c5ef06ca135422e4185830a061c2f450a18bd612842bd8620a13f111c84ec7230c2a198e331877aa13717d42b68610a13304ec0a850978be61b3a835d06b0db1425613990938ee642463c386cca11f08ec189508d8ca61c54214508b8c020e1423850898616421e05e84f2a0f718ec27e907b0f09421630485eb05461892834c5eb20d1420e8138030a10317fc327507f8cca1bb418a46d78f261b5a83ec71d20f71e1c39e46cf8c56193a330c6cf062a198437850798f221e4c365507784e640a631d90290d9d41d62698646a0e7047414047698ed2172238fc7770e3d1cb639687930d311a3e331868ea0e31c6c837c7930e5941b6396906b8f261dc2834c5770c41419e2f585830c41419623890638e361c9e3c98726a0c31a7482fc7770d9d093612a824d017d4176015802d0a39416e0c4823303b941663028485023a11ca82bc22f03b9415626a837107fd414e26983f107fd41463ba87770e7d14ee2f6853aa09f11ec826c42d0889412e02e904981ae01ca823c08f08320d1c1fa504581d6042a821d0431b5e0ea46d15043a06236cc1d68da0a083042c015819ea07f090481ec6a520771dfc36042d58c6e0b6c16a50398c6e0b5281bc0b309d940d616e8646a06702cc0b35031877e0e9c6d3502f80c60e4a816c7610d0d14ce299902b8c761d2c814c7770f11409e0bf81810bd1409603184190725408e20d83f4a043187c256501f81aa059280ec5b5045a406e21180bea03303c421f4e0d9cd638342348e60a02f035480ac05d00e501d606a805d07a201d2809c0af02d5189e2f58626a023017406b8076a01f01741e98076a01b1bf43bf8714a0172e6c25a8ba6a01318ec18987850f0e1bba803c5f9200b127430a50038f261e0a800c23303bd3ffe309852d1ffb1dcc3a4c7870e913fee309864d1ff31dc47fbc7930f213fd62fb848b0c293fce07d81469fe317e430a4fef886e10e40184fed8c2a16f41384feb8c62098c17182b69fd318bc26c843109713f9e241849915a13f96241849914b13f8e577848115b1) (q (ReplayFast.packedGroup 6 0xcdc1a0840901a230bc9088c36a43f12d40ae808300aa18cc66a80cb082202ac33d876f0e021aa490f85b10a8a488466291cb225a31a2910c41100aa0eac26c838ca43f020c25a8cd50196057402a8411015619ec3b787010cf21e04358805f016e44760598421198a0eac88e921f0389447602a816f001e05d41c5911d18d1487e31e81e5243a027402583fea43b18f42025213896a057404192172432483e8b8920f2425485e319863719aa31f4208808d21b2078c628816f242d313e9008c4f191a079c03c51db8cbe32ba8b6cce1010610348ed8c83044245b28edcce1081a0f84041863d22de476c64c521b996a08e432f8ca4a43318dc04686330466078c0178635083a0fd290bc0550c66331466a8c690842032c208822523bd48562a290cca41f105c25a80830c7a18d43198c51011e10741fa802f066e0d04204920f01a2484405f82331901314602a86330c6e31f466a808d21b208cc0658c50a42712d431e86350c6618dc619808f083a0fd40178337068210249079211190208cc0f152118106032c1d590e4a41f18cc31b8219043e02fc0f180d318e531460f183ab18d205f41128c51241b02ac01c920b8cf645840365209a34e3202903d1cb199148168d38c748d031a040555203980612d45fd52018c6a18cc6598cbb208e12d465a51ff88b612928fec45b095947ee0958120a3f318d431b8ac3157a12d48fbc46d17f547d613c81b4a3e7458438b51cb8c66472a8f8c223056a0034007814107ca072a32cc3b100aa19628f7c46d22b547b633b80aaa3d7473410f8c76a3d3442460691e782ea433288fc6350c66105420b911ea3cb105466a51e38b66338a64dcc9b0aaa323260fc5b3183d47862d98cbca247448c66b427f84fe09ec80150cda19a06aa33ec67d015506b681e81ac9777079c5dd90db189540f681e8244a3bf02ac33d876f0d52473c0d551dd8f0e1d9e3b385c8a3b746d420251d985d2255a8e4c6350c6e472417182eb1585475e31a8637149a2bdc17a8a92a3a301548e851d584a20cc28e9c2b505f5474601c8068a39f15142d851cd8446086c64451cb8ac216c288ec545036d435602a911d0e721ab40d4800b000a435288ec0550cd61a2488e5111a22206b2620c5b31881472631a863714f60ba451e467d8cfa1b9e3b086e6a38f02ac33b877f0d8209128e2c63704560c3a871c0110156438c32a50eb8e721ada624c6330c6e3124639808d21d541160269044a38708b42d851c180be03ac09346fb8ede1bea8dfc19b033e46f60be8212a37703ac86751b980be049a8dbc6eb0e0d46d604486330c6e080c0ef51b38dd246c639c8696a217442c05551af82fa06628d6c679015546ae19582aea35331cc15a8c88a34f023486c51a5a2fe0c628d1c0d304ad46861288212a20305ec880519f80be04928cec0e1023d466e15a81c4a33310c426c84baa32f18dc115830aa32b02140e251938c7e18cc31b8217042a089c0f150d98c6618dc86c46db8f0e1b6a8c8c7610d69463e02e918d808242a28c5c72f2313097484a504980ba010482451878dd619d21c9c33f07254616026810aa307034c1048256a3030224069820921b545fe36686f0a1b3060c11781e2a17b04040848924a0ff1ce432d503b845206d2802c613100718ec3b987870f0901ae05590bd00d5200602f90d88cc7198c3914775a0a213ea397c5f30c251b663ca864f8f0e1cba2e6d1150d650cbe83f86d8829318dc31989790292262c4e982e9062a40ec3774149865e17340a48c13064230420a4c6350c66200c31b81488b9b193c08a832f0c6618dc4bc863513a6200c2f085d505c20bd44b3829b05460cac4e881490b991b363bb87748b9b18cc31b897904ba274c2f9863f0c52303c2e686150ee61e1c36686db04e20af40c681e7037e083c4a845cd8c6623ec327832f100218f42e685df08ee125c24f812d1352266c5c0845d06da42a233fc67f0155193e319863712f20974327918104e5193e8bf863313a618dc4bc825d0c521b2c3c986d905720ba44c5910f12ce1b5437b877d100618f42e686350bbe0a8c4e888fb0be6185423b8497093e26a44cd845f08ba0db40a4904517d50cbe319863712f2274c31f864f05c20ba417a898b12ce0cbc15189d111f617cc12e918304e61b5437b877d2009460e3199181820223ea8bfcbf52017430c608464f8c6618dc4bc8635137e274c31489b50bfa139432787950f0e1b6c805471d8f0e1c7281dc7870db640ea8bec25d04e540ee319863712f218a480546af8d5e40ec11e517b82ea45168a290c4a2f30c7c6085155a18a0bac122513b8bfa137c327512f84ba09c2887c26305ea0ae2858c0d12175402e12e82b88f231e4c3c890968fbb097415c86d90f261dc430944e981aa42c209fd00b170101e60d185d50bc208e431b830f00f2443c14e90c32212440c1858311217218d431989551282252c3f087dd027e16c405f8545018244bc27884e70276307209fc40b083a108c09f90c1019a338466a84b5183504fe09f84e91839443e31b8239061e01e485c81a30c660a4c89d85b1036e102c211802b214e44248878637061e0a4c185831117ea015c63a8ca904360334860513b847644862ab85b4a207086c10e8c5ca1bf108c2784bcb80ae320c63d912102c2440a32fc637050e0c3a03cc0790472) (ReplayFast.packedGroup 6 0x448a610c66d184148ae06c80be99b303645df4c21827218d4319863723b608b42d88063208e16cc2a29221184233646388c5d056a48a656184df156d33660ad81390106015411280ab0cf21e04385922507860f9c66c522781a602fa912c055189d461e02a80ab0cee1dfc333806d000a4332610d187184148863198637011a077c8f0c253017d308661080d902cd461e007815b0106015411290cc8cdb1c1c3368421196533a68c084048cdb1c1c09c80550cd92efe19581648cdb056c20580bd016e020c3198637083a10846628c67044a02ac33b86790efe1e0433686930d621c2c1f3800723e231ec11381df177e079404a470786f6476c3838c63081e04e4041841d196a0cec5f78c370a8e47825f7c6ff176b1e0438583e68e0f056c05e80bb016e103c04180550c6618dc3838bb50156088c1128c7118ba11b40f18bef0056049a5dac70719d2107420786790cf61e043b786930e02326c65f85b3180a02cc05d85e10baa04a40b6832b05311c1e20e815b017a02dc1d5840f010601543198637243e02ac111822518a2317419d822703be0e245da81e50e0e461c259521f80aa19e433d87810ede1a4c3808c9b071133a620e815b081e020c02a863d19d202ac111822518ba089c2024ce9883a02ec1d5840f0272015433c867b0f021dbc349870119360e2465f85b3243e3016602854718e211b45f74c0599d211b4602521f824e056c05e80b7010618cc31b802b01b6078c0a082b51849326e0ad81390106003419d8141056a3142090c0ab222604820d6c0550c6618dc11c830b061e16c418882790b6a15142b38555193606b4633521b866e0cec9088cd4a2a304d431b9151185a4856149830ea427438465b52118c6a18cc907c08f07e9482e0308229017d48065e182271901476e2ee85d50c66476a8f3c23723cd472e11b91caa36b17742ea8633045a16c489e91b4a3f3015490a4cc382b6020c66151df80aa18cc8ef51e7a24216c28edc22d0b6246d62d98564a2db103c6404139a01a04e2896d12d198a45362068cc8a25b104c2078cd4a23b087c1128c5ea11b18cc11985b10aaa16d281ec0550c6618dc6338c7b011a08cc0f1816f0355403631a90de9987038413e915a844f089c8da4c59a1fa32a232cc055015619dc3bf8715096f0eac21444b3806a02520f5c055218904e631a8633096604e40479047083a0fd466783370682330c01d83a503d6338213fd1610d6507ae04180550196103c0f58219047232ec0ad914c83d7103c06586330b621514214900d197d04f606484130cb104e62598cd7096e04ec04180550c523384065840d027208641168237047208cc64c8c711976320c0ba815b015619e433d87810ede1ac435490bf039643140f5858b04fd04e62598cd719c2103406580550c6e04f409c8c8318b2029c0ad910d197630f4187830b21c209e41498311193233046384c598c6616c42a284b319ae1034065808300aa40f465d8c59186e333c8e58c710442479a61bc40d00aa0cec61b503d8c6616c42a2840d0196020c02a8223015619e433d87810ede1a4c35887010d5247c465f8ccf239644b46384cbf80aa30de1d5838a827318cc2598ce10196020c02a8637011a43640ef81e318e2079401080bf04a6326410e8139217d04f62598cd719c202dc2108ccf06760eac61b8cbb027a320c65f91db2219330681e90c4997f18dc18583ab0966335c065808300aa32fc10d8c99063e32ba65fc40d189d316666b840d0196020c02a87010ede19ec055821b1932438461e413d8c6e0c3c13c8ce10196020c02a863321b2078c638816f02fa316401c806d0cce1dfc3288011027a45b261bc4b30842333c1d580b7081a032c041805502b630dc6418223189f02ac8468676986f0154319863721b2078c638817d044a483462c44b3986e08e410c80bd016a12d431a86330966480465a8cb707ea0cdc90844b3986e08dc1168219017a02d425984b502ba04ec04180550c6a18cc627911d208e0fd419b8341197e324c6648cc10192105c01d83a5229b482c0554cbf82ba020c02a80cb082248440558cbf0cee0edc846511d80aa18a466a8c8f18d2032c20881750156433433b86790cf61dfc3c0876f0d821ac43548241039606a42cf850904fd313e61b8233017212d40ae920e986f30dc09d863d0c6a18cc90991f90b624474047904707ea00bc011801b068202fc204809901a616d42b88579033a313c8a683ab074a33028a6c63709b62aa288ec63323f216c461b84b5196a486c88e85b50aae45346195217849a0c7c85c51f9827630dc25a8421083a331490d84db23f1484e25a815d010618d43198637242616c490b808f24320fd46408c7722e2008c19b830b049a48442da8c730aae440a90bc6330c6e32d466a8c7d0616032c208808d21b2077c634825122de323a909c083016e102c20e8cb519aa31f406590d918d245bc647911da1c230ca61bc63d0c6a18cc9098223223a023c823841d07ea008c61b511da426088c90f84b502ba04ec04180550c66480c66a80cb082202ac33c867b0f021dbc35887010d5244742d88545244233148e58c6904fa05d40d7511d99aa104405b80bb2239484e25a815d010618d431992172426488e047841d00460fd290fc05f027618f431a86332426088c90f808f208e10741fa8c37817e))) (q (q (ReplayFast.packedGroup 6 0x1d9a003c00d07560fd409c86350c5218cc00382e1047216c42da85790aee159c58f8ffb1639001e1fa800d038618d44608006838718cc8f34007801a0eac1fa808300aa18cc0e191cd015619dc33c867b0efe1e043b786670d261c043548247056a318c8c390c500da01bc2a28279000e16c41c480b9023a04a45fb42478272020c02a8141000601b20e1c3f50386091c88e821d18c5091e0e1800d0756020c02a8633015607ac90c8233239e326a0f5c08300aa02ac33d876f0d5219e43c086930cee1dfc36086670272317463b806d000600140a081a905c609120e1c3f5191231cc90c8c50801b07ac05e86370846003463a92152219003620e842303d6469c05e83ab07ea04e402a86350c6618dc123830b061e0c4413c8285052619a4006821b0cda2d2c0e18ab6801b0eac1fa808300aa02ac33d876f0e021a14006866d195e0fa48fb466d993211b45f9466986f6320c63e8bf106762f2c236868b236e0e22123c3ab07ea020c02a8bed083a07ac8d383f50272020c02a8c7718e631f410f8ce083d702f41fa80550c6e108c0f580a702ba31d46388c9906160c3c1888279048e33046414247817a02dc319863703c6077c0b781e521e907ae21180bd07ea020c02a86370cda0c3c13c81eb18e2326410e80ab22d644920f5c3f5048e06fc0f591030cbf088462f41eb848e02f431b866d061e09e41858311083a0eac1fa808300aa02ac33d876f0e021aa432f83e903d631a21f4c08300aa02ac33d876f0e0219e43c0870b02720cec61b83e90a8a446c0e091e28cbf02f402a8c8f06760e24643846d0cbe2fca123c637017a19b41858311083a02dc1d583f50106015431990fd03c6077c015817d03ca449437e821d188a00e403686690ede1b1412346fd817a02ec1fa8055191e312419d803900da199c3bf86fd071211b40938bf2a24b18cc05e80b70c6e0c2c18890fd03be079402a80ab0cf61dbc35490c1017a18dc1878279016e449462f50fd80aa31cc62e821d238d332615a89748cdb107405e80b707560fd404180550c6618dc664866d03c605f46288c631912312c10e920c98a30fd409c808300aa44746288ce181560cec5da4cc987560fd4041805517db4734627466d81660fd4041805518e631dc10f80ab0cee1dfc33386c100da090401a803703ca2edc85d8bd287eb19b411483f508162fbc9038bef0816105c31a84f119c10fd6336822907ea2fb40ad921322a12fb65f683f50cda08a49038c59884233225f6c3f50cda31641fa866d0452469c0418bed00aa18cc2d885b31902151465b921b19c6088c1d89136985f108c6704bed87ea19b48d3813900aa020c20e8cd5196e320419d822301562ed65da867887eb19b4114863517da0fd40ad915121c2230627a8c7487eb0fd43368bed118243f48948cae91830fd4902866d045218dc1858bed027218d431991e3242e094446081c1102d0fd61fa8bed0cda08a48d38061027218d431b91cb196631ec15a8c2f109a48aa1facbed0cda08a4030863d07ea30b406c80bf197f0224047840487eb19b41148bed0c6616c42a285b3234e018409c808300aa18d431b83f501b202fc047884d1196326c17b80aa87eb0eac1bd81390106015403286350c6618dc65f8c2501560ad464d884d15460fd41ad83da97db19b45f690fd23be328e2108ca2801b0e24006833b02462fea902c66d21fa48128efcbed0cda43f42118caf17da19b411490e105c245448d381390106015431a8633184a477c05591e3038647965b384df1695478e31a86372451477e20e8bed21c230cc33c87810e1604e4041911186760f9a5f6c66d234e04e40418055084610742108c7517da32cc63d8cc5044632a605586790f021a4c358870b23e131d60ad815d19752fb60418055195202ac5f68c750446327263ac66d234e2fb463a4ca997da108c33691a7195e10741d58c75193a04e431a8637243e0ad426f8ac297db107421180b30cda08a48d380610272020c02a8bed015616ac0dd828b195218d48ef822322222fda8efc63517e2444623689ae997f30b41118c2497db19b41d5822900c2326c2a281bb05162efc6168c3d17da11b490f4ca99976088c6414c9b8cf61dbc38086790f021a4c61b8cbf193632d2336c66d08162fbc8ed913d23c52fbe205840f2252448a336cbef0cda18dc115830b027218d43fb9216985708ac31b830b063e43846154bef8cda08ac31b830b063e2fbc6544c61a22202aa5f7c66d21c2108c63084210c6e08ac185831f17de328a630c15d18792fbe336863704560c2c18f8bef18c1329611090c497df19b420e80b70c6e08ac185831f0106477c11091e5194a0cec5f78c36a3cb18cc31b85470b6609440ef8c8497df04e40418beea3bf08ac31b830f04f20154055867b0ede1c0435491df197e003c0d751dfa1c2151c620466d8cda32dc336863523be102c27a91e3881618d431991db208e479467051df82b6020c33691e323b608b4031922118da3204112817523bd47c68f883e6a3c7056c336808300aa10742108cd518da332419d8225015619ec3b78701197a0e2c1d891e2997b151c8f147078dfe1e04385466d8cda18d438384f498430ad44264707884619b604187070cda448c6108cbb18c632cc0ae8063045a16cc9108cbd18ee0f0c1109224a24718d43198411081a) (ReplayFast.packedGroup 6 0x361d580cb081602f405b8055001a091c5fd8bdf010a00dc095806a835b001c1fa80070cb206b4343866d0d16476c1f2913d22451a2e00388c087cb18cc11681ad0b6215141f286fd000e01542f085d523b6018c89e9221049a04e433482a12186302c11291e88cdb0dec33691da8d0f18f465f466d800e482c06c90cb180d06b61f286fd000e18d431b80b7081610742118139035a19b460d8c2f19aa430c0a5808717fa036c2368b4f156e0bdc34341ad800e108c09c8421081602ec05b86fd045a015431a8637035a305c04282232186052c0558bf901b603b433d8bdd0ede04ac342811f0d1609f4633466d800e108c09c841d081602dc1f286fd045a18d431b866d048e306466b80850446430c0a58bfb01b611b45a78ab70d0f0bd48ad466d8cda469c00384230272102c05d80b70dfa08b402a86350c6e1d9c861814b0056036c07681b70a8a30dc006870304461d846418bf117a61a1c23691fa8ecf19b48d38007084604e420586fd181a088c074466d800e108c09c841d081602dc37e822d0c6a18dc3b38c69048e306466b8225010a19b23b3c007084604e420580b7045a18d431986370ece430c0a5802b03c62eec1118bc3844a31725ddc33b010e0eac37e8055001a02ac33d876f0b661c0460283888ecf001c211813908161bf46058225001a151c60f43e5800e0f941fad0cb18250f9600386590dfa0f94003876707ea23068e590cb182d0fd631986fd07ca18f431a91db208e0fd4426c08908090fd637e83e523b6018c3b3822d07ea088c042800700aa46d405f81392246036405586770efe1c5437e8429078631023b3c6fd07ca0fd41118085000e015420783ab225204e462746fd800e032c32cd0cb18350f9600384230272108420e840b017602dc1fa8223010a015431a8637015619ec3b7868507ca1a2c32c8c1b185e430c0a58bfd01b603b423691fb17c91a2e00380550c6a18dc60b90c302962fe401580db01da2f74095811f04f240ea32cc00700aa18d431b80e91832335c861814b17f6036c076846d23f62f7a1f2c3f5010a088c00384230272102c02a80ab0cf21e0432a8421083a02dc1f2868b18da196466a43e5810a001c0a480550c6a18dc60b8c67198a052c0ba83e501b603b4008803717b91a2e00384230272107420580b70c6a18dc0748c1919ae31a4336d0c302962fec06d827d23dd0fd600383f5234e432c606465da1ce199a1fac65d045a001c31983f523b616c4031837b0aaa48848b88c8118ba3214043840d044a0f0c89e813924490fd632e822d000e02dc20e842308420fd40d682470272089432c465d8186032c9004659810e102c0038055015619ec3b7870101d2306c6178cbd218644ac5fe41ad800e18d43198637182e06b463d43f5800e18d43198637181606b462e4247800e18d43198637183231f40d6d127029504e60af81631806430c60e40e9810e1962006c055010e197461b4007800e03240658c9318560032054d0f10dfd003600380cb0186032409c86350c6e324c65b8cc92401001e1fa8007001a06b40748633081602a409c80830c6a18dc64981c318da43e44ba81c1137d03a60748c92835b06b41234669a392475a123c00d07ea07ac8b69171082a403464141eb88164864846912c81d3320411881ea801b0034074800707ea18dc11c830f048e086c3348279010631b414981c317fa316461780e102b247ba334c0e9048e086c00686370cbf08e4187827906160c4402a8cc0848f003411c80e9000e07ae31b830f04f20c2c18880550c66320404690d90346078c63681e502de087487a400d800e07ac041805501d20fd400691a723d602ac33c87810d621a4c9048cb7000e0fd409c80830c6a18dc15a884d0282002c06f81c503ca07a40f38be5178631540e1804d01660272122c055015619ec3b786a90cee1dfc360915483d7056c65b400d801a06b600381390c6a18dc6648cb6801b03a400386330c6e31b46408cb7044a023411981e303be056c0b781e5001903a600383f51925001e5f7800681cf0ad413e8a3c801b020c02a80ab0cf61dbc3548139218206a413c91c8800f001c1fa8637001a08e418780e703860a1465140e787ea039c07481ad220608748468c6681d318dc11c830f04f2020c02a84230842319c667821d02ba45bc055916b18f5039e6468421211a472c0d6865f18e5003600383f50272020c02a800d01ce469c0e191eb084610742108c75198a32cc6548c7a81cf001c0068635048a2304003800d048a0fd404180550c66039c6598c63211a087463b817523f216c405a80b1217e07940f48bba81cf001c00683f50272020c02a86350c5218cc31b821f015619e43c086930b6a159c0f582b515822b0c0a0800b01d2039c1238abf0a1217ec1f4c54d23ba1d52123c55523f2319a0f5c3f50b6a020c02a8007001a087c055867b0ede1aa4122824718f607ac0318555073a0edc1ca833f18f1091e3198233211a16c42a2903c848b04e404180550c6618dc05b80bd0846108463a8c671966089405586770cf61dfc3b786c10d5242fc12281e52392077c13c90c518f500361fa81390106015431a86290c6618dc6448c8d02b6411c210908d191e472c63991a918be44740ba8ac1158647e4055858b157e19e42da85fb0f02159c2a686930eaa05043c380e901ce)) (q (ReplayFast.packedGroup 6 0x9141f28b9a848b00340e280d900c209ec12283e5a1a24872122c149048a001c5cc921d067605240038b99173a16cc5d483a900b60ad411180d90452469c88486350c6618dc1f28257230607945c3817323361acc3b78701071615142d88423027e25d21f2c00706562e4a13dc00d038a469c003863d171a09ec00391a7171a036488242b382f6067a13dc03f008a101a0e2d00d0389091e06b90d0848b104c8a64227875244da0e2cc2d038a30ca10cd1750395071600691a7043230920a4c421239501d60469000801b00340038149170100360068075196a089c8068cbb096a001c5ca80e9038a3224625863f0c6a31dc10781e71295089e03a8c2c83d708cc2d841e180ba010c03b41c581aa017404686330c6e03a40e2807283bf03440b241c5803200fc8c981e08273445c5d840e7811a18fc319863721da077a03ac63f001a18cc073808d046618dc0ef81e302fa085c03a80d10042006488e815b010607ac05f8421226204e486e8637046618cc04681df03ca441c85f4139800e43745c84075801a039c31f8633011a08cc31b81df03c605f410b80210032437403a40e7800e039c5cd8139186506b606684110155039e00680e70293049c90e4139a43a04a601f9016824f00fc02e90dc81d3010c80b40e7a23a056c041800717162e745c68b9100b2033420682b502ea02ac33c87810d6207140f281e903ce2de45c38089009201d4068809c8143010c8254075800e2e0a006c00d044e4872035d10b012900360068075182601ac09c407598ea01ae89e81ac801b17842ea800d0542001c116806b182630645c08c0d00ba035c03a8421048901d66058beb04fa05242c585890c6a18a431b81ad182e30742368a79147629c432482b301d101ae006806b00ea018c210913d045a18f407380d7014101d62f085d5054218d40d680e700ea32d46598cbb17ee11b425a89ae80eb06b431b82b5024e04a4901807518d2331466b827d08da28ea094c6350c6e19a451e8ab70656244408e8bf480eb18f431b9203096a31c4667827d147611a4673840507fe00fc03a41278252049c61941298c6a18dc51e91e318e209f46014127896a30f2073c5e10baa0a8400386350c6e2e2c5bf8b95027e039a035c22d0bc2175415080070c7a2e3463b8c7d18ba2fc402e80d704fa01ac21080a1909a02fa035cbf10c6a06b463d8c8308da12d4538400d8142017c003822d001a036403591db017e44f40938b81000e18d431b813f18422e52035c00d000e01ac0938b8080d7108c0068007025201ac0938ba68253001c0938b9a80d70034050806b2212091c3c086a70252049e02f8127002e42a2094c4212262017c0038b8b173205d40948279035e151c2d98ba8848f12d4210840b0e16091c8888cb2848f102c38586b10d2612d48f8400d801a301a122c687017d003611680a100be001c12291db227a00345d380d7017e00540038ba700be01ca006c00d096a30ca006c00d23c509160508423185a30cc10ccc3d056a12d48f1407d808a01f2050c007171a035c02f822d014204f605f8025024d028663e8c81081a317402c8007171a01ac88484230842028405580c7176e029e01f90dc814331f463d833b181a320c25a840d22122ed2035c06b04460884631406b978631da006c2b51859001e865800d0432432c09e806b0142029c006800700aa18cc31b8c0b181e091404681a30462078c0f2830b061e05bc87d4245800e01ac05080a7001a18dc32f8c0c835b108c8ed406ba196003410c90cb035a04f40038c0b181e087403541ada19600340d682198c6e08d41878285000e30420d6c6fd0359070e8cb91c5063e0a720d6c1ad219618dc00682190616001c605821d22f2303a0d6d0cb027a001c6078c19181606b42068c1a835b001c60c8087001a015431b80ab22de19ec606876f04721aa48a5830e827b003400385e10baa18dc115830b061e0c7c805829c801b001c1fa81ad001a04f40a5c41d038504f631a800d000e04f48748138827b06b4006911d00d718cc31a9047000e015420e9219242200b41a090a7182a303c60b910900760e94064806d0cce1dfc33b80ab081e306a006c007001a01ac46081ad001a01ac865911d000e18d460c8c0b09ea001c60b908d181a05d40a485890b16021c60780c900aa18d431486370272307488f90cd0156091433d876f0d5242fc86281c10c0609ec56180e98962400a035d0cb001a001c60c81ad000e303c31a84f5000e104c043821f0192015409c80ab0cee1dfc38a84b7183500360d6800700aa18d43198637016e02ec05e840b0846108437e8139048e430c0a5802b01b603b40f180e9001a33145fc8bdd010e04ac05586770cf61dfc3b786670d0a453c08f91f518cd00360d68637017a18cc05b8635048e052c01581e301d203b48618007084604e405d806b036e15142ab800c81d347348f58c72801b00346718c8119aa324c042813c80d718dc05e8633016e18d40d68247029600ac0f180ed01b6430c003842302721bf42058055223a01ac04280ab0cee1dfc333865901d231a45fd83e517bd196637e8c6d17fa2f941f2c12b229d03a620581ad223a001c21181390dfa03a2123c007084604e437e84210816303c60c8c1b182e087c074406b881602f405b805500ca091c62e8bf1010e09f4055911322cd) (ReplayFast.packedGroup 6 0x1bdc37046d58dee1b5235fc6f70d7d1a8e37b86a28d231bdc34847418e861d02399c7430e651c8e3a187228d431d0c350433d8ec60cf23adc7630eb91d663b187588e9b1d8c3a6465b8f26196a3a9c7930eb51bae3c987528b471bac2d147198dd61c6239bc7610e6d19563c086548c771e3c31d476d8f1a18ea3b5c7850c751d963c5863a8ebf1e2431d45c98eda172237cc76b0b91196e3b285c88b471d7c2d1433d8df20cf2008c65b0021195632a80108ca319440084b7f856a056c11182fa96fb01646524b7981c2015c87b4b4f80c240ea488c62f23312306315913a909b181c850476f811a416a3b3c08d20ad14f62f6853c836b01840da41bd80c206f20dcc061037106de03081b6837701840dd41e3811a078a0edc08d03b5077604681dc85a318dc16846218bd6188222fc5ef08bd132631a84c88b3718cc2cd44cb8c6a132a266c6350999131e31a84c6872b018c1ca407b80ba01ea04ec0890139150e2f685428a7f17b429f45418bda1502232c5ef08c911862f7846088bb17bc22e44638bde118a03bc05d00ed188e2f586228c4b17ac31242d78c6e0b5a169c63705a50b3e31b82ce8e73022c7f941478116051a0a2c08b0289133e31a84ce872f018c1cb439980c60e62053c3e1014d1c56003915c8e27181c834470b868e4092380c04320211bf60038ba68dd3001c5d146e5800e2e72361c00717351ade0038b988d63001c5cb46af800e2e42356c00717191aa60038b8a8d2f001c5bf4695800e2df2349c00716f11a2e0038b808d13001c5ca4687800e2ea2342c8011ca90fd602f83f48cfb07940cc467b9a26053467c46799bc2053471c46778a3200c2336c0c9229d195e16e820e8157457c055462981d617566eb814d1c410e6e0f481e71bb902ae055839b1eb23de47638f671e0a04a46f8821d010605d40f481c70d621e0436180c504810fd601f90a887370e6c75c8f471ec63a24041815b056a08940ba827d03961ac43c086e323a60c4480f8ef28737087c093839b07ea3a146f2827d096e3ca40748eee896f031402c817103e240fc0d443f5843e02140ba83f51ce2371415a81cb0d621e043618e8d03d2031425b823c89cf1abc0e344e3854a3bea1fac27d02ea021402c821f07ea37340f4914487eb09f40ba808500b2087c15a8628873701747588de1029a3bac8c68e388487056c02c827d233902ae12180ab04f63c121c9c05907260e6c33385450efe44ca1c9c06900de00ec1ce83931f610bf604481e503ce436c79841ad81060fd2055c243015606b2145c0850112072c0e4817303ca436c79341ad84f63baa06dc0db22b6048c273868905160bf206dc4e509c619f417e40ab8486016411285d504fa39c47448d271d0a020c0ad80c9056a05d40e586b10d6e1e0439c86790d2e02ac20580db095e06b42788e9c835b06b474d40db8106050406d80df1c0e1926023810a8bab089402c85d51a763ae475a8e71019202140ba815f218a435475586a902561dbc70986b3216207940e345d5844a0164041864907c912de18882a487cb3bbc13dc0d102cd090e25b827b07ca3d1c7a28d6d1d62378410f8085056a03240f481c90d621e043618eeb048612c618881688487087c12143e584fa0f94738427b896e12c425b827b0106056c2ea8f471e8a378410f82b503d2072435887810dc6474c18881691dd517560ad808300b208942ea8d791ec63a246f582b502ea0384061803503961acc358876f0f02195c3548679002206bc0558337070e15142058f7b0cd3018c1cd45d5844a016404185d50c930ad40ba862983961acc3b786a9218917562578e851ae6379486f80351ee203242ea815b044a0164041883b1eda06b42088677198631843bf846d0a8a199c7b5806d073a0edc1cb833f1ed1175611284e709ca330a25bcf591ef23b1c7b38d911be208740418175019207a488c81c684f712dc13d84b19d623ae46e68eb500b2089404081e922f509ee25b808302b612c40ad8083044a09ec7b18e89056a05d407083f582820fd40e5427b844a056c13d83110c5203240e285d521aa04ac324865f884613ca32cd03309e5192671e8961099e10f421a810c8c53056c0418d731a4e0ad48e980e12366050213dc5d501c209ec0b48eee84f7089402c815b01060ad413d45d5844a01640418e851b8a0ad486281e92286072225bc4b71d6209f473844b78106056c1f284b19e8e3d147408de1043e0ad407081e9028207241fad1910d290f96041822504fa3a246938e851b8a032415a817503d244640e5428b8e721ba20e2c22500b2056c8e981c5218909ee862814123621ab20e2c6a90ede1b920e1cf4f029309f474640a7801a17842ea80a72186070a09cc4df142d029e0e2800d0292029c87080d7217204e2053c00d2172029a122c6eb0e25071601981498c6e00341158125863e0c2a039c01120fe1ab2006d0cb001900ce0038b92801b00340e28c190292305c02d8413048a301c6078c131822001c5c080d5234e3034111910900c203a40398c09002e00cc01f81e7024a2ebc5f580c502be01aa122c1c5001a001c5c0806101ae0f920e2c245001a07140038b9501aa01841f2412580c20a2c0924245848a0714006827b0032469c90e80d1011218fc13d817b041e027213dc23700c244840db4245838a03640068061000e)))) (q (q (q (ReplayFast.packedGroup 6 0x39525e9c22102ea0ad40e586b50dce407c19581c31c95200600381c9044205d4042805917a62f7c5e588011b2233e415a8bea900308840ba8011100237c25efcbd3039208840ba808500b22f7c6c88cf9056a056c5f5c08903961acc8a09115235a090c2058d2717cb017c05f4bdf839208840ba808500b2001c02e81291be20ad40ad81cb228246b4205901f017e1ec419482d297bb056c0ac8e9297a708b40034bcb82b63c12400c5d5056a1d840e58dc50d6619ce88a82428393001c33981c88cf3140c29846739dd60a2e06c8bc283933ac47ac8f45056a088c33c8d6d0516378406180071dd60364116880104ae079433981c89003001c775832b1e9d19ce87586730965070e188832b16fe09e440081c285173bac00380d31d623d1433c828b1eb22f0e1918164851735b48c08f270072034c11182b505161acc8b0806901963d725dbc20b0c8d19e67588bb70cf23baa5ddc30d04ca40e233cd18f0cf12ede0088006848f169c05f401180ba091a003c0111eea00440038f64852b0d141bc428f852a0a3c2f44bb58472406a5d8c41f07312ebe286859a8d570cfc055c41f205d004600880ab0d4a3bca258c25d056d0f968dd8dc08703135422f40ab8d560e041f28eb51b9a05d40f480c501550f96355821d00b20e0400880071bca3bbc06291651ae60f9425891631d0912c60418159025604b471e8f6f1bca00d47b684b10dee199c036839d076e0f0c7b48f7308b64082258c40b082213cc7b843e5a2ca35cc19080c507ca1b0474243e5806a0c84258827917290e0600883e507023bca5d4c02f033d2e9e2aa8668835f435c0d743e5800e0f925d1c20d0c8d2e76273866697370cfc8174b998bd6191a5cbc33f0cd12e366f680e9829a392a003c6ab02ea03a40648007171a2e646eb4b8d800e03a43558011019205d43528b9a970f01a401a8dec89cf05d48799173073706a40e5827905620c1a003c0e901921aac008827b000e0e6c7108b8d03ca079c5c38ee0873704ac73b91631df5001e13d80e909ce0e6c7708007186201245c38113041a19b626a864689cf09ec074839b1dc20124355817504360044710866d0cce43cc8b981a9038e072c13c81e5056242dc04e44e3867e0e521cdc0c90436079c13f40e98d5605d410d808500222e740748dd703d2031427140e989ce031467c8ded02ea086c19080e90736071c35991691745139e0ba821b010a2e5c67c81e909cd2e765ce8011024e0e046c34ba3835209e415244e7838e139c359831122d206a413c82a51b0d2e760938d4a89c7071c27386b3062245a40d4827909c52e5e0748b96973737b45ccc1e901552e5e0ba839b01552e5611c830c972740ac2984b7996fa435c5bc4b91847202fa5c6c1750157086c05546ab8d563baa5c5c33f06f12e1e0238113021600ac82a81a084ff05cc01c81c704fe01a2360c28705491aae0088f4f0d4b0c840b4467d84fe01b2335c63b096f1bd418a4345868a0d0c2f444b180d21a0c5bc43818642077a055d119038d004600680ab170e004475c8f631ef205d411182b504f22e4217ec041202900460088b8d1ddd0a7e3b6823d8e8213e2008c00d01562e1c5c68eb5053e379400882fd047a031487986c1043a1a9217ec21d04f206a40b8823d9e5205348228e3c80233d9c14b8e8504f2031410e815b0106038425b8d7321aa04ac71e8035002205c4794804d025a3dbc0b7867d096200d4062823d0d8a45845c58168802301640d486ab21a640b4335867f0246102c0368011073a0e0419b82fc896f087407484b71e512e365c38175043a0a7c00680ab04f22e346e681e9038e1acc8b48b7c971b05d410e8b8d0396071c15a81e91be10a7e5c3800d015609e414f8f791d723d8c11182b502ea2e460e58b8d8d6645a40d4429f853e0f925c5c06d05461b8e1ce84aa85fb40bc7b5429f970e0034055829f05fa3c12353c1cb22821b8a17ec175043a09e45be86a72282072c15a8eaa853f05d410e827901a20a7c5be86a722820bf40e3429f84f203440ba821d16fa1a9c8a081cb038e0ad40f281e71d5e012404e4297852e176c14f4b879d623d647a28f47056a088c5c38de103d2031488c81c8970f3d647a2800d015609e47758eb102b60ad4068822302ca0a2c18886b50dce0bea06dc16301b52e0e04190e489cf086c273406b810201aa5c0c05921991f7602c8c608ccb18ac33247938bf21f72329c05b0ca51e3e042919a8f1b1054895478b8c5645223c4c62b1ff51e1e2b390428f0b013482047819fce3f8a259c08109651dfe11091468eef18c4887413f800e04fa3b5c04d03311da631590808ec70f04818406d80aa01b2034c05500d101be02a806e8b2718b42c945918c5a16422c7c62d0b1d1636316858c897b18bc25e44b98c5e12e20d4c059035102560408094838f02140e34141810605021c5c05b07150e2602d8388871f016c1c7438d80b60e320d7c059035d06ae02c81aa8247015c091411f80ae047a1f3c08707cd072e04281ca8c9718ac32542b78c620ada25fc62f097d12ee31784ba857b18c415e42bb8c620aea15cc63105711936315864c839302140e4476180be445a3aec7770ed11d5e3bb87568e571ddc39547098eee1c223a5c7770e951d0e3c3876a8d371e1c34d46f78efe47b2328c77f0ca11bd637b86f48dc3) (ReplayFast.packedGroup 6 0x456434c465d8a1a14f2328c631010602143c1825d22b20af2314c8030c2117360ea82ce89cf097415e44e38942419a1c9c087010a0e4a261c8030c29102e1cd869c87eb020c040815287cb2444398839b8d9a18521c9c5050b210e1e21784be8653022406880be8563005c0cc42878c8a0ffa13dc4d30999090e19f83c9205d086612181590431090e1218e6f02c23b22121c15f02b6058c739421982ba056c74a41cb8716197403641c98bda067a0e1c0f3028906b626187388293035c092c045201d028e2f490270062143c0d0403781da0512008c145219203ec2634007800e00447778cd91ec9004600380110292032c78b8cd91f4500460e18eab038605240518011006e001a06dc51b0ced00de01b821901b647045f7822b050e3bec18f839a81b708648e08037044205d45f780db02ea088404280590cfe43ac0e582b10456049477d40db88162fbc1158e7701c23bec18f830b09ea0ac41214037843247045e5822102ea01640428f05056a00dc13d81c901c209f40d680db1e3109ee0ba8f051796016401b817504420ad42058e7701c206b425784f0848712bc0d6421980b205d411082431df608643608bcb1e0a09ec01b42879e2e104478c427b8816086402f91b9045a0094913862884873bec18f821917963c14188805f056a00dc0e5840b0d6a1b9c5bf8279233e009400b862901a602fc124809c843339dc0958e208387001c0e188010075070e00380a3043203645e1803b044205d419581c31f09086666c827b1719072674d84111d3905260a48d4b000e412475581270ba9052600380d9014608840ba8149231e34ec0b283231b22070e15a86a7038505260038cd91b0e001c66c8ebf000e33640938b8c8147028c775412986960d242f440a39e9e33640034037810a088c15a8218802300dc00880a31ae6032c7b640a380223bbc0088037025237940638f6c802300dc00880cb1e2e00dc00880cb0182028c00340df8652191a051cbbf1f45004601b8007014634ec0088dcd018e3b42051c0370182001c05180df20922fb206fc0df0cf6052477d8323018205920a4d1650ba9037e060812717d9028e00380a301be41246a540df8146001c01b80df231e361a06fc0c1177d028e0e480370146030406f800681d3005c8dc40df81be17540088d4a81bf2f4c5df80df1bda0fd46c340df82ea037c0ba8d911a4e0ad412185cd0395037e6f683e303ca071c3598f850ce63a3201dc0d902c900de01b8f65006e001c66c8eee806f072400380e901be00dc01d8dcd006a01a43338ebf044208ac18f84e6807700dc75f822b063e460c757822b04422e748e84037845608840ba803b006e375c01a80690cce43cc8b98b7d039609e4158830e806f00ec01b8148807700dc1c3822b0442474433384e706463bea01bc03b02b208ac110831f09ce199c8e88069006a00dc14383e51b890a1e18f822b2306458c73f406f87960e5201dc06f050e00ec77d428780de00ec0a4c22b04420c8c2738667170d00ee0ba82210076072c158822b063e0a1c27383070cce09e40348b79006a3712037c14900de3bea13fc0d3217501be0378667044205d48b981c703ca034c115831f04ad01be8e8806f04fe0e1e8c08f2c84ff0e74069822b044205d40428059063e460c12b81e5038e1dfc8a08545235a102c1c183991e71052619180d3011208ac1cd840b0f4602fa06fc0e9039208840ba800701be052475580d904fe199c8b981c703ca3afc1958bde84ff373401a8068838b00ac08541499d8e071413f866723a2052213fc22102ea43cc8b98b7d05e6072a0e2c0d30442021402c91811d5e09fc8e881e50cce027487986f7003644fc2a281c51da108261928646838b102c20786691d9d05268c08eae81bf03a40e4822102ea001c06f815b038a37c401a8148838b056c5e5822102ea08248588e55006e0526034866722e604dc0e540df800e07240748149044205d406f803b03960ad46f8803500d2199c8798b7d04f20534342403b8442021402c86b3228245848b491ad00d201bc89f840b007600d41ce83830a8a37cc2718df481bf001c0e480e90292071411082091e0a017c1108175010a01648588e5501be00dc034866721e61bdc328913f08160cdc1c383931f6507161108175010a016415a81cb0d6645048c0916122d246b48e8806900de44fc205803b073a0e0c2a28f3509c63ce20a4c22102ea052474982b503961acc8b091d100d239fc01a8bea829308845ee90d504fa3e1413c82a506221d8474981c502920cac73b4beba30237123b0c22121aa09f47c2832b1e0908260f2820904fe3cc2074c1c9000e1d840748d3b1d56459475f40e997d603a45f6cd871a960c7c0b240e997da03a45f84bf38a1a14ea5f8c09117e103a68b2918f01d12fb65f68bf2850f08ac18f8287060d2fce0938bf185fa17525f7c1591ced2fb65f683f51bda405c00b90ce873708840ba808500b244e433f916921d60e6a5f6c22b22ca3a34110817500b205646f6805d010a02241f180bf03ca102c8bb4761800e1d845f5c0d701b2352a3b0c0070ec234ec755901f10030cac75f47618392001c4008bd3012208840ba85d51a963c1415a81cb0d66445412187611ced2f7e116825697a702441108175029a2f4c6c8867b056a072c35a86e7038605925e9cbd3231e)) (q (ReplayFast.packedGroup 6 0x352e16d82d087130ce41d08388807f00fc6a54dcd808a431a6e2c01b004600a40178fef08c13706059816c9b7f06140da4141896a0502091c15901c2048a6bcc0d1013935b607b919e9a97033c03b4ce78d6a185a671c7650eb6163266cd1b9054130ae16c8c2a99af040408489208f7704243dd413d80be04f2396c72d02a5335631b82d90c8d333e02090b4999312848514ca386aa320e282852a98c716ec2de8c9a919717cc30848bd87e2101a140c50b0501228e3a387530b190dbe284858c86bb0d741b7803091070bac18a4815806a01aa003cc81000d1b5e07e82748c0b126426145758a72100a003c0070fd113f60818ca28803023c04484d508090a062ba853a800f0a04404800709fa181420087c50dad100600384fd0c0a100436bc0b70116228c27688bc880318142004007811e022c26b800709a6132a003c4fd0c0a20544518883011e022c0468007096a02b404586d6902b228c40a808d0116070409d8eb29173228c26d88b89067181c31144fd8c0a02dc05a808b106613b418788cb1d8a13f47c448cb89b2137c46548d3823a3a4245ec13b1d89220e05a8837804e06d2419c6050f8a100641686230c4a134c047808910660f3c2004833811e022401480150afa0de420348318b06188a416c0b7011e022c2ec84f3099d205e0848c208f57311427d46f9980a30822c7c5830949105637c82f18e461112140c2810c621eac178883310521e0c3e2906f106204ec488882c85e31eac14086310c0a322417885a10e861dcc20a8ff10906220a20acc890c0a0a043d5863105e216843a187730c761b8413187c5082a0ae409d8ff10906228a20ac7c5082a13f609d8c82882b1f1464182f51912181414087ab0c620bc42d0878320de244445c42f38a0a163a178c5f90c62023c044807f011a022c40b876d0e861d043b990070c2a120c17888ad175e229a178c263038220dc7598e831bc63d9417982f10126318c206841509f9205e0478089011a167c40b8baf112613541b88406902f02dc045888b0f8a22f427888d30276136c76247ab8502181424787ab0e4611043188089004a00540848111088e16ec30a8dbf03ee1dca407c3670a751eae318877b0eda3fc441942819912203c140880f0c0a32243e2881701161eac09d8e6d023a205236bc1671d4d0a063d58263004a0054046808b1026043c08282730d961b5c1408814998b0414661c27319831b543be8614997b022400a808d004e067c10a4cbb811202341094cb78a5a32d63a686d099030b746404cb384b604041394caf84b609ca5e9cbd30c7532a6814912e994b17b43234c8f8ee642448974c8583221fea3e4c08d190a1f240a68e188f9302240468dd08f6312443d6c42f088d181630281010f4d0a0613182808c0b18143e28025002a042c05a8027036a32243f387ad0f921ec23e2c08f0116134464747ad8fd21f9c012801502163224046808b0f8a04743fa46058f7e181441287ad1052097413986d30e46328c41647c5995237fc1908e048f7f040408487be8c0b1f14012801502163224046808b0f7e211413182730d961b5c44182818c0a047465482808f8b1fa40128015021602d401381b519121f143e48263011a022c13986cb194a32a408e827d114604ec7084ca99c020ad46fe4ca584c61b5c8ac82b90276228c30290728f93098c04587c904e604ec3658dfd1c22456413e82b88f8b023c04584d3099a10ac13182730da61c8c610844709221f12651c42d08fe111a64dc447193309cc649c6d50e49323e21a84cc991b00540138198991300948cf4c878eca1d342954c85811a022c7524c8391960bd44184c81811202348d04c758c621d0a41bc63118e920ce047808d0b3e1684419883698fb097483b4833975e20ca63dc75d0f2d2dfe5bf875e98f305346ec4c77845e060c0db41f7a1221d0c0fb827698eb167c0e0878322b20ada639cfe9090631c626c8c6d8c9e31a639e84fa98cf021410d867e80df0cfc0374c6381c20482630c2cb0289317e2fd864c98bb3e4c1db8fa698b310841cc45338ad614ca3c8c7910ee13156282853098a3200c7f846d98db212ea625c04d021d31268f98428988b1d043b64c41811a08c405f4c3d846a06d2090c057024130de028803082e705cc0f6919498671454618c60b0bd1093e12782dd185f026410941c7843605cc0f381c6981f10646074c2da0be1bc2615c2ff04ca0b3a612c5030a5930862168479088d1bae3758746822710b40894c1f89f630763a0879a822711e446084470e3e1e5a086c113002e043260dc7350d461aca60bc36508c930562f1853a982710d48514c11886a1172607c3470729302e2be8620981315f432e4c0784b61b541384c058e461db2601c4db09f52ff6268843508bd0e4e2ce839297f710d423142bb85d20aea5fcc6330c8d2fde2bf853a97eb10d41b8846297e3137c24184fa97df1d943ad85908d731d4c35c4bed86e215025f5c5c704e52f7e0ea82d497bb11f484f4bd38d4605525e5c4d307e2131a5e1c36b0a752efe2888030973b17cc30a8771171b3fdc32544bd89b612f25c3c083010e0e1c217873116ff1c7c22342bd8b8e0af25bec5f30c292de6288850f0061200621a84c68ec3092c8f046c185b6191a35ad17f06291ace08481548d4f11f4261468585c20c5233bc2bd0ce7) (ReplayFast.packedGroup 6 0x87406483b100a6000c89c8067226a038c1c7800b034e456a1c1c0b9015e08245db8256833b06742d98e42833b030c01a80611c76014c0098021043a0e0c0358e3103ca14e40ce4d1980ba34523e7c54b1a5e13b41ce805d07560ea468c87cf06e240823e7c4ed0046004c1ce837908ae34bc2a5805d07561a540578d050f9e05b22a5c0630a9639bc70f454b8a9613b26f9c6d504ed34be2768d2f0a963932697cd2f00ba13b41d5854b1a1534be27680630a96392237bc6f71b0a0eec7c646f7875e0e846c146678bee1852034d0950c25000e064821d0dee0484333800300d113b6413806309da34bc72f83c11cb934be1d783ab1ccd13b6031805d09da344268fc46d0fe1345e1d58fa699830f047cd4791875e0eac1d88fdc8ce31e443974383843a05c40f8806b012a0e0c3389169035520ce01180130bde17b41bc40a7814e1b0a371ccc122f919fe77e83ab1df1152e22d8e3c8a9316f413943c58ee64244657417982f20f041e18fd482f33f341e28fd082ef05e40bb865a89db345c1d38d148233017408c800f1a3e209c3718d16847b0e8c6cc41178a0a167429640e58a1614f2071c21d00a646b433f8b810caa434c2a5854901c603940d4865b022e1dc430887d682330464697856709da20cc1d7823c9be3140c2954833801e20cc2768df29b6b0e947e34d2f9a5e0e740318db51be20f141de8dfd1cde3c426fec00f00c647f47378f069be7018c7e64df1873a003c4198063001e12ac7ea4db5873a003c1d283b1075e36d42558fc89b6b0ebc007839d1a5e47f41d884ed1fb934be2768d2f1b6a0ec47344dd5a12209da6dac0bb00c613cc7304d2f89da34bc0318e5c9a5f13b41d78567047b003c4028617047a1dea68fc00f106533c61d28f9090bb3aa40a68dd489db02bc0b384ec9083171c2de847089db13b41e0839d001e12ac74448358be6192a276c00f09da20ce24c8481115d13b603184ed00ba04646d147078e0e0f9a276c39d001e13b425183a71d1913b61d380bb023236d42768bfd104f007c009810a8fdf1dcc3f6d09104e11f8e8c486168f9f17bc32380af00ba007c0098cd5064e0b7404e81451a0a072e678814d1a5d04661ce84ab001f02bc02e88331ce60464007861f03960e743f1816d0fda0eac1cf8d8308b639542bb87ce8fdb187c6f947e3873a018c02e802300261f8c41a8d848fc70e7402e802300260eac1cf87e28f6b34b46c241cb801e160c3da8e73001e186430f8119015e018402f801f002605b472a80fd03960a5c14e810f05c20994250884110ba1126330917c8397003c2c18119015e05b4739800f0c3e018402f88271dd239d413e8b951de9003e7398d1f001e12843f6400f801e1e8c0e58df1025639cc23b806300ba12941ed83530fde10b42248c698e3a31a20e5cdf10f46003c0958d1f1ce611dc031805d10ea12841ed888106a613ec83e844c801f0464057816d0176017c2798e7a800b003c00281ca9be30464057816d017601742798d509a3f0464057816d1066347c03183c31bc30eac78a4d1f80c601746a983a91a91343e16e8251066920d61d583b70afa0de47c6411982321e8a3f1ce851b05163e031858f07560edc72c458f80c60174688839f1a1d046608c805f1ce61f8c30f80610b1e0a5c1708477106602ec25084f3106a21d443f8c1f118120d6703805d075636322c7ce730fc6187c41981190b1e20d41d583b700c6017c7458f8d0256116c72448359ce6046425087e30c3e209c43a811d015e017c0b38e748b1f39cc08c84a10fc620d4413858f10e920d673987e30c3e018c02e87f10b1e15dc41a83851b09163e08e8e730c3e017c02e8d1e82331f8c2c78e72822f046408b90e29a5b0eac1db8f8c8fc739cc6f68d2d09421f8c3f88de10fdd37b630482a30c4534b6419805f00ba1fb47498ded07560ea46f88d2c9bdb37f402e806300be37b46924dfd80c6017c1e18dfd1d313a4e419805d1ce2381c1d583a91b713a0e082844c9ce73a0c73988331d1b39c46dac06300ba36d41d58fd29d13018c1d58f109d07018c02e8e830fd93a162be83789ce7018c02e8e731d07160c1ee4e8188f2123443a4e7f996a09c2419ce71106539de17082a09ce739cc242849b10e939ce3da84810f8120ce4198fdb00be3a7c03187f108d23f3a6d2c06300be01746da8d2b08d23692738c0bb09e520ce05d84f31065395602f8e4b00ba3512725ce1b025639d271ec01f0026043a469c63520e920ce4198e3d0c3e39bc71c806311a538f67378f0091a73c944698f129c7301746a848d387621fb2419c7a3017602bc25084f31066234c71c816c91a7017c02e8d511caa39ea419c7a3017613cc71e8e051066392c4694e6f815e059a736cd8d1d2204ac72848d3817613cc02f883511a622a271cc7a3094211dc15187f10fde378471c4e55815e007c009812b1bfa05b40878e269c97018c0308fdf1f9e151c7af4e3d8c3e3ea271cc82b107617f427c8e11971a1cea703c0631f3d381630486229c031bd43ce4dffa12209ca683c5471a0d37f61518df08f7704043dd4df5992645f26f9c0631df11f3e3e787b5070a1f026f8c7a31bdb1fc408e87e29bd7142c2b24de58042067a6f1c7270e75378621684fd20c641626ecc3d500f52e0610e8b808ca7194c0d54dd78bc6179c0c54dd184ca))) (q (q (ReplayFast.packedGroup 6 0xfac1f681d105b6008c0df808f07c21e7c0188e99013620523cfc79f1d1a1e827d8c56d13893e9e26a85ef0d8318dc3604f89a126185a7c2c5fd09ca1992737c08f0062042c737491b8932127448d4f7b89022d6a7bcc20508113dd60b58f73828e02cc016920e9ee3137c5a34f6f96aa31cc5b14f6d802e051a7b5c01b06823d9a1cdc5f307353da616e8b989ecf118c7b2c0ed02153d8e26a83651eb203b42314f5f8c6a13542f786c090f7000c43d4f5d85d63a7a43cc00310f13d6626a83650216118a7a7c14303a2135474c803101320dcc2044f478276139a2a5c54b06313d1607e82729e7308ec18c4f35a34a1852798c5ff05d61932090c02d0036043a011c12100463ca263ec63118f93cb683584b09e5310741198f28831315f4739818902fa14f2794c1e3005e483a630cc610f2d0bb60848f0480d70bb40354f27a0f2193278cc36705013c5e07981469e0b185477dc77321221c7474b4ef58b8e111a779c47719353bbe7f4907118413bae3a084fe9dc31fbc30b4ed1891e102e20581509d9f19846574ec78c562f822a4c7430ebe1dcc82f85490c253016602844a9d7f187c6a24bdda0be09da594c4db09be2ca25bbc49116ed008e20e80228ec737543b9417982f21d8a599cec71665236e5b3842f17b9008e090808f241e008c3b088da8ddb1bb47fb864c91b7236c0e88121241e006c0cf8121241e008c16d8217011e073c75f4ec989ca3e22763cc731655317662e8d8a9d8b006c0cf4af395fa2b845798c1b09793afe04c80be9d73414430b4eb5870a1532759c57d0a79164e2848592910f137c27d42078e5611c2100c63509a60fac1f686470402081c4434eb186aa413a756c5830b6904860908eab09a63ab42644bdd82122f72756c5d109a618d43238201040e134c1f583ed1d5911ce08a84729cbf0e1472f4ead91b6221e204888704660de400c81e29d57134c26485d10c6a1b025eecb5d16ea17dc5ee4b4186d21022378cae316822cb418a85f709060e6c37843c5878a3fc2754c7250daa32ba752c11316b53a7e35a8ff09d3b0dd474dc1970a8134be2bf836707b53186366872e97df17141394be9a0be09ca5f0c7430ee61cba5edc5471a5d2f463168bee978b18ac3a1877311952f06830827691571134649827690e7000c439412182422ecc4554bbd830608bc0f14bb9802e05125d9c0b103c600ac0a24bad81da04425d5c48d091e11e458b4b77891a11e448c48db8b6a08cc2b885b091570fac0908c60911f120c48f48878b6a21de2bc81ea824321dc26983eb07da18d404781e505b6050c16581d10c8e048474c8031102b10240288253042d0486009811100c6018402f805d00a617b42f58121111e18b440a8109112a221c44d88810be61674261481597d22f845ed8bd116f610440638163044a2052447c88f11b622ac08484df17d104865dc8b7717562ef45e08bc5175a2ecc0b1812b0196105c06e846d044a048243bc4d307d60fb404d809910ed3a660e780be90ef081c43b8e9918c3023c010c23303c6008405f4c3b987213dc61d42318462318400f80be9d3318d40df808f07c2050c0e88031111e3a3465288869d1b18b42ce8e8c90ef081c31a8ca5040e080c43b4e9797d6111a74ac6cd0d393a4e0848bc917a53a362828bee8cef2a64084825d0cee055243bc635011e21dc3234bd382122f4a744c62b1d0b17cc2614e819006185a43bc5eb0b6a08cc2d88579017e000c43c887710ea21ec740862d0b3a17dc2614e738466078a08cc1190c8d1e4e31887929c77035403d40958bca38ea01ec03d012906761d8819c828305740a04ca38b3a328a45ec4d3117908ae115922a8f1f088c3c7478d80b61e3262ac59d18a9306607991b8981b0bac3b444b3818612ca3b7c083010e306404292191819046602e80630d6e18d405d811909ea1bf22cbc5970edd39be1a084629cd313242f390389ccf020c04284e69cc7108c11980be9cc311e42224e5d832207ea72cc6631fe9392e0bd81b49c8708a40dd4e3d8056005c0cf4e3b85a20b5c16d876e9c1308dc0dd4e078c160a746fec5e50ac9001606480048ca7179c14e4005800a194a63ccc791d5936de30085f70bfa2dca3c8ce4b1a891e1e1d5823c82f305e43c3476382f236cc3b18db682f31e440bc41138212044a0d4c171044a06a26ecc4350991370e2f483450a2e00c2697c5f3215e192a68fc30f061a0b6481c4d198aaa0e5a3b3c1830ecd319e0ea820e988b012c04e4be381ae3762440c48f090622025dbc4d508c52e062178444863f0c7c2da483382e22e023e7cc4509fd1e8e0cc85408d2f46548758c668b1f003c3eb454b8e821bca276c5d90bce0a821c1ccd50289000e00181010f4508f611e83b7077a3f4211ecfb907863ef20d3c4d3080904fe29d80e38bc6118a033c37101c5000e0338003104e04fa0cec3a9047904fe02e858f1a29046626b80bb00be0174011801f0c6a1a5c90890a708da04fc44f406782320edc0338063104e397204ac1f101290466033800300c6209c72c40e38a1614ea033c3ab074a0464001805f1a3e3a5a001c4ed003e004c85987cf0a96046402f800308da3822001c7cf00ba1a5408c854b082e34bc1ce883309da11dc030805f1a320ec4734861f1c1238ec5f18161033a370c1fe83f91cc60cec1c18e43010e) (ReplayFast.packedGroup 6 0x1bbc8488bad17d629b2408c3e11022275c315808f07da15f443989ff966606342cf863b0eca1b543ad82710b8a16324ebcb430c5a27fa408c08f07da15f44088b33031a16d411d83190dde42445d68beb13ad27fe2cf857d1719164626981fd0bda3354293808f00021e7c051859115ca2b9c57189f3159e17cc315859f0c09164626981fd0a4e023c000879f01460f842c889ab0002134c047879f014627fc2f98aed1616126430a877b0e8213ec26f8b2c95db167c576862b171b16d411d8b5b8c761bd418c4b338a8614f41ba8bbe95ff0b848474aed8be618ac2b3900493ff284c4ff85f3093218543bd874109f6137c5064591968628545a28b0f0c5a167c24c863b0eca1d7c30286f50daa1d6c36685b9063216440f38fec95d7167c529c5f30c0907f629384d300020f844a389a51352167c0fe48a38ace16d20fec1910a0a228c0fe49f5804626924ecccb504ed1fbe11685b48df3470c2da40a389a618dc05145278002134c3f785ed19aa023c31b879f01462344084852713b20f844fa8aff09a617b466a83e10c5604245f586f904b6294c5768ea91841294e315859f0c761db43b286d50e461d6c13a8c2106de06343d08aea8df3294c525859f0df12bfe3158b0315b2167c246863b0eda1d9436a87230eb6111c1b785c715fe2cf413a49f58212000426985ed19aa27d4504c5fd09be30845c6871a93b32c144fe862d0b3e1db4391867398422bc2293c6370002134c468808f0f3e1fbc0518c1b021218dc00084d3011e1e7c05183e1102a2764504857d0ce611dc24686210bb618242938a608ce7134c0848815166619cc5f58a7494132eac599867316b527660848a0913b2123423c8a0093b304243398beb13b12826504848d0ce6287260dcc2f1836123423c8b18983704245998b750afa042460d8b5c966718b42cf863b0eda1a8c39181511666111a617ca33143e15f40848c1b9842301e39285b50dea3ce25f5c57d0c12129431040a386ce15fc204853b07c6179469780630bda0d9c2bf84090a76150c2f185d70092028a5e7c191046308c47f841fd8a0a167462a852d06a6159c20485b5012208ec2c686b903f91fbe00087ef0212271c4a881910b42066c13b86d50c7604345e74b39821209dc45586d306a61a84204809102ad2a0664c84fc8fdf00041f088d100462fac316810909a60f8459c859f0ebe1d9482f871f0eb632bc540836f0fde29f259cca2b13ba205459c4beb87c2008c316810909a62fac59c859f0c761a8c4c387a3026a05425f5c26507c22534293c62d0b3e18ec351875f20be042413b82730b8a2f440df81ed03ce1acc804813505c20b5a225c27704e6171c2de844b0a4e184a5e2c56f17892f1e2f58cd4977715bc6514bb98be618ac3a1877309861cbc23b856707ad2ece0c88bad84b609c25d1cdf30c752cf60c687a0967318dc4fb8a2905b22e62599c42b026a13221a7c02f00360d3a579c5d10c8d2b86603863a91b708ec2da47a385b2099417f82d0869f0d3c1a087a291a3123c448c109108521a6175866a9087318c782481585d63b3a18bc6a30dea0b6c16a82cf026a0b840a98317012208ec10947ef8e2611dc74b451d869e14723d0c50b0ae214f23cfc43d0286132238bc091042d1bee36986d50e4618ec2e0844a8cef2fac225467389be31a4610411989be1eaa052c3d7008a0f72010c41d0b61000600082db014a046433983f707f6084c33b9223004119de16785e50b6614ea339c67302310086047841d0041046600080a50cee0b6c08c83fb042608541258e3d0df6051c5dd46fb859e0b4c1358f6d033d1bc62ce874285db299c1758b3a82330b6c00081192072174c36041198c6e0b6c5cc8001014a19dc1f081351eda051c7ba8bad04da0b3c17081190de218b437d82ed0cd6167459942ed96722d1459e8b2f09b60bb237dcadf15c22b9c57284db0b3a1e2a176c5fd0e2d04661f0800100560bb43cf86fb0476067c10a809102311e7e0cf821501222bcc2ce8e9285db236c752848f0be60bb238bc59d0cc904660a98119062d1bee71e820e8cef0b6c31b8251041e084c20e83fb1746483c2e9802d028e0b52052c4d3014a19ce2f686c083131d840c48195041d046634d86ee814b000426982db1cd202943398013175a404c08c87bb178d19ce047800107d6134c16d8e6902860fb43b08189041e05fc01082ce86b318b4282859d205614b2118c25b0fdd008611c802083131d84018809b0425029626983eb05b618dc047903504a2093c2e9820f04260b3c04d83011bca02fa011c62d0a0a167467140218ec230bc05f40018042000479440218042008c0008189014a210c100ce670ce60fd2052c08301021acc084869922b2399c42c88530be63b4204fc6731ccd0086011800109a60fac0478021013e13242e88200813f0f840df808f17662ee45d6816b0462029440a8e8d11a221a404f884e814b020c04088dd112219dc428809f82120ba470e40218c6a40d42e884c917660082004c083010222fc4488c1b070d000674c879f208e008c000841d0f42483c04c91568003027c0048001014a020c04083fb07ee372c6e78dc9073e10a438b86fb06b204340848dba9d331e7c7b987a09113107490748159d1a22223d0c79f2446073c047841d017d1e7e16d863709a63294755814309a6)) (q (ReplayFast.packedGroup 6 0x1a9e2fb86a6960b17b42858c308c9318b43244af9934e15b44c84a6b8bf217d45354ad7893a24a2543c9ff059d29f65d58919124e12145974a318be617e42fa8a84944f46e414b4a19883613ca103c2070e7d282e16882d3011a27fa502c08b011a0b4a48cc49d0906126448c49ff84d609b40184597859e165c2f449f98be6330a4fac47708c91cc621585c70e6124f62fb84870985237612c827091b304d416848a58bb21144310487985fe099466c481d885611723cfc4e510691d8e2b28421205d1cc67a284628d77409c0cc465597ba1aea324c62b0c5e2d9a2c6c6ef063114ce0a981568a0f07c413b43738e561cc219ec5f30bf22a2215fca0b0b6e170c661429385260b5a0b7c72f00d73ffc3b985c50fd9008e2de8e7e80131d8c30b40018002061c035800109a210d426480230012134421a84c90bde1b0409a816f138e16844a8416f82de18ac3b686a102a227d4315876d0d4205443d5810109be24ba0b7ca3116da064415f816f02a10afe080893c82df1a74351905f0c76170c13a41538d3a1a8c82f863b0b8609ca083ccb5184901ae011800115da10d426884c917de21e41f583ed0f3e18dc0478649057e0dcc1fc803104d60cf40b7835309a210d426481350bde0f84083806b02a63dec59141538906126458a406b8c56054c439806b16d628bc543837d8b4227fa0a9c62b00d62dac5178b2316e216840c8853280d716342f98e890c2a1dcc3be869b0dea054c18c81f5103a01aa19ec2db0ec23d3c1094107960a2dd45b688dd11b22c942b784990c2e1dcc3bc877b0efa1a6c3a086f502a2054c27d84ff062a0c6407f8107018e058c208821f235a19545ae850708660df419e4649886a13441b884630c9210222c6cafb13f22b5c2d08bc48047000401181868a3b10c425c450189b63dc20c3d22309aa1074907802f005a006c1a68e6e804700042688023086a13247b5879f0bde18dc0478cc915da191c36082c30012061c2ce859f114a28ac28086070bd2145c018837316a514065028c0f144e286426f838506df05a478942bf800210d42688b530991061e000843509a213242f780230c6e191c161862d07c21d943ad81870c0e17a4280858c830f000401184d10c5a1d943ad875f0e961d0c3ca8435099200241f5879f030e175c30482bf0a0a2d841a9852b0ace1be215fc5ef0c6e191c16282c30d823dac04788a516a60dcc018819b1c12062a0c3c5ef0c6e191c16182bf15da0f842f4851d030e00647b383530df2159c6418cd913960dbc57c8b5114fa2dbe17588c0919f040440a48a5801e233c26f88a496c3134421a8b53977e3d9a004c4d1086a15f41b8854300123d9a4ffc19115c121ce30585170bd1008e4ff80228eaf06444a9402380023e9c3ab80230c5a0f844398b611452167c3c1906f1fd22d4a576c5ef09aa3352529c56f12fd28b60c8894a944317d42fb8b588eaf27fc01180010bde1354360875690f7179416747578002411c1f088731ede1d5c2cf8a2118e628623abc75706ca2ee23abc62d0eda1ccc5298b1b1fd22c4a011c0010bde134466a802288171d5c2a641899ffa1842048c0fd195d008e000843509a213245f783eb07da0244011879f011e102c43d8188881713441b8843508c603f422e8477099204d431681510d461d1431d84fb0b3e287426f8a328123008c000840b0c5a1db43508371086a134423180fd099204d4048418985b63d3c0c44a0b89861d7c2de8be88123055404884088817000421a84d109922fbc011837113e6118c07e845d08ee04d4576859f141617cc2054a0b941628b40a88e95213527ce28585710a75008e4ff800115da008c514859f086a134426481350c5a1db4350815101fa117c5a984770f56137c5b7402395da000421a84d109922fbc011881913fe18b456a84991d0a2bf240cc59d13e5008e1f08819004610d426884c9026a306c07e845f08ee2f4260dc62d0eda1a840a84bd18c5a1d0c377876d0d423a242618a2b0b72054c5e881e90631206621a84d1099204d42ce859f10322814515849900d717cc30a87730ef61df434d87410dea05440a984fb09fe0c54083841109c2031c0354bef86ca3d8c5dfc463008e1022585ccb704ed27d623b89f495db3d7c00049f581fa2ff2051c0fd08ee117a004c4d1086a014402684628003000400489a88003028c000887300120f844fa4a6d8bd618dc13286090bd1286e2cf87429287099416b474f8b421d0a178c35519460bc43a743898322250a1abd02b19050cde082844684bf17ec3254009814600044398a6d07c2028c004800102122bb420e920f005e00b400d81a1022210749078341066e18ac084904707c2271c50d85a103221d7c7188e2f1c5a38d482f871f0822016c1ab82750b8e098412f84470caa119c37f8388943704245118eef14352bb65b38b6d146218bc0c885a117452b8e2c1862694db000405188730002028c08483e1004618b41f08a6d0b3e1d7c3c1905f0ea62fbc2c64a6d94423bbc50c49ff87c2008a4f9c59f13ed275e3f7802090e70d3c444485f9932113242ec4df0c95204642e8e1e8b2309dc293c6d30e4630820fec5091d69028e29384d303fa17b466a808f00021e7c05183ed07c216442be881115ce2b8c4f9885f0c5627fa408c3ed011e20442be8873166606342da823b0632) (ReplayFast.packedGroup 6 0x4c05d84f3001e02bc0b682af1e01004e1c1805309fe02e403180610be222bc3048607061a40fc45488b505d6000c82280131f0e3ed47ad861b0a8e3eda009c383015e007c00984a10c3a043c0b68e55209d17c62f88053100917c61c1860909be20ec057805f02da413c08e8e750c3a39e227fc86d001e21c426f886280a70e0c02988630706014c83484df10e1014e83485f10c2a1df437a83190ef61d0427f80cd00a60c5410f816308221dcc34d83f50006313a83cc86305d620aa13ec06100be3d8413e8ea0a0e70d9425548958db6415a1c1c89511020e0c834507189a61322835c13b122141a62f887750c2922062418880a0c704246574881800621d42ec8880a0b7120c24e87c0a0b3096c828505784ba0ae2828c49d1859412e24186670ef61a3c3b9871d09fa226c268812f01fa39c61b28462910311dc8518880918f017c13e8e90912b412c46388e1208222544578e710f2a1c7427e87d69ce317c432548c7801e0e0e738889f0b9617642698382913f231c26f84db113d413e3ed84df0f81412e402800f1ce2202c2e585d9116a136c44f84d107070e0c264480b89be202a822c87509be21fa821c36b17ed410647084df115d0e0e00f8382a07f20ac26f883aa07b18c412e865aa077032c098503185e606340df820ea05709442da50298ee61c7482645cd85b61732071c0e30a810a061b582809fff158479c407382e201cc0d442f38b3a0bca3a5c4d50e953ca62cc8f2898cf0b6c633403d818a00f27fec62b1ff930763158ffe98231344608458d8086420a283c50703eb18e40fa81f70b19141e3a1875f0dde417c283831889f313e460e86ce985f13f412e8c2ea04f04248be4cc3a13241848be46b58d6a184a616c101198509266168fb283c7085c10a824903c5409626d8768a03f02240478406a037022c04784cca02f303c1ff5011851217a2807cb5d09b22d9a806c25d05d21982805c50f06c614ea5abc5f316ad157e2af85e89e4f182c2b24db785c61982630c511032a14f2545ca8b160d2b466db8c608497085410b824b03c50a7e26f829e959f0ba4793912e8d272b3c23e849315a101e635780790d25401e1c28b5ea0030dc42044fff8c6218b45654ffd8c5e18c45614ffb86c610dc2314fe386e227ca2dec5bd0d9d3e06045808d20713d0e0478fe29bf73d0c6fd81f11f013fe617482b89feb02b405a82569fe715b44e74fed89e6132a7a7c04521692fa6286853d1e9e07a6028853a8347123c57c4079834601e40f486ac82ff17940bf8be8856300ac1584fe3868200c27eec239061d373e6e78e249fb7094410b4fd5a42200327e7d1b905392d3626d84df16991986330827096af36dc5ab4fc9846a06da7dec2390b612a2e56682e315153ece17483149ef714342cd817d03b53dd61f683fe9ee7136c526467f8cfe351274cc60b1e8a17a252ace9914a93dc61748a369edf034c2da496d89be2aea4acc96d23b225627b6c29d1ed703dc2f44f67935a2e044e14f6381620c2a7afc3a9078636120edc59b0b52076a7a7c50d0b3646bc29e4f4584ce3d12512c0b1016616c250fca2509b2287a7a2c269006125b617582f512d93ce611b81b6922f123c24e891697bb17cc5ee4a5595360bd452a48c7918e136445a4f05913611e445a4eef8c9a3bbc3254ef589ae2c2a777cf3105d2136c51e4ed1a25e2ad2767c5e7053128ee17482eb14753aae2498aa0926f24dc499c4d912653aa626f84db135d3a96027810e951f2a3c17a8a489d330bac1748a429d2b2aac2728aac81df03bc07885e89d2704145044e8584d20a6273fcc8f0e5d326664c8f308c1b18342f44e69870a3e7a71ac2af144d2886309872f144131862fa8b589617318441a4301860202fa56ec191161528062478adc923f39a42488e34893f124c24f891e92032404500849f12092406243848b12012836506847d092e2412506ca0d0916240a56ecb2d09162492567cacf090e2b7273bc42f178939a6597892709122c3271ac91d08f624c20b7c19102dd2d5e2fd8b569c6317cc3ca864c968718ac3168b4286270bac1894e2f854a188a716c191128d2f165e287829c3f15ec3104e11890612744964023804614b23a5c36507fd110e2ce862d03221d7c82f874b0885382608a8e76903b0d4c40e435f86be118a6f9c5c7097531562d08c54873723041cd879698ab06443af85318e96417c13b827101fa1714298846287cb120c1f2475d84b617fc3ae4a2f8b421674517469784361a5a221cc55088609da6f2c5a10b3a28426e7cd4f025639e26e5c6070aee188a6e4cbc50d951b662fe843109ca1b643674dbf832225526ddcc1f0d9d338e250862098db12146368fe899b312440828cb78ebe41dc38f8ef4996b04145d1453186a614c2651ce1109f504e626d8138993341e45d6465589b6137c49541fb832219540fd43578c5a0d5a641c315185b30b41394c73a1221a32634c56b184930c62da80a107b530be0828c98983708dc6df4bef84b61ec25f4c53b00a206622cbc6370b2d2f7630a8ff90c990f962fb83e497a31e5442e4bc5a0de12ea5dfc4810936247a5dcc4a50c4d21762fe885c8f63041464c87b097570d7429d4b75850a0b3a5b8ca1909992a060828a8096c302cc2794b538e861e543254b258c5618b45ba4b23820a1ec258ac25b20ed))))) (q (q (q (ReplayFast.packedGroup 6 0x176c3058d1e812702a46e9809300160b842a28d25016a02b400a808d004e022c2b381130bca144c68f8649024637b4311819f0616369416a825719e6050423688ad114e21940acc59d0cd50506047807f011636ac69f8d651ade35fc20981591065048e2a2808f011201fc046808b11ca22cc234846f08da36ac67f8d3f1aea104c19d81590ab635bc11080e109f1044e00580b5004e159c2b281b50ace15940058da50c4602a46e988e5118a136c6c640a980160b84047808b0ace1f1438384cf0bb2178c2f385651b4a188c47288b302262262049c0b709e6024c01291b881271514692808f011200a400a808b1a3633b46958d27096a105c19d83e70e1a44d41c7838b029a119c1ce83a31a0234a4691845b06f1002e692805b011e022403f808d011620240bb8c890ff61c1c10c80a91a3633b468e8d2b1a4e12d420b833b07ce088c15a87110e1e091487590ff0d020504049800b0f1d038602d80c7044d02a60bb8c890ff602a40568dd902da3542054c545011e00a400a808d0116105c23680a91a7635cc15a822301c20e3c1c68339073a365c1bc87c511710386045808f1a7602346b9808919f21bfc8a081731abe1e1433d40a98a8a0224045878d0dfe43c405484c119de0ad4070814081531e343818737205a11b420b815f011a022c69980e1096a048c05482f509d513062a2878d226a105c0af805b00fe022c11184c12272031c69e47fb8a8a023c0458d911a6e1c1c69084c11b251c1e05b84f289830cec20984b50e0e1e320bbc08b011a250c2b38ded02ee20343f481ed85d21faa0bbc015004e067c045808d1286022467b8d711ab207b43f487fb0fd605dc292823b0981376667d80069b030bac6c04cfb811a022c67d4d7b811a022c16d82d299f70b6416940a9811a022c6998d1d1aea1e34054814099e702246bd8cf3019a33ea6bdc0c5018e35ea6e9c0b709e9369605a808d01160a1468f4d258ace202401287f51b4a467c3f38d25023a1e9a6d2c0ad1bda05b46a44c178942305a641c64506ce15fc204854318f746042da426f805e00b41374c1189563042071c4d506e2038a627c02d0876051413d41898ade062261dc47710260d9448c4c3585b6282c0e88a86941700c40a18a0a97b702340478bae97770ddc74d4ba98a2206545f646ed85d21bb47d94b8b84c203fc13949f989ae2f2a49bc7490fda171429748e18196032464848c78bf2454c5d648b580a22ea41bc48af8b8a09c2011c5a1004522a60ea8c2a913f026410b489b987630d21abc59d06ad1ad62fc86b4912b01145c546558bda17bc5c545978caa24da2c7c4d50b1d0b3616681ad0b2d13063189008869b0d34260920e90ff03f443f48838bde220614e8f6d237121fe8be84771f1121e601b827a8047064401148759ac20ebc79d41b5851a06d2438c4d506e211720b7c5f30b4205ba436c5ef0c6a1344323486389b620d242bcfd5068200320c4cbbb09260622423d04d085a419215bc2f504c60ada3edc7db1ba520ee07680f1099120de7c185471e9120ae2ec8ece904f2c0454b82f514a101b6061806c90271354232480b9c02220a402c10910891fc600d80768fb7053475346bb80861aea3ebc8130322222a3e0c837017d1eee25781468d17432c345441984c60ae2117c0430a76067a0c1c183045e06d21a3c419068e19a23bac3f104f501ae0828dfe804701ac2dc802280d701ac309471989b213ea331c6630ccd1b26118852518a11a160d881988737120c1cd45f198f61b3a2c7c6331731149e26a840888d71d643cc44298a0a1d343ad90310a590e0e16e91d4863b01447a1427d88fa40a45be405f80be282c0798030800b087400241af830a06e20bbc08d011208443f040dd819a090421487190d9102ee289866881730c7432340af912a1bba031c4d11bb1014e8488cb2803f149c8be401389ae13ea007c7750ccd000e0098063001e02bc00185f70c1e018400f82af055621e402987db10ae0974828405388ee02e2001c4770cce1dc47fb80030c1e02ec279805f01ba014c43f84a70fb60474748889f086a412a06ec4770bee018402f80b910760a7412c90510fb502e626f8b9c80a7018426f8053118102be007806308ee004c05780fd017222d42f98061003e2df43718773108e424443c8caf105502e645a847700c2017c43189f916fa02e412c877d05421bd434240af80c6003c05d84f302ee02bc06e87c082ef000c43a860f113e129c21a84d11ce1003e00787f0817320ac12d886320f2320a007c827001e02ec27980af0172410406ec16700be38e4713812b1cf5003e3eb904f001d018e41380bb09e6018c030805f070618ac2c785f30be22df43b88ff70f76137c4608da51fa63d847508e0d04fa08942358bdb01ba057c095811f02ee06ba3ddc5f1104e02bc02f805d0f82059c6e745f1a0b6163e1c185f10f76137c242858e8f77000c009887520ce22ba2f8c383104e02ec27980130be222bc001906710e917c6031805f09be003c6d28ea11c1a04ac3eb4383904e22d43ed84850706238433387730ef61c743a084fd11362ff444f84fa870722d405cc80b001d014e4638f548027014c05c83830c120c34007889f002611dc809882717fa413c78287bb090a41e470e4053802622040098053115d13fe7008fb280a712143eb40138706) (q (ReplayFast.packedGroup 6 0x118a3e6c3670a851f2684b87c58f2a0ae636d864f1be60ae2027c04f02420de2094c129205d1f06015802f16660de23dcc1090202248a14ac04b05291e3e17182f515b516fe3af85bf0a551e360f58fbd059d1e1616e886c8eff04040978c73195d1db609483968ecf05a477f47379476292a28dc51b0ac11c4602190b48a7f2de429f421583aa0b6c10a470f89aa2e62123c5a9048d1c3610882170c8a0b6c79484048e0f17dc4d74703805a006c0854683893a1a0a37fc4d918d91a0e2428491165d1a067478e4d0256362233dc4df169111e633d892708f224c233dc48f111d19d62ec85e705350cb6128832c8cab119c1db8da28bff0b640a245f18c12152e60c829a80c301842a545d584b630b22d1c1091bea11322c5c3651025158e0ea859a8ac30fc42cd455f8bca175c14c455d8806411c2698408823f047c34191d08a9705ec24b4185830a06da27cc045202913d6286854088d30cfc234415d82ba12d467044eba0e2483a260c55d0ac617a2259c55b0abd10fe6a5876705ad03de03082910bd20d1407b8fef087d090610d824081eb03d47b54497868a30da20dc579036d09060f38240869b106c1a6446f83ce1dfa234c3cb1a31119e2338d9b07563f0a233c39f074a36ba142c62d0509112e24c891688271f6c70d4401904e2b1c1718a8487cf2a0c57e82e315890e3e1c78a4f05ea2a521c7c2eb05d228fa1c6c82705d60ba4520412d9dfe35140968e7487172954545433b9fe22a0a183c10915c90b4e0848928857f04040848902850b18bc3188ac084af049c204424988423ffc2b0802f0cd109162f585ef094d08f62f7810c82cb09442f582af04a605946144227821223c2111c4210cd10886025865481f303e40a2421985d63dc20f7ca6f156a0b8c57341ed957a29e41718af083970e244c341bd886211c20dac54b09f506861d5839f1b3d05de0a685b480fb035c03e414d81ae01ea091c5a709e502d6216847d088d0226047808d01160b4c16b86450bce1332013c10920ed005663c8e24800f001c04780b5002a04dc3a587cd0ade1ee200ac101000e02d400a80250216048c0a687c9015a02240bb82bf1b7a07bc01385a30cea12cc80a8d04804f0054013851f0a4a067c70a417782020684003414d9876001a05ac015004a043c05a81230f7e001c3e48177036a05342b481cb0b4a06f431685890e861db483b875f0ee61c8c12e825b20be112c422882904ee05043eb41cb8fa2125c44641b582460054012810f0f7e3894003860f094d02d60da800702460054012810f17b61efc05a81bd9126125c3ea40b582ee1f245ed80b7016a18b42c4875f20be09dc0c687a10b6106d600381230f7e2f6c0da8843112506d600a8025021e1efc0d0c1770f92162415f4177811e022404585d51c2505ce08082be829b1f3424b888a826f13541b8901e824702b40b340bb84ba1ec2054c80b1819001e20080068053023c04483670805001e00380a9016e00a405d80928153048c05484d3022302dc047808b1fd902a646b88e5016e23142788899085e136c315808f011604dc0a680a910aa04ec76985891ced02a63158899011e009400a808d011602a41699039022220e41708259021217fc2f8858b1cc905360448025002a02340458eb71bce05340888e3e826f023c04486450809048e00380b7005219a400380b7011e022438982430805030e16c8f8080ff0974124400b8ace0ec411e40078016001c404401d82023852003c01d000e02b40448025002a1fac3d3807f0fd205040858165101a1f84080862b0a0e36f203fc007003a048c2b38e05050a1e9c13c80ad011e022403f8025002a022c0858165020220443e48e0f1b7a388470b8413026e030c2a382210fb9048e003801d011602344a187e9004a005408587a7015a0234045810102ca383c70c82b51c39007600e80070549007605a8007011a022c2b3830d0c46176c41682d7016e13d405a830d0fd61f9c40687e90fee1fd41718ec8800f159c6f68007003a02dc05680b50ace37b43e0808d011633ec68f85e50226024c2d840e18c622d6a005c00b114502a61328f808017002c0918025002a159c4048ded015200ec08580e10fa2040468240e1802a00940858027016a06dc0704141811a022c13282d481c3022404581cb1a0e2042005c00b024605cc404856713e6142c793860b0a8a02dc047808900fe00a40128015011a022c311828505063f5458288a5021e1efc6868ceb1a1234446898d031a2a056c111841306760382091c00b0ace228c091814102e702b400a8f1900ed050605b80b5003a02b40b981771af61f040a0417782e63fd40138cfb169e05020b9c007016e02d400e80ad060e1f046f5860710720a9c4378d8111c9057e8488bac828302d4046808b0226347a091c0b500162f6c05b85b08227176c6fe400b801602a605680152029002e00587ff022602a40058d250ace151c40480b5004e37b418581b7101a1fa40f68d6a822702a40058d25016a005404680270116099416a81a10ffe151c089881b190a06dc6aa41139a4a151c00a80270342002c05a8027036e1f840c88d548153002c69280a9016a009c0de80b7011a022c6b38d310b62024c2f28d1f1ad6376416b82b5107e2094175885a8153151c3ff4093811e02342cd400b816a0234045800b0126) (ReplayFast.packedGroup 6 0xe6e10c8a03146e1f5c523839b0dda3f9a523cb7d151a1dcc3b8877d0db61da437a841902763ecc56947d78fae2b6a51bca65146e291c7f28a94940729f450146ed8bf21bb2546cf5d1519280e501821917ba2b6e74f8ada9407299451b8a95148d12c617a8b7d0ee61b6c3f08bcf096206345548a02885316742144aa9837e01b2550c4db11310e6e1cd8aa08ed30bd47fb91590ed2135c55484189637136c3324aa9826a018a3c1c13b0f0645643bb478f82762c6a10cc219148e08643c78a8c84332aa4171821914c927d6477855113251dfe78b82a08ea70b74606400f8906003a3a3c2df0c8d1cb639684be8aa312143bf447986a603f44fa42f38e8e1d4c179426f8aae1544441412984de04a2001c00308f1307e0018c1e818f000c0634c8980063222642c0031909194e001865295e3000c5784bbf80062efa06dc00301b514fe001853e8fab000c3ea47c180061f02123c003048d125e0018496863b000c18e4b9180062e4261ac003186934260018e989417000c5054b7980062de2543c003150d341e0018f428603000c1804d0380063d124ffc00313fd2cce0018b329a03000c7374cff8006370a1aec00306b931060018c408457000c115476180061d82194c00306512ed60018bb4849b000c1264cfb8006407205fc003017d00c6001803099f3000c7f74c2d8b4230b2007c4d9001d30b60c88c2c889304042244cf78022132a2e4c6d50b9133ce2d28584940f16842ce8a06933315a44cc4cef9f963f0425a8ecc97eb17b467785d917e933be00183f10a1a166c0ec877519d6414c162837506c2282a676c62b133d33ae001877502862f2c1f882cb01b62ed404b81a690f7075443d856299c7134c3604bf580062f6c286907520a615841ba81d90582322258bc4d117e92c2652c90631611247648e8b1699c3120c5504c9389a60fc45e584cb087a051208fc0c9023d306e16590c881eb03d48dc4c05893a17562fc85d497f70404034447f88fe4132382c4d117f5198e12d87048bc311f433185e08f0f181c31245e188fa41322edc99d139215ac4e641a1834236cc6da8fd08acb17942ed85e10bce306c2b241a18f0e06846d3413f86e2135409f46fb8df609cc2e185c7180931e62c08ce29787175c5e1417b8a2205ec29e40c7811602fa062c0c51bde03346f440c5818a031c7bb422f845e1c4236cc13b0db1250e16d82ce8d0717dc4a144799fde118a159c68308f108be1598c7902f608bc647c17b1e710ace2bf82b2991318d42f48c85887a10ec018422f8086067c285822e98f305ec0218367033d31ce021819e8567010c159445588aa4062625cc4b1d4a1502636c41d0ac5313e024819e987718ac3188acc986f0b6c0ea8212985b04245d14c1f811a398a002c3ab0009305e26d84d9163130362f7866c978b00044004ae18c562b825dfcf4520210d6e1ad88d6923b2464242891c975725a4247895c96d716d420280d3145d2bc62bf8af118c20d7258bc9191262126c58b4a2f880a31141ff4a29945e28a42cf8b6a96d321c42f18bec96b704046614b4f99261eb2197c13b05c60cbc49247058bf201a2337c157007b087c01e866f0e092aa610c8aa8969303540f040af815e0c525a0c2af1dfd1f2626d87c8963f0c548bf872e95e32bc429d42d382020b4a588c82904ed294e529898695e32de40cb854295cb04ec6e4917c8f9304ec3e4482982122ad20a9c10902a620a2493c1010212249a2dec2e90b7a3fe2492c2e308312486490859d12492b4601f8f4f08112b164bb859d12f12a564198b7c9517307c606490f821204044874a79821201fa004c5290011295615787fe87cf324c13a438f871e0f9a527c43109ca11c2525c2f51181250e2fc85f314f1248e5a68b6883430ea40d0476d87da313a3aec62b0eb9173e2e7876c918b18cc7b4435f89aa0d7a03cd0ef00f1195e26a8c1680db094432b4035806a01b2434c60f1189200626888008b1b18ac434405d80ba1632481c2691ed9078e16e81e291cb168472e41fb8b4207ea46bc4d31ee923162f98ad091730b747ed48b3891a2efa439c26710e522b62b78fb0914f025c5a048a3867e0d2423148999622137c58f46558e161012329c04d2105119e26290228777176432943a18776119c1d783a7074236621ddc65511320eec1d98da091333ee41e08d948cab19547dd47b58f6a3e6a3b6c5d70bca17743b64235846a06ea449c49d111f3ae427d488da37e085a445ccc90bb2138a437c4df015121962be8dec8c5317d42b485a10c51216e12891bf1fb503963038deb01ca08de11b8e4a88e710ac239867490ab12846094845892213ea0c5c1b1031520fe09d8bc490730b8c74f40b58206396405a4833a2fe3eca32ac6551f990cb616e832c905b042422648298212054207cc26501f1209e0848ae6904b085c10882db1ce5206e1b38bf6893f121c24f481189aa1172406c32702d1202e22d804e8eff04743bf480988b604323ffc29b053a08d40c247fb82d21e423fbc13b08311fd62fc900484c718c413191dc8fd318ac33547658eca18ec3a686d50fd11fae2d081910e9242443f4c8af0a591f9e2b085e30ee91f866478b7c8fbb12645be46678906199a3edc2e911811f5e59384831631036e06d859a8fab179413482671755172628186010b911f4621a83f110f2))) (q (q (ReplayFast.packedGroup 6 0xed46d043139ebe36241d88f9a84fb15bc2ad8a530626280a0e0c4eb0ace0704124c067009907060e0856f002a092413e89f714560c4e17584991d3d09f624c80150ade09243e4827d0bf208c40f984c284fb00542b782490bf21f2413e8f3515f909f62fc86150efa1bd41898afb10321812124c7c913ba29fc5758a82838312640268aed0382280a026c27d0f420634026824909322642124c01506d9013613e82490f42063400a804d092611f43498a5919322c62026c27d0f4206344f98353002a01342d6c23112d501362f98b7d009a1dcc2e387ec8abb08c4537436d8462257213ec91714060db413e84eb0b5a156a13ec56f1322280c00a86830c2a1dcc848856f002a33b413e8b0886db15741b689968b5b3d74529436d8aba0054341836d11ed15762b78a0719da264435389928ab700544b1436d8ade27942ad89a504b633120e0c0150c1e02442b7836d0ab6271c4a682f503823cb45be455b802a256c2b789628ab30dc42a1451586c214ea23fc09908090d8e2858deb067e1d8a117c363045d0f5e1b8853a86ef3fdc42e435da08e0f5a032c02f00c90c7e2eb85e50bba178c2f691c10ffd0c6e31689d280cb00b400d806485170c6c323422f8a160ddc58941b18a1a206a0bfc23303b90196003856706ba2de429d404da13a111200ac01500ca183c40d85d70bba178c2b3836717e63c6400387d50bda05fc52a804d094e0f7c1eb81270ab901362b3804d027d05fe40d85d70bba178c1b38bf30f9a3c642f6902b0df21aec2108d2e82f334bc0248347080503ae4438992809b03ac085804d000e159c2a1853d06ee2de200ac919014a183c00a82af0ecd03de3888f4f0a8503a6477856d11f1005607b822f0ace0194052817b123200540bf831f01d242b47a786e902f617b42da81790412134c28a8b9c81d3150c29d8bf30a2203a40cc8383144a059a0bfc56700ca03dc052817b002a13ac117817f000e01942b384eb03620d841ba8d031e9e42b41a9817b0a7a1f042eb828b05c238c40bc8991132623bc38e847e85173ce414c41b18a8605fe15891b882f70dc460a8870802b03dc1178919014a01942f68567002a0c7c086817b1e9e1ba42da832b0412373c2698597173905ee29d85e50bae144479c82a0802b13ac0038567021a05fc1b083751a0606c42eb853d056206648d7817b18560a5c0a285b523020a2c00a417f8a8614ec0bf85d703610c7e2b3831e8a97150c1b08b3289d7159c81541b1853a06c414d422f9fe6267a0d8c17b1f9103de307806509d627cc3d080510a16182c2f680070ace0dc41b084a314fa1d8c68181b1045e322437484ef160a03dc0b48ad31e4114563078a7d1542224458744eb93e61e84028850b0c16159c1b08763036240ac0cc44b796c228ba259c5250cc111ce31587430f2a20d21ddc13d09be0eea1eec3dd13950196032846107ba1f141dd446193961f144d843dd8ad2273a1ddc56913650e464568999115a265a1b6ca3712dd0a4621a8878851b09542da406580ca092600385670fde16d412a85ab017d06ce2ce8950827b137c4d8413185ba216a052c60f095501e63058299053606cc09e4071814e01e2032c5ab09e62a5428a85ad0b56182c03280a5026206c42ad828d0bde001c2b3830b017e18dc2f48cf906da01c41ed4131814a001c54a860f0b5616b403282e115460abc2b38e0717ca04c41ee80d70b690296003860b152a145430785ab0b5a01941708aa3055e159c1c882490ab202947b18be5053a0eec6818461026311dc30a8bdd0efa12dc4c740a58c6e09944414065952a14542f7860b0ace13ac0d8855b0492019431a8435100213442f482691a020db412b83da80cb001c3058a950a2a183c2d282af09d6152c12481b11546159c1488cf90cea0db4052811507b611dc0328615154a1dc43bd87270d1e11cc09885968523182c54a85150c1e16ac2d684eb055e0a4414d826909aa001c05f88a71eb10a462f78291096618f442b91c108c513ae3078a950a2a16942d582af0c16159c14c82971056044c60c839109d511861b6846107bd13ae275874a808301042314b138bde33e468444618082118256dc48f0906268228ac5ab09e616ac28a4aa59372260c5ee82e912e514562d2860f0566129c1578a950a2a159c12483dd014a405406a8efe8a2b183c25382af056632b4655860b0a2a240c2d6888104ca2a9228acfad0c16178c2f28515053a306476184eb23723e9426780eb096a165c727810513452b4e80c8dcf0b2d0c1618280be954717cc551454b84ca152a552c30b1c692a8e2fb89b8952b183c15784ab12321d9a546c4d3034e131c04b8c848a97152c21f4a47841e313c109429587fe0a54202491793ca245a51bc56f12ed280e4cf856f139527962b789958926269213ec5f70986148c13e47d798320a823e4c62b0c5a2db21f3c42d02120f9c22347c589be120c5ce478f96de2c4a20cc301150d0e6e17a902509b604ec3e240918736256c4cf87d7083211dc6708091132a0bd43e444b189b6096c2fc9025163619c43ca85250fd902463b48bfd0d96024220ccb7d0ee61dc436d89e505ea10643b4813b09621e3a4f2cb7d0ef61d043b98ced154a1d3c4f2878518062a8a3ebca7d133e256c3eb82f517b91f5e4ad899f16fa1dcc8489063153d1bb626a82dd17f1) (ReplayFast.packedGroup 6 0x278c82c890694a702c4187833086fb15a41be8964929f25342b4894e8faf239c659893e8cb7022c04784ca88fb196c23e8eaa85a309943eb82d0949f10c481e4a3b956a3d1c59d4a3781de312a0c5c2670315289e7428a26945704246318efb0c21286e06b8216942333b45d08ccb075633721c6c3091f0e3e7410cc1ed04320e141c64a0b879e128a3bfc77f1a95281e63b8b74845b08b48d14a0589262e02501c5670cba01324fbc485110d279609380a10425277e24e88fd090a26da179c2f3022d27760df83e1175d012658b8048893b127424188f293af159c5f9804c938f401c593471784761c5a4cccb2f167e0e145864991895a29f46e74925811e02b45174093924a024a06dc03107e6036a4acc3d308b924c62fb85f516a124962f1901a8917122c1ff4923924a248c7f5456586a61592491c1bf026a1f9a293c3650a4d24863ce8c5e861b0c3416742ed85da2b7a2f0c1ef03da17841c5491d89aa2fe242ec85d19f9076e6078397005e076a48bcd45122e3bda39bc0bd06191bae281854d0dd614b21a8c5e706a1076e28c81da83db07b439b82f514762a42239c62b16a507be0f78a8f05d20bac51c438f871e11cc1c54917874a3be248ac4d916c524361f7859a92132dc4264435d86ba2d9426c8b5891af2d3449184d916bd215e31e8857081102ee4d6897d11fe02ec4e148ad874a3cea42ec85d1bf1229e25a8dac9133378478f4417882e10446d048839afa3dfc1d58f7c863f142c18f485d87820eac6fb47ef8fde217243dc4df133d216e42d8d6890f304ac74547d18fa22472408c811026e33e240cc81d06651f4648c88188def1bdc3e847c592a625243e2895490bb3e7468b8d8a90b73d341d58f50907f358c7a083ab1e7920ae79583ab1e5d207605881668fdb35746b0839f1ab5068660b88988017002c0d047d58dca1ac41cf86b68f1f1e3c3ea83c3076a360a3eacd8f076e3e5a189c3130fd91ed63da87d519e2362240cc49b090224c23f7c7ef1b120e9c6c247ef875e33023f6cd8f1f560eac7d043518bca0d423e8c7d11f251f56696839f1b051f466c583a51f391f267e4829c8f1f3eac6c483bd1f2102766a98ebf1a9d0126071813706e213547fd84090092000c5d4809d0166483c82a46cd97fa41cc3824693821228422dfc6130ee61b343a485be8cf7167c740465b953e121c555452b807e052410b448f8bf2184c3b99091195e03f43c788c689170d1c1ec444b8c5a1414295881d0cb50ab63168a1a855318b4378405380a60aa4156890d091629d2156c2a9091e014c241892e85530aa4156805309062422156c49d00a50aa6247860f055217e4029804d02d2184c3b99091055a112c831862d009a3c0c3fa857f12410ab626a82ac891f17e4026825b17f50ab62fc86130ee642443168477195e03f42328919091e0dac7084053855a259c15688fb009a17e430880530ee5176e1b088d6855b176c026860f055a05a477f86931e05176e2ed804d0cf616744b1467b8c5a3a022edc67b009a176a3e0d0230001176e2fc86110ee642442ed8cb320c623c23c7c18d01c51d9e08481011229176e8488bad0bb632ba364c60f0d7712ac5b446a78afe1f32349c57f095519ee026867b0bf218443b99091196623da347c4ad195519ee2ce862d18a1176e0c680fd01c510061cb834908b9009601284008123183c04843918722176a33ac5fd149d019e2bf80668a2b0b6c43d44558b022f0a21bc34308a902de05980b686bf143c28a42cd886e0d7a165c2cb05991986318883e8be30a8c2f8407380b201ca302c62f0d9103962b980e48acb134c3e840898112282a02fca0500bd156e3188ca889d735ec61a40b7816e33ea261ca05150d123e2ce8e81200a17dc2fc849d1211106621884e5107d082e07e87048383096c0e041b38bee17e4539406786d6150a026c41900ce01342b381b30c8a16d41058365081106ce00a80670ace40ac2478309083206cc30782a7193a3032247c06705b618dc606841888e715a41c64443891e2b5a20cc419002a183c1568adb094e1d9a05ac9ad137202d447f441989d6019a200c2db005a005c54381cf017d0eee00084ca871b0e34200436d8ba615921aec4db0cf50c6e2b4898880cf159c02680670636275c3a5431b95b6019c1ae804d0ace16d437c83dd083a0c6a1aec067009a159c2da86f9083a0c6c1dd8b9c86371f341b3918108050a462478a6e84fb09f44ee859d13bd09f62cf85a114fd06ce00a81b3131e25f4171896a836700544ac40e985b21062033c04d1e32019c07481b3129903a62cf85a1138d019e03380e90bf201342b3819d098611dc18d8ada81d3005449f4067809a159c0ce829108ee0c6c033837d04b6335c83b406780ce09f4074431b86ca1d2c609835c8523005474484c30bf225aa13ec0150886258a0cec62b063503a600a895c80cf00544b3404d833a01340748c0500cd06760ce804d072215b400a856702f604fc23b80fd078a25920cec04d03390706084885e833b234457c4067802a256a026c04d0ace019c00a804d033a09f40e0860f123a17e467684c30c2a1dc47fb829116421e3c56a42918a4a08c213ec60f012229745308a650b3a11cc26b84db178a296a124c29117f907060ce80150c1e0244576804c833b159c12481c104f9002e005819d1b2a)) (q (ReplayFast.packedGroup 6 0x220606a81248fa31f4482182b2908f065c0ca803090730a9430482ae904f18ac1698bd6900322646a942d793fe0b5a3fbc98d12f60ba44ea47f58c3e16d21e9c3d31e9d092e028804b04951fc600a800e8edb361c6c684b51a6914063b6850116a91fa611183da8faf01345f047698ed20e8c1de8d488ac72f7c2f2856288ab1c2c85683fe861b0b6c28681d51d3a115426189ff04720c3233cc1910cf104a6094902e8f271dc47fb88628aab155462c4777890a23ba3b6c50112291da678383b11a8d1bc60938a1b00f51bb61cc839701661fc236ec3dd072d1b6e02a805b1b090a4e1328c1905251ad61ea895886fb17641be443788a610dc1ec4685802a1e222d8c5990b61010603b81250081062e0e8818a8d07128484246778652085a339cc771f920b3a338c01511ad198e6308031032e152a0f1c019032e0dd404d84f503c518162f18bbb19f117c631a84d31ed11786601907d0f5917362408dba82f3137c0fe405d8afe17b478c83670d4e206c1af82b10bc617742eb8b7900ba05e22b7c59f08e511ae30589f30ae21e841b180510d0907f62fe825f08d607f22b2c5cf215a14ea18bc1d50b9a0c5c170879d1181158683081568a27042450944b3832232d2258c62b0c6227c2246c4d319ed11ee0c88950823318ac08c44158322239a1eec703114503d607a905d23710e3e13282ff0be21e8a166c70305990e36318862d12250df62f185e711010cbe23d832e85e310b423d82f0853f18ac14f433d84ca1732197c42d0c02105218dc48d0bf60e1426f884685db137c84542eb9e663cdc1d587ec849313441244025860a0092148c4d507fd098e4e38b72849310d448442158b6a1c0434341ef8c66144a0f6c03f081103a60178ec48123008c4f3406987e20922007c06900a61694048800f0ad2001c2b3806900a60c6c074896503da2d94302848316b107b612d82eb042903a626983f10a2a2daa048c06900a61694034800f0ade147c048805301d215a4307838f063607b40f78263065e2d92131c25b042b12cc3f441ef958e12c455f41ed8ad20fc43a581ed0c62248c36e86e120be18ec292912e83db234455740e9801e01a42b480530b4a2592007c0e903de003c03480530bde135416d8bf8801f01a41c681ef00a63ff410a856504c6003c2fc88c704b61ad4309852105c61dcc8ee8ac30db610c419e400f94f62914007813b03da02ba131caf714ae2a7409d83e503da1e4a10ac5f30e5e1dc47fb8eef0e5e1dc47fb8069042a218c5498a4b15d1085639787730c9e3dcc5268a350ce241ac0f641ef871a01a407480530a3e07bc16d81d50b4a32f422a8a310c261df437a82630522198c4638827031a085433b809b13fd098e0348a310c261dc47fb87732122098c58f88d110c60bb2131c86304c507be1c680690d06184c3b9871d03de110c148837d145620e455a41ef80d21a0c309877d0dea0f7418a88d103dd0f763978773212201a413188d103de12c4524438d80d2014c269811107e20e344008b61048d0e36034860f00a6169451886130ee61c7436d80e913c6134c088838d0eee414c1a985e107ba158433885e313f10e36034805301d2183c2d289e30eda29f42518397054e0e321eec05306fa0a44331892310510df657388270ce50cf60f687f715790c360ea830c84c72b7c8318a4c81d303a4131802314a9098e07486130ee642440b787d681d317cc2fc876880d301a42b3902b00d2013428f80e90b4a0f72074c0690c56013428f85a506fa253a034c26309aa03a42ce862d00d109f62ce862d2009098e074859d0c5a1fd4074859d0c5a183c5d58e8081d309f446980e90dda2bb4544833d1596307430988c70ee61fd4290826316ba1e142188b668ddb03a42f786ed11a5159626a80690b6e15947fe40e991a603a437849e389a6044428a40e9990209440748c8108fe09f414885f913c50a461488a2b14dd278e13e86130ee642444f18a2b20c60a424f1c6db21223b4451d818d155111fe26983f108fe091a074c1d5186e1154127809b0b4e03a2469c27d0ed236fc46347698046278a378d0bd12ce17e465786d50efa2804308442985ba0944214427d84fa183c3c482e1056f0aac196427d856e1cbc3b990910ed2234c28f86f102de3b1c2ce827d14460bd42584769856e1cbc3b990910ed2234e5768ec70a3e09f48318de48ed31cbc3b990910ee218ac37887430a3e09f483187691bc91bc639787730c5605bc37889ec8ac3158450281d319091dde04d8369117914561f885630a2a178c675430183aa1734636824f06010ade3bb82dd11a618cc60682510e5e1dcc36d9091145a231c0c6806d18ce06fc15b906312e128b639787711fee218c4688a6691a7234c2e88a048eef1cbc3b9862b0e861cbc3b986db2122168449f88c7195e1ddc0848aed128d281677a8bca8eef250415b8777037e04d409d87e7145924761aa8a04921b18ac31789c288f31bd47d940699d0216dc23c80688cef173457f8c668b7f042413b85290ced144e2898d088b731dec24c8eea8b6f16fc2dc85b7190d152676382d300d315242db85c300d120465ed8a588a2f0dc4408418b8a2e062a28cc5ef1239115628c890c84d3115463c407984d201e23c1c6310f0509be305826e85970b1416540ad815a2a3252cc63317e90016207800494ab) (ReplayFast.packedGroup 6 0x143e041ad88ee185c3bd874108ee1d2c1f8859709f506ae286904282e30dac4eb407d8ae601f20aec8bd086a1c14064877481b701bc00740d388f218ea068c1090df503060f4853c815b14e41a88846812f09943bf4095800a0b7a049c5fb0c022d7a047c50f0a81022e09d8386811327bc51982e913f501862fd856e804f27344db83851339001604484d30c6a00140cd82b10bda32944088c83004e196c00083bb098e0a1c16185d90a7201841b181d0804f134c31a80050112066c652808f050e14e467485b4800b001440884d3000a17b466a87a10112024c04a8143004e00040e840278116152c2be84d309ae06b4029896913a2254c316859f004d025626980050bda335404980950f42134c2f68cd500a6025c4e686a717da15041a9896913a226744d5862d0a12096c19789b6812f134c2f68cd51d6602565ca80948127134c00287a101120744002809306ea176c2698cbf0f420fac000846702ba07ac16b4093800a176c2698cbf0c6a32943d082870a820fac0008467144a0c1404a408d927e06444b140599b7e272a002c4d3011a024c00283ed0002119c1a68908800b022400284d31249012e20a88f6800b134c2028089011a024c51780d30b6a07442ab8005098e375c056400589a610141ff804b011a02240498a2f01a616d40e8855700b2050c2bb85530af2151423480d101820f8c31a84d7035a036c323809705c200143ab817119a6324463f8c6b03ce11bc4aa85890f1505c6613817118b631945c481e7075625120b8c171043a06ac8b486c50482308a002cc53170a311c62680051885036e32182c319fd025e32385d3059d024e26983f101261f9c28d859b01b6178c12384c7012e1e220e8ca25145d023604683f10002023e1f584f2811b069c2698089145e023c26986350c8e0b1413d8435087a10ec2ec82c1011a02cc06980970b6a00c414a81d910ed023e0d385d104f6050c04484d30bd6023451783ff016202cc06980970b6a07442d281d9011e00c20e8c5b50bde0774017887706f10226269863505b60f2c32381650112085c1078099183d022604484d305b618d43238ca50796074410281a683a305942e982db197a084c4a180991769023e1ad858481130f2c16d84d30c6a13141f580890c8e0b6c2e981651a9640e4620809903a102261e583ed07d6131404782db0056005c1368089207231043b08099042e134c31a8ca51c790f2e269865b0a2a0004269863505b62bcc263431d8566393a0e8c2db0426085c20481d106390bce0c682f2838f0b6485b40c9808e3d92050c5b501422fdc618834b0fd100e606481c7007219f21e4c7110de108de1af823681cb0f24072438b8bae38ba194c2a30c1220c215ac2e90d09080e2b8902a81470f2c856402784b6009c58a87ab014626aa0bac9cd071620dc7c5415d88463ef203ac59900e9056e2da87010a79053e5e0814e82970d1c3a5410b91ae003c28040f1821a042c078845c806b3ba401a816681cf1a34099403596c23d4405980b11eaa104477480d5065235a46ef80e71ea20304624803481cf3d44059839d01ce3d4c1d983a71e962e6c7a640e79ea202cc073815b1eae0ed40a5415b81ce0e742aa414b84863d2a073c85b01aa3ba2053cf1908d501f6303862080e30404478405984f6375c642400d8bba3a7402c835f0a7a14ec1b38c7b0c7e003403b807d0162039c109400d8c6a18cc444800d00e2440401940598c7a052c02c85391ef1016631b863302962ef4865876f0c7e18d42ee854106ce0d84295868b00b2085c79480a680b318dc3198bbd0d52016404683f90132080c00686c30dca1abc20680cd043a34645da86b702ba1bf20a5c63f029616cc107414b8c7a14e42048099230218f429c901f0bba07941ff814b0c5218d4319904722620f8434586ad0d5e1b9438a91070d52103c0ba841d17221a2415a815b0d2d18a640d803e870f409c365906f22b20e1c4ee84e68ac31bd435183190e2e055a06dc14301b513c631a84d319490d76080856119650cc608288aa849b335c007892683af251c54088e6838b155c64741a18aaa0e820ccc0190389031e40080c707620ea46a640c79e1e0f0c6a440c3895e13ba037cc2b0b320b64615826503ae030c17f85a700de09341988329034d01be16c8c2b115201440eb82ff071e01bc13280c3048d01be2d385a50c66095481b8331065216d4201858503360f3c063819900de24343e2835d0c52235a0cccc0d0565031e28089df00df37ec3e240519856075c0ec88a90f460bfc16c838f0c66143465288a30b4a2fa42d3857f0b660cc4063832901aa01442a0806f09a613c43e887d50f8a37ec0d0883f10ba07c444140518332014420148a38b3230aa3abc75713911f562559043094d1e260d3903685eb006c31b878905ea1f547ee800c8fab18d4319801b005a00bc8238d070fa90bd64ad801b0f1218dc4b7899f05ea3f7434447898c6e00fc03b80b3216e215a3b1c571144916fe5f683d7031a159c73f42378a1615cc30382370ec50cde848871d066d13fe27f87da8ad31c7484885bf0e850cde13985c7066d0b462be82db18c20b42180c57d0b690b463048f3905a109ae17485690f110756170833c83030b640ea825100da291c0c0826b0601226600a816e90eb134c5cc483f907e21d41e083a71ab9)))) (q (q (q (ReplayFast.packedGroup 6 0x1a42a8908506a206643b58b6901fa24fc4b1808d0b4209dc368874d06be21344b2838d184a0d4c2b383df051a0bf21afc149210a03f41a881990ed62da404682770da21d3449f89630b4203ac6348ee512ca0c9c30386210ace045c28c896686a301a40a48107090a040c08690850aa2257427e8c2f15021c944ab82591c4a1a8c16c832111b2068a199c19b1c1638cc0bdc11d011901a6083806913420414842895f195e1b4c39186a1021a096c24887b10346111c71289af026a10ac81984d309e61322034c0691116264a034c17b136242144af87131366180c0838101195e1b443a686cb04b615ac26a8aed06d625cc4da806916b626ba0bdc57d02f508d61cb90ad1b89071e7a78ccf08c906ee11a81bb1c8620620a4c6270b0605241a880eb020e126c7278ccf18b905263c38627210a160c0a480eb215a1fba0a4c14911020d7c09281c706650d7e0a4888106690d4631280fd0bb20e04038c10900e10cc61ee902e85eb0c4c075429185ea3f5209cc18d0d4d02862bf80a080bb013409c88cb00ba1dca09cc649009a287c33d900e80bb137c26d8139055a2d2a014c02900b909ee13f85b484d70d54198425f8c762e4c36a88ae8487120414f422786be03a20fec6071c3d075600a8612836b0b341b881d1052103c6078846482df16743eb415385ba00346064103820601c2083c10711fa05c447b800f002a008c473815311d618dc16d8c0d11e22b6c5154153820e23f40b888f7001e00540b7863104ba054c2db8e8120ee0d4c23b80fd1026089a0a9c8ed02e223dc2ce88fb0b4a23e413588fe820f05c447b88ff0c56041c473804b0b4230b457088f111d206d4479410782de23fc31588ed0bd605c447b81530b3a23ec08388f1044e15a440a807f0dde23a4475818183aa0c520a9c62b02de23b4335858d05c20ba447488eb1ba21b0409a84d502a623c20b7c8ff0c5605bc47e817111ee0604473804b0b4218ec36a81fd176623a20fec38f03f90606315816f11fa05c447b82dd0be223d40c088fb0b3a14143af824311d20e3c475835111e5090e3c1875d11d610bc31b8c0d11e106060b788fd0be223d416e81710f4e163c4788227085e136c12188e9073606044754243871e2b94475416f82e223dc007801511fe18ac3978ec702de1dcc2ce88e70ad223ec16e851911e107f62ad88ea82e323cc47f817109be090c30381fd11f1090e0b880f7181505c64ef88fd048605c40c688fd048609ec3b9909104bd05c60b88b6884f7185430b85f9002a23a212fc27701fa0dc4409817182e212aa121c8fd11a223c20fec57d01ee188447f85d704be14ec3ca83530e3a05ec478842d1cc1048e2d58242820f222c13d855511fe222c07588f303fa23dc08385a511f20e1426f81231f3d09ee0fe88f7111603ac2d288f90ad623cc1c2812311fe316426f8fd683fb15f40aec50d07ad041e26a888b0b4a1b74479810701d623e41c286330bde147c13d86d10d961d340ae85a111ce3da40fe415d8ad6140c28f860109aa17bc6348df100960d4c360815d11d6293c47a427b84ee45f402586c111d508de4ec838c83fb23b40b488ff09be3c4c277800509fe23aa083c4d5111603ac56886dd01fa08dc0fe810111da23e447b82a3070a15ac1e586b71ed2239c02585a1020e2eca11bc57d027d07f618882a5020223fc0dac5fd09be09ec0758481194500f601e89a5135a137c0fe8477046e12942c188db036907f626f862b0c12421438990670c4226044d380eb0ace22cc1c281fd0f56102c4d485a104ca0c5c4a3403d8c121034842871320ce03ac01e844b1d2623da225c4df1d620d5438e831b0e7a211447c440d846e12942c1840d0833301c27e440d91fe23dc315856917a1102e28185fd12e21f6c2058796846f1294194898111da13f438e8bd1131d03964f980e5046d03de0f580f7094900f601e898e838325940e089a681ef12842be8fe30aca03dc075840d06e205a40f3c76903cd10360f5840c882b082418943fd8afa0ff2206c57d094a0ff62ac813f20560fb6158918487970404474403d8212308439286f50d461b5418c831502ae00f413b43bb969e32ba1c6c5a10cf10e1e640847e831317dc0c4406580ca03a20f5c58103d5024e2fa809286d7167422543518c5e10621a6c283140d0cbe0f881f30a65068e080815081d7264c43d8ced01d61ddc3d540eb81d627d44ad832f0346265c2be854306e22faa0d1c9f512b6068c4bf899f132613fc4b782650b4216744a283171335068e4cf80eb11de264c08089f703461cf44ad9091071e45f44b7432f933e06344c988ef020227dc6ea873c8347154447740eb933a03ac241899281d7068c4cf872f0ef61d0407541a3802a01344ad800f0b4a265c4eb8a0306e206340d18230863f250c0ffc1ff0b690c165ed830c85bf14e416bc3fd11710b0e2bf902a8583094475642378aee08dc3d041eb83d61f3214ac82b1aad0a1e1af866284f718242714241855e0c7a0f5c57d06ce3c6405041e9855e1f220f3cf151e1a0e946a941dd84ba290a0d6c4a111fa05c60d6801502e2003c47b41ad83ba06b447b41dd8afe019c140836b014106b625084770c2e1dcc84881ad09aa0d943a582cd03a20e3439881dd0d9a03f43f189130b3a3a020eec3e10b2e185c3b9864f1d0212e42ce893483a3) (ReplayFast.packedGroup 6 0x2b4815857f00a2219416e85ed0166108400681e30c8e01dc16f818b8956062a056c0ad205506060c089c0815b15f41558203015a15c40a3823305860c7416e85ed065a343c60d830f19aa0b1c2b1878d08420b7c3da8b49007e22e2101c2c301d5051e119841d0b6102b6161820318b20c7412885ed20560b74109800d0c8e0fec136814700da15f464082b7015a08e416a830e84db17b4815800d063a080c03685370afa0adc11c830f04da0b5439c860c863b0b74278431b80ea1dcc848801513862afc3f0918b204e063407e80e316690b8e0c689b305c62944520912f0d963fdc3ed8a8485c706344d982e3152e44bc3658ff714962c02171c9b3031a2eb484886ef06360b8c18a431b831a2eb43658ff716de2b1a181c2a5177108060c882008603167463a42159282168c4a3418b874203aa053c3af01d501ce10a86370bda142c30582650bd201cc053814103161812039cf1908d6127410a86370bda142c30582650bd210ac78c80750ee61c7400a860f1d3a05040c58c890ae227cc251835309de01cc2228fe116520c020c5c19503150c064488b3080e713bc31b80730602270c26c82d31cd50c0626f80750ee23fdc41a4215967a029c3d081950a163a7410a8f1900ea1dcc848912f08fa17b4305871d002a183c13882770b8e09644028c890ae227cc41484a309de0d4c7f084451d29085678c846b00ea1dcc848850b17da063409b85ed0c16065430282150c7a23742f442158a162fb40ca818d1e3201d43b99091002a1814180857104290c0628585ed0c1608bc2f485e704b21b5c23142fd8e223d3c2a04075802a01d2039c5ed146d007600e807285f7007487142eb803a44e2165c01d217d0af600e90c085771e4447e412d825a23f400a849d1f5d09ee05984e910ad09d62f6866c847704245a78274846b2d7c1f38b4484170dcc83542018b421d92046cccf011907ee2b589bc83f3125413541df801e26ea0eac8d1166d05fe3098773212244bc0bf8aac830323444d1417f821209dc383915282e3041419b41558b32100a0a7c5a5068d052603d80d51e05046e253831c81cb08d463940a1824e0b740a68711042d027e1578087821a05a408d40858d4e3c641b380a0810706b42c5401d803a020c3b9808503aa17dc3f9408585d61f92041c69b07e902061a781d080a3014417f826505b209441c190330b6a15c43c64075893a185a00ec01d01ca1f7a00ec3f50d3a417c00e87e519661e9200ec01d031a201c30480e5013e021403a857d18123acc2a1862102d21444404817f02e2040470c4075803a06443fc401d810602040c0801d0b4a0554080814e803b03940cd88070c1217ac04180870102021400e8ddb1bba371c03a85990596000200ec0e50336201c304809f0106021c0fc81491d5e03240ef801d0f49052607283e3029107e640380e5013e138c833858304f605a423b820b003a1ef20a4c081010a0fe460781490f6e265c08081fa83030604403823b06010606040808503f21af435083f481cb0804041808701020394464872d086222da072c201100e020c043808507ea1a7c34c875b20de12f40c088bf1d1a164c45d87fd03d61c4c7f18beb01c906061008083010e027c17e83f50d3241bc25e86a10de60af415d82fb110a042440a8181105d0bf615d8201013e020c043808110ce12f439a86a30d66218417dc80705f61c3a100c2fd0402216416d83f510da1a7444e871f0212308445b42fd85fa0aee16d8303010602141fa86990d4645643a282bb109227dc3d74303813e020c41e8e670dbe1a840d187b285fb201c17d8874857b020c0429159057a219c46482bb10950af68ac906f0106021c04284bd097e0af442c42fba1961dba0aac7d302aa1f2a105c20b0d3a417c38f81091d2d082e04180810d650556040808507261ae4472409f82aa027c3ec8155013e230c04386ff1161027e041809f04160bec3de87c312221cd43708e6715da1eba17dc08701060bec7f484bd116d0bee04187350d46068a105c06908ee04245c3409f91421f1c041820b013e212a105c7c7071e1544417415582aa082c2698bc68417082c2f884d307e212dc649420b810e0204042820b10a23a34427886510460d743d7420b8ca2020c2f88e670dbe1a840d187a90b3e1f4a0aac8e30c56020c04082fd103e0c0c31d8bd30d461afc44b815505f6082a181c81f11c6167c2d088d5119a00a482988b10b4a21f41a983710ffa0c6c44b42fd85fa1e1444b42fd81060204359869922b2399c002885285f7020404288e506e22332175c08106ba1e9204fc09f03450a361f28fe9026a0f842b14023801e005401142699c823a1c0958d76817f0c0c05f423f94c62b640548b26846b46f410b414985d61fb41db88ac823b2c740838b5b154d046e4938e1a800f043400387bf1ca5023640983651e9d01f65ea8bd90c8d01a60348107090a0d4403e82dd011a30342ef86e91992333a046c351210a0a341a8807d05ba041c034808d023a0d7a046c10700d20404705811b1c4a05248428351020e04045fe896100fa079418883210656330c72b8e45043e0bec37386c7047d01f61a8810700d24214046828d05fa0404199807d04d2259407582351cbd0bf6842806906a202341468107023a0bf21afcc0118190bf60808e0a851b35b41c0408d820e)) (q (ReplayFast.packedGroup 6 0xeac20780dc80af015c0b0846d019905062108ba6819b00ec6638c8b18ca0334208821d059501ae06c8141022a00ec2da85670bd605240358153139a140c2f581150292273401d85b50bda1614320864313aa05946728c57079e1d5c1ff8147041d059631586010bde17ac4d5842d007616d42b3846d09ca0fa44e0825d000a25ea0a9c03b0b6a159c08a814900d617bc43486110ef21d640a989a7135a140c5ce846d0a99054e01d85b50ace04540a488690c221dcc38e881680d717b42f585ef139226944e289310c22272c3b98779173a1d64236854d020e17140354149807616d42b385ed0bd617bc2d285790aae03ac0a489c9145626920a4c5eb0bde05244d582f113a105262e585d30bde003c15082e117ba26b40c489d2828317ac06c803b0b6a159c081c5ef136e28ac4d040cd807623840668b8e81b317ac2f782b281af008c165407d8fe2384201dc0d700760364385864100fa195206cc03b01d6036466383c30b66334206cc03b01d617ac2f783ab075e12a466d407d84420ffa01dc03b0c8232fa01dc0d90b96174c0a0803b06560c8c03e8299053608a48dc802b0835035e2f7810d0c82041c0818b7b01ae050e09384f9081105062f785eb094e0acc61c40d98bd603648d58143028103660a080d9029232c4123804c829305042f582ab002a30fa0a1ccb1002a01f20a0c5eb0bda17bc0b2819b0eae04344938bcc81b3095406c4137802a0aaa06cc0d90bd60abc614407d8c8217b432185eb0bde043403e412d8eae2f3203ec24d00f904762d084b28223042450440fb826e2ea40bc40f780a20c1402f40f388f22482078c3290949031e3178742818317e42fa8a6b14be124c51540bf900601d204bc1490625025631a85ed012a41d203bc1eb012e0ff403b409780ee12940344087818e03aa03bc57d00ee182407b862080ef15f403b838b0a7501de2be836706e20c0a02fc00100a2014c02f818d0239017e0288001054e014c0068c610f4214f40dc850f0612088c0ba4001800200142774001801a0144000853d0a76017c03b808706c6181c3058053031a25a44c68c9913a9021e000800d0a7a021c11382db001a030429e81ff0985021e02880870e6e3ef2043c05f001a000429d863700a217b41328087017e402c1a1834514da0a3c14484a305fa025a05fc26502820034060853d0c6e01442f68847017e0b5407d80f301da29b45df8a2502a6013424e87d51f5d02fe00681ff0a79025e0b4812c810f09940068001063e14f203bc00d05b6318403b81b904ca19ca03bc00d018214ec16d8c6100ee30f40c182cf09860cfc1b64077801a14f429d863718c201442f6814104ca182c0398b05045e125c07d843f2202372c043405f9036000600685e50002250c0ff86a70bca00044a181cf0a16143c2eb85e30c6e003402885ed030a01dc02f82d11c5d01de0288053000a025a02fc05105b63e040068c6100ee27341cb82db00be13ac15088d7054e26dc734823e80ef005c14340018002014403b8737017e02cc0b685ed0d82003407882af1e0219c478140f18bae003431081eb17d6115c2a18197016640542eb800d0c42142c2878beb072e115c005c00b01d502fe16d85e51f02142c2eb85e3001a3184028886d099e050c60c8af117d607a203bc50b001a1be2010c5ed19c5003605f8077004214e4006820502a9003603b800d0bda2ebc2d9864707f6084a05fc0210a721914106840880ef15f4028802102d614e40ca81970afe01dc2698c11022207b464280bf055e043408d40bf89a624240e180fd02d22644083407781e215c4434857d0042063405f807502d61dc47fb857f0ace062c03b886302fd062e0ca813702f318140c5416b81e200342bf857d0ae2014416d8a25093a05ac5a08275094503c6006857f0afa15c402880f105b6001413a8a7d0946289427788d702d63c82078c57d0ae227342bf856701e22a9c5648acd02f22aea078c5710afa273402880210a7206342bf856704ba44bc365906f01e22b6458181a102f22bba0d0c9b70f0241ac0d08af4839b17ec56741a1982208d2078c57d0042063489790910dde1b4c3a0825d0a7206540cb857f1f66068460880f10469068607888d709f503c623b851714f902fe2be80510042063405f80f100a604764b4825b131a36dc4bd40f1817e03c4028857105c60082078c57f0042065c05f811d0afa06342b385f50c261dcc48c8539118e068426a84ab01e10686848912f145628e208ec0210a72414c05f857d031a15fc4e0811d0342096c0ee411d80a215c42be8021054e14e482980bf0a6e15fc26a816905fa047480b8916817f014418280bf04b2001416d80210afa0144006818d0afe014c4e082750343247c11d89aa817f0b6c2be8051001a17b47c0830d00a602fa0a9c1e102d60aea05fc66d013d02b6129889e804302b42b880bf02a616cc10b82110c8a07340108404815b02fc056815382a610141f885b30e19054e32285b3042d02fe2bf8571017e15042e78152831712ac4384153817e15fc01f857d031502fe2bf803f0afa15c402884ab215a03ac15787ee815b16cc412407780ea1dcc848912f16210146056902b00a20c7403b824f01323ca42ba88b880ef17b416e800d0c8e02b4640902b0afe01440f18153040602fc03b82df065a40840d080ea8407) (ReplayFast.packedGroup 6 0x16426d888e818300ec0a0834707be114c0f7408386ca13541ff83ef0cae332425080c0807300ec066836509aa149c093863301b200e42318083055e0df414987fa807303341b284d507fe0fbc29381270072114c060c0c1086d00e601d852721620d9426a901f07fe0fbc05281270c66161c1ce8595045a17a406e883900710376014819a81b3135431980d481973b5c76f8ee31dce350c76e8ea31db2086c19c80cb1705035601d874680733bb476d8d4500723bc2066c36509aa16641ff40c182820f7a052c5e71a06011c5db4095a112018c41d814480bf1e3c0754049814a183c0758049012a017c026849f14562d0c4d4867b128d02a6269803c812b03ac0528049093e183c286809500a2003407b853b0b4a0a9c18480a9215a3e2c10c8fa0812b029404a8571019a13d4024818d01d6127c2b380c10c221dcc84880d511a2036206ac0a500920334829803d01d6127c04a85710ace03043c98610819b03ac0528049093e02542b88567018218443b88ff70ee61c741a980d5019903665d68a6e81ab029404a8571215a14e41a985670c1e0124075849f000a0fc40d38a0b0b6600fc41f8a11110608540f98e80819b00f44318f66812b169401d80a517e61434319804901d6127c85680950b6a056c0668414812b28c432e818d17e60d4c04a8615007a1dcc3b8871d1fee2e04431855c8093029402480d90ae203542868bed21560e5c29c860f09aa07b407582ab09561bda024c0a501aa037426a80492176400206ec0a50ec6036601d80a5201603542ac8c8d0562057406c85e30bba175c329804881b30f5c05240d5814a183c02f800d02b9029607580a5001e265406c87732122335c42180d4818f031c01e40d780763352052c00f014a00f448d800f01b21dc47fb886301ad0296007891b01b21dcc84880a522fa0f140028a3e814b10d426880fd014a117a06ccb7d0675035e54185d5127503566578a688153159c32e818d01d602a42b6898d13aa40344bd40a98ace19740c689cd002a08c44b2408197b6145202ac7b501d5014e24d80ea808b0d54075404380761b0201ec1070202270c3158053010200f4075849b008607ec2d289bf0b3a18ec3e78691078604ca021c0530086270c080807f010200f40758975093618ac100894b05b602a40c680450ac20d5c39289bf089a0152054c35904d626fc02ac519134500f602980550c12138c01e408180ee26ea02ac9c30102242c5388101090a0152040c9c30086233c2cb80a8807b01dc01e89ae8087010c4c24053808626144e080d500a6020406b89c303be01d43be86f50ef61d0418a82e1067a2fc45a38023142d035e0ef80750ef61d0455b8483110e270a040c053138606040d580eb09321f743bd8741110e26ba029c0d501ae03640008081036a0754021805300ea1dcc46882ad20aa283a06cc04300a601d43b98ac111a20ab455689eb06e2012400682410a75035e324804300a601d43b987431386013406b859d093a479444740d78086014c03a877b0e82036206ac0d5031a44bc84886ef1f66270a06ac9c101ae1e8450180d51441035e0ef807501ab20cc4e1405d94062da443f80e280af003c2dc80748087010c02b89c11386005458580d500ba015c4e089c30c56010c03a877309be1d0c028859d168d035601d80dd00ba0b740218057138201d43b990911386035c8f280d517f2135459440dd81ae010c3d1813500ae270403a87730d36270c26f81a31255035e02180571382005458589c280bb010c02b89c1002a035c24e805d1126041a06bc0d71296010c02b89c100ea1dec3a089c3113203665f88b4681af010c03780570a1a00a40c080eb06e2135402b89c10932010c03980750ee21c9c3b99091138616fc18d873105da2ada06ac4df204e2ada02bc05700d203c4021405780860a8c03486831b96041c27789c302023aa40758e5108b2116c66786dd1f2a36341d28f9e8087010c0ef80568087010c02bc0571381010e4e1805101aa013439780430ee503564e180570a1a060457683710b7e275c2478a3c819b2fcc1fb8be880af26bc4e1805700fb04040834057820e01a423b805589be17f4315855113ee36ec39e82e10d3642440a8815704e645f409a81f704b228f46a589da808b063429485610c75010e4a582ad137d00ee02a85ed0c8600ec021819b039205f44f2403b807601142f585ef124d00ee2f7810d0076190c06b8217008a17b42f5812c808b015402280d50c82050a022c5ef019a135c02b804516160b4a022c0450bd604da02bc05700aa1904568405780ae08f45f385ed00fa015c11e8be7019a135c2f78b0b0885015e02a83d500ad035e0938054819b17ac2f784a71135011601d80450b6a01542f585ef07aa0acc6554045819a32c402285551941011665380eb008a0e7c64f404580aa19042f685ef008a0de41a0803f080903362f580eb0bde033465083ad0d1d03362f580eb0bde033464f83b90d1d033602a85ed0bde2252035c3b301d5015632f805480af00ec2da4055807601ac470805500ae036432085ed0bd617441228c951956336c6728bff22c6104460c8cb90992058c10f88d701ae1402035c0d90bd617bc2538b9e80af036401d85b50ace015c2f5810280af00ec2da85ed00d603a40a0819b03ca071402b8cdf174a325c6668c6f043a))) (q (q (ReplayFast.packedGroup 6 0x27a0a8c00112d902260008088829f000428940278002009a0a5c001139905260008756828f00043fb41458002098a0a1c0011331050600088d6827300045144137800230ea099c001124d04b6000830682530004592411b800221aa08bc00111bd042e0008b2e81f7000453b40f780022aea07ac0011535039600089d481b7000450940bf800227ea05dc001146502d60008b06812f0004566409180022d7a047c0011689020600089ee80fb0004559407580022782039c00112f501760008a1c80af00044db404d80022632024c0011355011e2b580ea805300044e8402186c2023a00ac4350079003e01f870101c9003600180fa80030034007804d000206744e989550b3e0ab480287730bf201d44b5400f804200040758499001e143402480b5002a01d45f68779031a01cc4dc87591dc2273c43485c51d6900860d8800e801b0174023800f010200f400689b90003003c02380290042003c0148047000200f426d8b0b173a159c24c805680bb011c000800e8053003c014872f0ee23fdc023800510c600f2014c0150051015e286880f01d5003e0078460808f003c023897704ba272c2f9905111ed011e02b8047009201d43b9909100ba25f402b8047009201d43b9909100fa063413b80fd06e21c143c9803c80fb011c02b86c880bb44bc0c6805c808f127402380b50be601c43714057893a000c0238057002a280c0c687e10b59015e30b8773212204e4897404791a225c2014c0290091008e382803c801f003c03a87730ee21c747fb805701d6011c0118005007a247443189ac8047011c7d38022808f01f40238097001e01d43b99091157245f4080892e80fb003c03a82a90ee5011e00780750ee61c7402b80eb1d6202442698635012e42443be80150046147c05f80bb1d8e05bc023807d01fa45f45624047956211e4023898080fb025c05f80bb02de015c07584870122003c03a877321220054011870506a624dc03e917d0f0a03d454c40bf812e307205dc097001e01d43b980bb0e86167456540bb801e01d43b98301012e274a048c09700ae03ac00780750ee642443b8803d050a02ec89780bf0122148449e40bf8176003c03a8773212245f40808097060224ba05dc097050a25e42ce80bf001d025e06d80f70c1e036c1578057001e005428f82cd0176040c07585b3012d040e2d2839681b7015c011851f0c1e094405dccf30b69015e001800f00ea1dc47fb802300ae03dc06d8387007a218c05d40f7801e008c07b876705a61a1417082e9067a243a07bc10d0c1e0abc08d40578006003c03a877321221de400a802300ae40ac2148579144a42f40b3917d07060bfc4bc40578006183c0078015055e15240b4810d0b3a42f470d4023804603dc02b800f00ea1dcc848810308f644bc6ea89ed15da1a4a081c057001e01d43b9909101b6250403e917c81ef003c03a87730e92005428f811700b217cc007801504f9031e263803c80c7018c01e40918bee293a02bc00f00ea1dcc84880c7225e024400180eb0712003c03a84990efa1bd43bd8741004611e418a84fb10420c6402b82e705ca104421382ca818f003c03a8023018e1dec3a089f117e227a2048c00f0046031c2588091001e01d42b48772818f001406380f7007a000c480800f00ea042c48381031209042e03a87730202375407a8983020627f207ac0750efa1bd43b9869b002a03d2081c7711fee1e7a063c005001e01d43b985a1018d03de00780750ee6005400287eb007a003c03a877d0dea1dcc38e90910d36005450682bf0f5a260413b80f599ce19bc18c40f1845619da048c981002a285415a809081df173407540df81be141c29940e998e241aa06fc1f502ae1a74350905f0de609dc197831881bb3e547c784b51d75036669c84b51b2d03361d083d901d5032e0c88236807700ec09440c1807603d205cc03b0309029601d87fe813700ec2604095807602e2042c03b035d020e01d890280f300ec077406d80760822023c03b206900e601d8c32806f00ec06f40258076191a004c03b0bd1000e4458085000600dc00781b30012384401e836509aa042c30a80250ee500de47e8009007a1d2c1f086ff136d009632783ff07c212e428e85c720a224b2006c66720da0a32004c3650e0a001401b824880070d9426a8039203e149c09380250916052c1ed8567035a128423b809b07fe00340238003033e03f4064806d055e05a477b824909de3c0446b8501001205ca036c03b0f0a3354794806c808f00e4293812706ca1354012848b035a128404d802b1eb2177c3a981990056049c157816923721e42012c02506ca13541ff82cd0b4a2222012c03b0072149c04c809b09aa0d9480f83ff0c6a1c1421a885506b60fac4398031004a1d4c157809500f100e61b280390e0a149c0648248807300e40c3874a80730d9426a852707fe049c01c814f07b500e601d84d506ca011c23184390a4e049c0418039203e0ffc1f780a50c6603042ab826f051646e427640c1807613541b2804708ca0f342b380cd08c610e423b8527024e020c01c806f0c6600f41ce81ab0b662fe40cd90a509de030400c8f3906fa0c9c06540c18336049c6bc80ca808f149c064812706ca135480f83ff07de011c06083d9086e13bc1ed856708ee42c40668083007a0e7413f8f59056206ac065c0cb0eae) (ReplayFast.packedGroup 6 0x37042c28f14801f001409b801f000613540268001001e054407a80f70312078454585fd0f5636ec39e873f0e8a167417790910e121cac37a8029171611d4238884106321694398827304e20e441a98101023e03aa007c005026e007c0018001001e0ba417c82f70236260c03380290b4e0122033c5fd04ba14142ce815b0ab631f480181d5039e063c0c980ff08660bea007c005026e000400f80670bfa2d5c4c1800f00f9019e00f8067026a415c370879d0c761b3c2ce84d7004a00a2039c137003e1354000801f002a001462a808880af02ec0c88000809b013400f80030c5604a42d28144809b015c026801f00060004100805d0316052c2d2813902921d9202bc04d003e000c0d581d700021f1407280570b420a7a026c051003e000c040804d01ee062c03a814a809b02040728051026e0004045804d08f201cc31d408b800a007c001814b031603cc4c1404d800a0132040c00500a2051a03ac051012e03dc000807500e63e1203ac01f000a03d409b800100ea009403ec159005101d604b80f70bfa000426b866500e716740bf4067803e005426a80630306135c0c086650b3a00a2007c5af00910016002801f001e019c7f18aed000216840564067803e003c00280bb00ba019c14087a108d606345e8815f00e9019e00f800f000a2bb404080670b4a04e2033c01f001e05242ad404989e600960c08030800b001401283ed00910096012801f00ce1aea024c01f004a0124071406f831606f2024c01f004a012429c857f0956204a024c025027e007a018c015018d009600f8441004a05841c84025804a007c007820c804b009400f800f0006052c0008503029214b43a886d5033616140a58c591e7e062c5d680fa804b007c007819b0292052c0008503006201bc01285850722076c79f81070316017408085a115b900c600f800f027205240a58093000200941c880270dd50096001801f8092015c21680e50c56007c159813316fd0076130801c804304ec0a9401f8042007c106402180a201cc002801f0002167401486390b4a052c01280910042023a012c02502ae260a012c01f000218e4024802184ba10b42e49026803f0084012807d00620094010807d003e3c64353814b031a1644102812d039a07ea03ec0f70216024453c8982803f007c018c07d011e13fc4c0401f8212308400f871d012e1cf40f04021804a0084014859f000a020402e80db029e007a012c0210052167c02880db00ba044405d40218362128c53e8179011600840818025037e169453e814b0286062c0be810900de0eec07d40258a1a06042cd81d901522f6c3198025058a08241ba8030837f078c0618fd2811701240bc81b114fa14340df80f70116168c0c083531ef615020dfc133003e01ca0bec63900ba260c08480de82f32f6c0288073009205e404580a882f3143474e902701161b2c0c091590b3606fc0e984e7026a00c60be818302f200c210ac13509ae018a095cd571cfa04ac715421383361a040258f2e83d7070c43c8e48813f027c60c841281bb07ac06e81b90ed9049e034861f024e38ec6678be3216a0cd400b85ff0825029e0538f0e813b02746a681c91a9108460f5876d03863e7c75e84b51f31044e2108112841f06040c1420d800216843e24209815206041ff42058212023a101ced51fbe12d47ec41ff9b5212d46d8416b832e36120a9c4db02d60ae42dd815283f7042403e417f8b4a00a2065c10501950086855802082fb05f40bf818283d707ac7d140ed81da1eea0fcc669172e00b400d853e83e707cc72941f79a16071472441f583ba06e472486ed1a1507ce0f98e47215a39240eb8e4c83e7069c72641ef9e56355c0e18f2e83db36e44538d4083d73ea425a8ec083d31adc0eb86e4818f05d406341e7802a05d422f41e389b6136404841e189be062427d40eb878e03aa0efc37f01d507761cf80ea83af0ea407541d5884e03aa0e7c42501d507261d380ea838b0e9407541c3875603aa0dcc3b701d506ce1e180ea835f0ec407541ad877e03aa0d5c3ad01d5069e1da80ea83430e8c075419f877a03aa0cec49501d506661dc80ea832f0f040754195891203aa0c5c38501d5062624080ea830f12bc852403d899200f20c2c4cb0079060e266803c83030fc401e417f87e600f20bec43b007905e621e803c82eb134401e41738c6a00f20b7c0190495033e067827a82db043441340418d6a01020b5c4bb0e6a1ccc370879b0b79022604080bb011202fc23c879d118201720b3c0eb02d23d3c33f4165821a05a466b8e2482c73be430f8f1082ab079c07540ad829202b20a0c1d7129104c60e88404813f066c075880b07a61e440258294813304340388e4680a33e9c04f8005801e0014075805100020b7408384ad14fa0f2437480250266043402481f906aa063416b8e5a801f1e1400284ef02820b7460682dd00a21bf400786f0800b001401480991902091a056c55b00e50266002802900a2093c04c813102a90016028800105ba09442da8567000a093c0b280ac800b05ac20e842302c60014246416384a2059c1708051000216d42b3842902c6052c3cc809302821b3c072413186d204c20b5c1630b0e3ef40b3c167070505960df82f282c715e48154161800601220adc24301d5055e1748449020d054e3ca86ce800300044e4409f8002)) (q (ReplayFast.packedGroup 6 0x2b8c0004035800201dc4e58107000e00044c78035135a041402580a902d2043459184911c36389430f8c068097001c0008035135a041408681690922386c7128bc90c3e33647148525167100d600189b9032a135408080350da609dc8be8dbf008625f201dc4d5215a100201ac6a10e82068c27d87190429008e7a78ccf004500264d08009006a001c4c0886f12b900d60048a6f1342154449440098002001c4c089ad0c5601dc4d289a100e2041c03f897104ca00d42428119062e002201ac9a500ae38b45d14011800201dc4d240098b3a26a2003c001000e01dc08382a3001200d44d2801112c500d60048071009600d402c401197de02a40084035820e0024038803b023a00d202cc001001201dc4d68e2d00ae18ac5d1404b8002001c02580688023000403480070c3e004201dc0010b8617047798068806b000400382a30012050412d893e800f002403880590012043401b81070076017c033803500c6001c8158e5300da151c7248223084200b4032919f1c5607e40bd8e0280db15444b240638002160c02fc00100760164004810d006e01a423b805f03e6342c0318e4903ee062c0e0403b8002002408680371bda01b402f8d0b1c9a018c01d406d86520002033c0370375018e0518e470372393202cc00900b2268202fcf4f00f642d47238e4d0166006c0ee83951c91016601b89b30002041c004816d00b2017c160894880bf000408e8077136101660008107001201c4086803700ee01647268949136207d40654059800201dc004810d00e20b7468780a104a20cb465d8d0b047240cc0788e4d116a06e404c4057928e16844d240518bf617f44d9403b9a16070c7244011802201b42da4011801218dc0b9810d00221a2c34a813b121d0046000863d00d200441e882568023000431f86371bda00ec004810d002100ee0a6807b1c76294a008c00900e21a52004c00100d2128400482a300221a94819832705221c3a008c001002200ec03484a100123d3c30f8123010d012e30f902a8023000403484a1007642b40048f4f0c3e014400883250e1d004600080090fea01a2004c00100d200ec22b84a1006e42b4004803f009631141fc8bc716c20044108803080970004034803b08ae0b7402b8b988013012c0044057800200ec03484a11e9e00ca025c00100d200ec22b88c505ba01dc128888d01ae05ba01bcdcb000100260048001007601a42508f4f1b9642b417a8001007601a42508f4f1b9642b436d8077033600cc22b845b08a20c4430c809f010a457c32c8035042600dc0628107025639b40f5826900b2105c2708cf5043a07c415e4009800201a4250803b1e9e37b42bb80a3001201dc0cd804b03dd00260008ded0aee00ec05180690c1212847a7803308ae116c2288077013e207405c8009012a157a004c0010cb2066c30480330012020c07c91b900ae018a01dc00100d2128401d81270002017c011803b0aee01a430f84a1018601543858397005a1eec06e405f800201a4250803b0aee1c0c1cb861f00a900ee0008069094205dc0008069094200ec30e805e80af04ac73684db00b100ee00080690942188c02b83270c8a37b416c803b02aa1c2c20f80310022013202bc00100d2128402b8c0c8077015c01d815480c3067c0d08da080bb3f440e28db280af1a1c35881a70dc901460f48686809b0134028805700ba067c0ff8d3c80bb3efc25a8eca80af06cc0d380d880a301440d981a71b3901466d8819f1f8901360f68cef0372080a024c10502e2039a014c5231155009e03c8ea4804b136c49940218aee000200fc0010aee0e62009c713000100362c18000800b01dc000c0050002003400f400580020014009801f000602fc4c18fe3004202d40a584e50186062c03080250051004e00980218002007c1b8820902ea05cc00281b501a9004e0098001003e000c26a80051fc6030c0f18455028a0dba009c001003e004c00180210b3e00a47f180c303c6009c012c001003e0014001815d0aaa0abc7cf4021803e01742fe84e50002000c7f1814b03c2062439f872b00dd004e0098001003e0dc431781b503c613d40c68ba301fa1d0c409873d08ee13ea009c013012e02440f184310cc1004e00980f70bfa139423940138c5e034a007c70b00610006009801f001e078c3178003009a00040108025017606240f08de30ce9009600f800f03c618bc001804d000216843af905f0e9e1ca40c8820104be09c40cc8840804301742d082010f5606b483d401380a2004c010802501220ba407b402580a2007c00781e3000601342188025012e062407440258bfa062410381e08043007c00781e3000601340028983016a1e0407a84310bfa082c2384013800a01440078013130602d436c80f48027014400f800f03c6000c0128013004203da012c097027602ba009c5fd01dd003e009801f001e3e9c26a8139030212dc0124013803e003c7d38015000613540008049012202ec02b818918aa14c4094873f00260092024c01f001e3e9c00a800309aa0004315804918aa0172024c1890231003e09b801f002a001426a8001001e02d404b80490cd602bc2ce8135041e00a2024c01f001e02440018189000a025c08b80b500e6079409b800105ce0b9402480290b3a1eac07087cf09ba07541654049800a007c00184d5009a1694024839108aa) (ReplayFast.packedGroup 6 0x480050016000c01a862b0002001c03985a5016a11dc00980110b3a2e32005c009006a18ac000800700e602d423b805f020e33640828029001500060028009000e01cc0018001001a24ec20c8b548003001c083800500023a4c4d840018012001405a847700260002003c007006a041c4d98e93001d004e26f84fb06ee1cea004c005001100060008b2a80230004596400d80022692004c001021a00340048109000e000c00880bb00be00ac7148c07002620b449d819f0091004e0848e29180e178441680a9033e2b44682401188ee06740098938801b00040068009008a004423b802b00be000400380090f72043437d80291c510046000800700121ee4086805f16ee3892006c0010012004c23b802100be0114006810900520342006c109001700040868e28800701f4003806f000200842d28083011611dc03c80750b3a04240014007802e002c2a28011006a001403e801912c60214083800d020a005416d8265000e05c434686ef025e382418a4019800a01f479887952122418a00bc0010016001400b894c80230004008800b8016003a006c47701220672005c107020a006401380350066006c0488477000600a40008107020a02fc00685b5012211dc01a85fb0a0615140b880030eaa1e542a6854f005e19341bd805b081e138400e83530a52002c61890491c6d007611282e1034a05c434681051156217c0d4825922d20a8417581152075006e08285fb0a06011c022819d1d061c8438d874d0eb23fdc297854d0a9e064c0ef885f003a193200ac07d00fe25da007c0010011000e65b85c10b86326a000c00f0006169400084d5059a04c2007c00f002a006c00084d500862edc7b78c44801f006c00180830116003c22d80c90e06116400085a503a2101a007c00300d2333c00180690036020c045870308b6002c38580ab009a003a001c00300460e6400f805f004a00b478781ab03423c6c6e68f08805b017c0d381d71e9e3c1a012c05f00363c7c78a81c903ba3c8c6e68f0c8047000c00f80b300f5007e0018c5900be006c0434015803e005400d85d90186022c22780810872025c005870b0f7600fa00fc01b0bb2022c0408176803700b404c805f003600ac063401b803600ac00f401b80560232000c0030001003e385800f0061000602f80010056006c0618023006e136426d802516b62af201bcf1d1e4a069c78540238002115c7a7805f0056021c210833080370004015801b00621c2c011805f010d006e000802b016e13ca007c41f09e500060008053020d000600c808500be13540e3808b006a00dc00a81e708ba03f40078001003500de06184db1e4100ce13c8018805f01443254007869a001a016c089000d00ae0368006804f021400c400b87b6002a00fc00100c100660328006802f005c038810d00be2f2406f4017820e001c02f810d00e201e40f284911c4a01b400b80630b2206343e6809e802f01e424884a51c49002e00380cd00da002a003c03700760214050803b002e007c252808500660064003802b005e099c1cb8fcf00aa114405c4019803e1294019803b002e00f428f8085017a20741cc80190b52030200cc01f0a3e0154405804a800f06dc00c8017237200b41cb800700a9006601d80850071005e01d808500f642d40588019002e06dc8dc80271f9d00ce01d85df0c7a00cc0678041015900f6002803b010a028401a801f094a00ec042804f0186421c0b9801502ea02e45138093007a0b2460c80a4809f271409e8f0120660e647cf818b136100ee8af803a807f01340c2403b803e00ec040805f009e00fc66790b50046005c3dd8412809f00dc00f803b0102013c381845b072e0152027c05f00971e44083403b821a017c0388e1a803f012c02c803b0026023c02b81c9003e04940518b6109ee3e7a00fc1c900d6023c7c6804f003d01660098059011d00ee009804b011e155402b8f9d007607747c988811dfd016602b803b80b200ec051816b1f39016602c806b032e360a02ccf930372362a027c1c908423e3201dc1c90386362a01cc29d004f0a5c13280768003159c04e81970386000200dc01b0026015c02c80bf00ca019c66786e5003601b422d8453007600e422c802702260cc201cc70b007202ac01880ed009900ee02e804e804f0a0c04d401b80b2019c00d8027199e0314066402780ce015c02c80af0036022c66786e5004e00ec606880d00c335340538f1a8037015c033805900da01845d88397181e333c016801b06960cfc1a48065021e025401881870099018602b8ccf00da01748ff804e80bb018402e404f9b323f1c0d78fb8804f013c29a8026818f004c01d40c5807604841cb40bf821a019a000c1630001001e0038166813b027400040bb800e059205ac1fd000102be0038838815b381400040a19062000204fc007039502662718000812f2294000409594da0002049c007211102468338000811f189c000408b8c420002044c61b0001021630480008107181c00040818942000203ec007130d01e6003898080ef001c1854075800e262a039c57b000101be003898880db187c00040598002019c02c860909c60432034c84d0001019e00381691c4500a6292802880cb001c1524063800e260a02fc00702d1016600382a500ad00f601e8a190305015e00381691df9003e355800e8097))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28803 : (runProg 6 (evenMask 217) (s28803,get4 s28803 0) p28803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h20 h26 h28 h30 h48 h64 h76 h78 h79 h84 h90 h102 h104 h107 h112 h119 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s28803 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4174 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1104,(R Z5249 u107 107),Z1104,Z1104⟩,⟨(R (R u102 Z1972 102) u104 104),Z6220,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u57 Z3032 57),Z7041,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),Z5497,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2247 48),(R Z6476 u104 104),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3390,Z7221,Z3390,Z3390⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4772 u76 76),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1581,(R Z5646 u127 127),Z1581,Z1581⟩,⟨Z2507,Z6731,Z2507,Z2507⟩,⟨Z3645,(R (R Z7450 u16 16) u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5117 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1770,Z5968,Z1770,Z1770⟩,⟨Z2706,(R Z6839 u28 28),Z2706,Z2706⟩,⟨Z3868,Z7727,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4249 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1141 7),Z5286,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z6300 u16 16),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R Z3118 u128 128),(R Z7076 u16 16),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4591 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1393,(R Z5523 u107 107),Z1393,Z1393⟩,⟨Z2282,(R Z6542 u28 28),Z2282,Z2282⟩,⟨Z3456,Z7287,Z3456,Z3456⟩⟩,⟨⟨Z515,(R Z4862 u76 76),Z515,Z515⟩,⟨Z1638,(R Z5697 u127 127),Z1638,Z1638⟩,⟨Z2567,Z6755,Z2567,Z2567⟩,⟨Z3712,(R Z7483 u16 16),Z3712,Z3712⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5148 u20 20) u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1820,Z6015,Z1820,Z1820⟩,⟨(R u62 Z2790 62),(R Z6864 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3959,(R Z7752 u28 28),Z3959,Z3959⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4374,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5426,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2136,(R Z6344 u16 16),Z2136,Z2136⟩,⟨(R u126 Z3205 126),(R Z7118 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z334,Z4636,Z334,Z334⟩,⟨Z1478,Z5562,Z1478,Z1478⟩,⟨Z2332,(R Z6612 u104 104),Z2332,Z2332⟩,⟨Z3545,(R (R Z7357 u28 28) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z625,(R (R Z5059 u20 20) u84 84),Z625,Z625⟩,⟨(R u65 Z1692 65),Z5784,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u118 118),Z6777,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3762,(R Z7557 u104 104),Z3762,Z3762⟩⟩,⟨⟨Z1032,(R (R Z5170 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1836,(R Z6082 u104 104),Z1836,Z1836⟩,⟨(R u57 Z2943 57),Z6895,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7806,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4431,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5450,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2186,(R Z6412 u28 28),Z2186,Z2186⟩,⟨Z3333,Z7155,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z398 1),(R Z4730 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z5611,Z1553,Z1553⟩,⟨(R u48 Z2411 48),(R Z6680 u104 104),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3596,(R Z7405 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5094 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1744 102),Z5826,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u119 Z2658 119),(R Z6801 u104 104),(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3823,Z7627,Z3823,Z3823⟩⟩,⟨⟨Z1074,Z5220,Z1074,Z1074⟩,⟨Z1871,(R Z6150 u104 104),Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z6965,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4124 u20 20) u84 84),Z7849,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4184 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,Z5256,Z1114,Z1114⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6240,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z3048 121),(R Z7048 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4567,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1374,(R Z5505 u127 127),Z1374,Z1374⟩,⟨Z2251,Z6500,Z2251,Z2251⟩,⟨Z3428,Z7242,Z3428,Z3428⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z4804 u76 76) u107 107),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5663 u107 107),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u57 Z2518 57),Z6736,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3654,(R (R Z7463 u16 16) u104 104),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5122 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,Z5978,Z1787,Z1787⟩,⟨Z2729,(R (R Z6843 u28 28) u104 104),Z2729,Z2729⟩,⟨Z3876,(R Z7738 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4332,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1161 71),Z5301,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z6310 u16 16) u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3124,(R Z7080 u16 16),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z315 7),(R Z4602 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5531 u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6552 u28 28) u104 104),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3501,(R Z7300 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R (R Z4867 u76 76) u127 127),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1646,(R Z5753 u107 107),Z1646,Z1646⟩,⟨Z2579,Z6760,Z2579,Z2579⟩,⟨Z3718,Z7506,Z3718,Z3718⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5153 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1824,Z6024,Z1824,Z1824⟩,⟨(R u120 (R u119 Z2855 119) 120),(R Z6869 u104 104),(R u120 (R u119 Z2855 119) 120),(R u120 (R u119 Z2855 119) 120)⟩,⟨(R Z3983 u76 76),(R (R Z7760 u28 28) u104 104),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4387 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1210,Z5433,Z1210,Z1210⟩,⟨(R Z2160 u58 58),Z6360,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3230,(R Z7130 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z340 7),(R Z4647 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1485,Z5582,Z1485,Z1485⟩,⟨Z2344,(R Z6636 u104 104),Z2344,Z2344⟩,⟨Z3551,Z7367,Z3551,Z3551⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1700 65),(R Z5791 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2629,(R Z6786 u16 16),Z2629,Z2629⟩,⟨Z3776,(R Z7588 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z1047,(R (R Z5181 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1846,(R Z6111 u16 16),Z1846,Z1846⟩,⟨(R (R u57 Z2948 57) u58 58),Z6924,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R Z4020 u76 76),Z7813,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4447,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1277 121),Z5467,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z6428,Z2198,Z2198⟩,⟨Z3353,(R Z7165 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1557,(R Z5617 u107 107),Z1557,Z1557⟩,⟨Z2417,Z6704,Z2417,Z2417⟩,⟨Z3611,(R (R Z7413 u16 16) u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u78 78) u79 79) u112 112),(R (R Z5100 u20 20) u84 84),(R (R (R (R Z807 u76 76) u78 78) u79 79) u112 112),(R (R (R (R Z807 u76 76) u78 78) u79 79) u112 112)⟩,⟨(R u102 Z1751 102),(R Z5837 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2668,(R Z6808 u28 28),Z2668,Z2668⟩,⟨Z3837,Z7661,Z3837,Z3837⟩⟩,⟨⟨Z1079,(R Z5226 u107 107),Z1079,Z1079⟩,⟨Z1897,Z6158,Z1897,Z1897⟩,⟨(R u121 Z2964 121),(R Z6982 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4214,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1125 u118 118),Z5273,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1986 7),(R Z6256 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7055,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z247,Z4575,Z247,Z247⟩,⟨Z1381,(R Z5512 u107 107),Z1381,Z1381⟩,⟨(R u48 Z2255 48),(R Z6514 u104 104),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3439,(R Z7254 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4818 u76 76),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1606,(R Z5672 u107 107),Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6741,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,(R Z7470 u16 16),Z3668,Z3668⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5128 u20 20) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1794,Z5988,Z1794,Z1794⟩,⟨Z2744,Z6850,Z2744,Z2744⟩,⟨Z3880,(R (R Z7743 u28 28) u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4340,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1169 71),(R Z5309 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z6326 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7090 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4615 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1447,Z5547,Z1447,Z1447⟩,⟨Z2306,(R Z6562 u28 28),Z2306,Z2306⟩,⟨Z3519,Z7326,Z3519,Z3519⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4874 u76 76) u107 107),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1656 u128 128),(R (R Z5760 u107 107) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2585 u58 58),Z6766,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3737,Z7533,Z3737,Z3737⟩⟩,⟨⟨Z958,(R (R (R Z5159 u20 20) u84 84) u107 107),Z958,Z958⟩,⟨Z1828,(R Z6044 u16 16),Z1828,Z1828⟩,⟨(R (R u119 Z2877 119) u127 127),(R Z6875 u104 104),(R (R u119 Z2877 119) u127 127),(R (R u119 Z2877 119) u127 127)⟩,⟨(R Z3996 u76 76),Z7770,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4407,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1223 120),Z5438,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2164,Z6380,Z2164,Z2164⟩,⟨Z3317,(R Z7134 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z362 71),(R Z4691 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1496,(R Z5589 u107 107),Z1496,Z1496⟩,⟨(R u126 Z2380 126),Z6646,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3568,(R Z7383 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R Z5069 u20 20) u84 84),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1706,(R Z5802 u107 107),Z1706,Z1706⟩,⟨(R u119 Z2640 119),(R Z6790 u16 16),(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3783,(R (R Z7592 u28 28) u104 104),Z3783,Z3783⟩⟩,⟨⟨Z1054,(R (R Z5188 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1859,Z6118,Z1859,Z1859⟩,⟨(R u121 Z2952 121),(R Z6934 u16 16),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4032 u76 76),(R Z7825 u104 104),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨Z180,(R Z4466 u127 127),Z180,Z180⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5473 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,Z6440,Z2210,Z2210⟩,⟨Z3375,Z7182,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1564,(R (R Z5624 u107 107) u127 127),Z1564,Z1564⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z6716 u16 16),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3616,(R (R Z7434 u16 16) u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5105 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1755 102),Z5864,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 Z2693 120),Z6820,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3858,Z7675,Z3858,Z3858⟩⟩,⟨⟨Z1088,(R Z5234 u127 127),Z1088,Z1088⟩,⟨(R u102 Z1905 102),Z6188,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3018,Z7003,Z3018,Z3018⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4229,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z5279 u107 107),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6272,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3105,(R Z7070 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u102 Z289 102),Z4584,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1389,Z5517,Z1389,Z1389⟩,⟨(R u48 Z2259 48),Z6524,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3451,Z7276,Z3451,Z3451⟩⟩,⟨⟨Z499,(R (R Z4840 u76 76) u107 107),Z499,Z499⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5679 u107 107) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6746,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3696,(R Z7476 u16 16),Z3696,Z3696⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5133 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),Z6004,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u119 Z2761 119),(R Z6858 u104 104),(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨Z3884,(R Z7748 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4364,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5421,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u121 Z2119 121),(R Z6334 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),Z7101,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4620 u107 107) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1470 u30 30),(R Z5555 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2316 u46 46),Z6586,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3527,Z7347,Z3527,Z3527⟩⟩,⟨⟨(R u14 Z603 14),(R Z4889 u76 76),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u1 Z1663 1),Z5766,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6771,Z2602,Z2602⟩,⟨Z3756,Z7546,Z3756,Z3756⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1832,Z6066,Z1832,Z1832⟩,⟨(R u57 Z2939 57),Z6881,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4004 u76 76),(R Z7798 u104 104),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4419 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1235,(R Z5445 u107 107),Z1235,Z1235⟩,⟨Z2175,Z6392,Z2175,Z2175⟩,⟨Z3322,Z7145,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z368 71),(R Z4717 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1530 126),Z5596,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u48 Z2402 48),Z6668,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3589,(R Z7400 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5089 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u38 38),(R (R Z5810 u107 107) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u119 Z2651 119),Z6797,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3789,Z7599,Z3789,Z3789⟩⟩,⟨⟨Z1067,(R Z5213 u107 107),Z1067,Z1067⟩,⟨(R Z1866 u104 104),(R Z6132 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2956 121),(R Z6942 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4043 u76 76),(R Z7835 u104 104),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4498,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1341,(R (R Z5480 u107 107) u127 127),Z1341,Z1341⟩,⟨(R u48 Z2243 48),Z6464,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3384,(R Z7198 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1569,Z5638,Z1569,Z1569⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6725,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3627,(R (R Z7446 u16 16) u28 28),Z3627,Z3627⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5111 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1762,Z5956,Z1762,Z1762⟩,⟨(R u120 Z2698 120),Z6833,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3862,Z7699,Z3862,Z3862⟩⟩,⟨⟨(R Z1097 u30 30),Z5243,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z1957 102),Z6208,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3022 57),(R Z7027 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4176 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1105,Z5250,Z1105,Z1105⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6224,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z3033 57),(R Z7043 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4556 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1369,(R Z5498 u127 127),Z1369,Z1369⟩,⟨(R u48 Z2248 48),Z6484,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3422,(R Z7228 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z453 14),(R Z4774 u76 76),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1584,Z5648,Z1584,Z1584⟩,⟨(R u57 Z2509 57),Z6732,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,(R (R Z7451 u16 16) u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,(R Z5972 u16 16),Z1771,Z1771⟩,⟨(R u120 Z2709 120),(R Z6840 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3873,(R Z7734 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4315,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1143 7),Z5288,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6302 u16 16),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R Z3119 u128 128),(R (R Z7077 u16 16) u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4592 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1427,Z5524,Z1427,Z1427⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6544 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3458,(R Z7293 u16 16),Z3458,Z3458⟩⟩,⟨⟨Z519,(R Z4863 u76 76),Z519,Z519⟩,⟨Z1640,Z5703,Z1640,Z1640⟩,⟨Z2572,Z6756,Z2572,Z2572⟩,⟨Z3713,(R Z7484 u16 16),Z3713,Z3713⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5149 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,Z6016,Z1821,Z1821⟩,⟨(R (R Z2795 u38 38) u56 56),Z6865,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z7754 u28 28) u104 104),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4383,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1206 u56 56),Z5429,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2151,Z6350,Z2151,Z2151⟩,⟨(R u126 Z3206 126),(R Z7123 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4643,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1479,(R Z5565 u127 127),Z1479,Z1479⟩,⟨Z2334,Z6620,Z2334,Z2334⟩,⟨Z3546,(R Z7358 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z644,(R (R Z5060 u20 20) u84 84),Z644,Z644⟩,⟨(R u65 Z1694 65),(R Z5785 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u118 118),(R Z6779 u16 16),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3763,Z7561,Z3763,Z3763⟩⟩,⟨⟨Z1038,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1038,Z1038⟩,⟨Z1837,(R Z6084 u104 104),Z1837,Z1837⟩,⟨(R u57 Z2944 57),(R Z6896 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z4015 u76 76) u107 107),(R Z7808 u104 104),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1248 57),Z5452,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z6416,Z2187,Z2187⟩,⟨Z3337,(R Z7158 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z401 1),(R Z4731 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1554,Z5613,Z1554,Z1554⟩,⟨Z2412,(R Z6684 u104 104),Z2412,Z2412⟩,⟨Z3608,(R (R Z7406 u16 16) u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5096 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R Z5827 u127 127),Z1746,Z1746⟩,⟨Z2659,Z6802,Z2659,Z2659⟩,⟨Z3830,Z7637,Z3830,Z3830⟩⟩,⟨⟨Z1075,(R Z5221 u127 127),Z1075,Z1075⟩,⟨Z1885,(R Z6151 u104 104),Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z6972 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4130 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4186 u20 20) u84 84) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1116,(R Z5257 u127 127),Z1116,Z1116⟩,⟨Z1977,Z6244,Z1977,Z1977⟩,⟨(R u121 Z3059 121),Z7049,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4568,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1375,(R Z5508 u127 127),Z1375,Z1375⟩,⟨Z2252,Z6506,Z2252,Z2252⟩,⟨Z3430,(R Z7250 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4805 u76 76),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1603 u79 79) u127 127),Z5668,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6738 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R Z7465 u16 16),Z3663,Z3663⟩⟩,⟨⟨Z859,(R (R Z5123 u20 20) u84 84),Z859,Z859⟩,⟨Z1788,Z5980,Z1788,Z1788⟩,⟨Z2738,(R Z6844 u28 28),Z2738,Z2738⟩,⟨Z3877,(R Z7739 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4334 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1163 71),(R Z5302 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R (R Z6312 u16 16) u28 28),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7085 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4606 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5542 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6554 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3503,(R Z7301 u16 16),Z3503,Z3503⟩⟩,⟨⟨Z548,(R (R Z4868 u76 76) u107 107),Z548,Z548⟩,⟨Z1649,(R Z5755 u107 107),Z1649,Z1649⟩,⟨(R Z2581 u58 58),Z6761,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3719,(R Z7524 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5155 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,Z6030,Z1825,Z1825⟩,⟨(R u120 (R u119 Z2857 119) 120),Z6871,(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,⟨(R Z3984 u76 76),(R (R Z7761 u28 28) u104 104),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4391,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1212 120),(R Z5434 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6368,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z7131 u28 28),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4648 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1487,(R Z5583 u127 127),Z1487,Z1487⟩,⟨Z2345,Z6639,Z2345,Z2345⟩,⟨Z3563,(R Z7372 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5065 u20 20) u84 84),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1701 65),(R Z5792 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,(R Z6787 u16 16),Z2633,Z2633⟩,⟨Z3778,(R Z7589 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z1049,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1049,Z1049⟩,⟨Z1847,(R Z6112 u16 16),Z1847,Z1847⟩,⟨(R u121 Z2949 121),Z6925,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4027 u76 76),Z7815,(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨Z163,Z4461,Z163,Z163⟩,⟨(R u121 Z1279 121),Z5468,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,(R Z6430 u104 104),Z2204,Z2204⟩,⟨Z3357,Z7167,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,(R Z5620 u107 107),Z1560,Z1560⟩,⟨Z2427,Z6713,Z2427,Z2427⟩,⟨Z3613,(R Z7417 u16 16),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u112 112),(R (R (R Z5101 u20 20) u84 84) u127 127),(R (R (R Z808 u78 78) u79 79) u112 112),(R (R (R Z808 u78 78) u79 79) u112 112)⟩,⟨Z1752,Z5858,Z1752,Z1752⟩,⟨Z2669,Z6809,Z2669,Z2669⟩,⟨Z3840,Z7667,Z3840,Z3840⟩⟩,⟨⟨Z1080,Z5227,Z1080,Z1080⟩,⟨(R u102 Z1899 102),Z6172,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6986,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4216,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1126 u118 118),Z5275,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1990 7),Z6260,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7062,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z261 14),Z4576,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1384,Z5513,Z1384,Z1384⟩,⟨Z2256,(R Z6516 u104 104),Z2256,Z2256⟩,⟨Z3443,Z7259,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4822 u76 76),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5674 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6742,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3670,(R Z7471 u16 16),Z3670,Z3670⟩⟩,⟨⟨(R u26 Z884 26),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1813 u107 107),(R Z5992 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2745 u55 55),Z6853,(R Z2745 u55 55),(R Z2745 u55 55)⟩,⟨Z3881,(R Z7744 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,Z4348,Z35,Z35⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5312 u127 127),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u57 Z2097 57),(R Z6328 u16 16),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7091,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4616 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1458,Z5549,Z1458,Z1458⟩,⟨Z2308,Z6576,Z2308,Z2308⟩,⟨Z3521,(R Z7333 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4875 u76 76) u107 107) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1657 u128 128),Z5762,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2586 u58 58),Z6767,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3739,Z7539,Z3739,Z3739⟩⟩,⟨⟨Z961,(R (R (R Z5160 u20 20) u84 84) u107 107),Z961,Z961⟩,⟨Z1829,Z6050,Z1829,Z1829⟩,⟨(R u120 (R u119 Z2911 119) 120),(R Z6876 u104 104),(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩,⟨(R Z3999 u76 76),Z7776,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4415,Z88,Z88⟩,⟨(R u120 Z1224 120),Z5439,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2166,(R Z6382 u104 104),Z2166,Z2166⟩,⟨Z3318,(R Z7135 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z363 71),(R Z4692 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1497,Z5590,Z1497,Z1497⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6654 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3569,Z7385,Z3569,Z3569⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R Z5071 u20 20) u84 84),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1712,(R Z5805 u107 107),Z1712,Z1712⟩,⟨(R u119 Z2644 119),(R Z6791 u16 16),(R u119 Z2644 119),(R u119 Z2644 119)⟩,⟨Z3784,(R Z7593 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z1056,(R (R (R Z5189 u20 20) u84 84) u127 127),Z1056,Z1056⟩,⟨Z1860,Z6124,Z1860,Z1860⟩,⟨(R u121 Z2953 121),(R (R Z6936 u16 16) u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4035 u76 76),Z7827,(R Z4035 u76 76),(R Z4035 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4474,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5475 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2212,Z6452,Z2212,Z2212⟩,⟨Z3378,Z7185,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1565,Z5626,Z1565,Z1565⟩,⟨(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127),Z6720,(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127)⟩,⟨Z3618,(R Z7438 u16 16),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1756 102),(R Z5868 u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2694,Z6823,Z2694,Z2694⟩,⟨Z3859,Z7676,Z3859,Z3859⟩⟩,⟨⟨Z1089,Z5237,Z1089,Z1089⟩,⟨Z1914,Z6192,Z1914,Z1914⟩,⟨(R u57 Z3019 57),Z7010,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4232,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),(R Z5281 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z6276 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3106,(R (R Z7072 u16 16) u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u102 Z292 102),(R Z4586 u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1390,Z5519,Z1390,Z1390⟩,⟨(R u48 Z2260 48),Z6528,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3452,(R Z7278 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z500,(R Z4843 u76 76),Z500,Z500⟩,⟨Z1633,Z5681,Z1633,Z1633⟩,⟨(R u121 Z2551 121),Z6748,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3707,(R (R Z7479 u16 16) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5134 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),Z6008,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2770 u118 118),Z6859,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3885,(R (R Z7749 u28 28) u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4366 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,(R Z5422 u107 107),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z6338 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7102 u104 104),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4627,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1471 u30 30),(R Z5557 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2318 u46 46),Z6592,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3530,(R Z7354 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4893 u76 76) u127 127),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u1 Z1672 1),(R Z5767 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u118 118),Z6773,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3758,(R Z7547 u104 104),Z3758,Z3758⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5166 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1833,Z6068,Z1833,Z1833⟩,⟨(R u57 Z2940 57),Z6885,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4010 u76 76),Z7799,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4420 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5446,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2177,Z6402,Z2177,Z2177⟩,⟨Z3325,Z7148,Z3325,Z3325⟩⟩,⟨⟨Z387,(R Z4718 u127 127),Z387,Z387⟩,⟨(R u126 Z1535 126),(R Z5597 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u48 Z2404 48),(R Z6674 u104 104),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3591,(R (R Z7401 u16 16) u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5090 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1739 102),(R Z5812 u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u119 Z2652 119),Z6798,(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3801,Z7601,Z3801,Z3801⟩⟩,⟨⟨Z1070,Z5214,Z1070,Z1070⟩,⟨(R Z1867 u104 104),Z6134,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2957 121),Z6947,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4046 u76 76) u127 127),(R Z7843 u104 104),(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4506,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1352,(R Z5487 u127 127),Z1352,Z1352⟩,⟨Z2244,Z6468,Z2244,Z2244⟩,⟨Z3385,(R Z7199 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1574,Z5639,Z1574,Z1574⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R Z6726 u104 104),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,⟨Z3635,(R (R Z7447 u16 16) u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5113 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5958,Z1765,Z1765⟩,⟨Z2700,(R Z6834 u104 104),Z2700,Z2700⟩,⟨Z3863,Z7712,Z3863,Z3863⟩⟩,⟨⟨(R Z1101 u30 30),Z5245,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z1959 102),Z6212,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z3029 57),Z7031,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4182 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1108,Z5252,Z1108,Z1108⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6228,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u57 Z3034 57),Z7044,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4559,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1372,(R Z5502 u127 127),Z1372,Z1372⟩,⟨(R u48 Z2249 48),Z6488,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3425,Z7232,Z3425,Z3425⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4775 u76 76) u107 107),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1590,(R Z5649 u127 127),Z1590,Z1590⟩,⟨(R u57 Z2512 57),(R Z6733 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R Z7455 u16 16),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5119 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,Z5974,Z1773,Z1773⟩,⟨(R Z2716 u84 84),(R Z6841 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3874,(R Z7735 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4316,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1146 7),(R Z5291 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2035 48),(R Z6304 u16 16),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3120 u128 128),(R Z7078 u16 16),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4598 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5526,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z6548 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3498,(R Z7295 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4864 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1643,(R Z5704 u127 127),Z1643,Z1643⟩,⟨Z2573,Z6757,Z2573,Z2573⟩,⟨Z3715,(R Z7486 u16 16),Z3715,Z3715⟩⟩,⟨⟨Z917,(R (R Z5151 u20 20) u84 84),Z917,Z917⟩,⟨Z1822,Z6018,Z1822,Z1822⟩,⟨(R u120 (R u119 Z2852 119) 120),Z6866,(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7755 u28 28),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4384,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5430 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6352,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z7124,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4644,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1481,(R Z5576 u127 127),Z1481,Z1481⟩,⟨Z2336,Z6632,Z2336,Z2336⟩,⟨Z3547,(R Z7359 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5061 u20 20) u84 84),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1695 65),(R Z5788 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R (R Z6783 u16 16) u28 28),Z2613,Z2613⟩,⟨Z3764,Z7572,Z3764,Z3764⟩⟩,⟨⟨Z1044,(R (R Z5178 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1838,Z6090,Z1838,Z1838⟩,⟨(R u57 Z2946 57),Z6911,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7809 u104 104),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R Z4436 u107 107),Z141,Z141⟩,⟨(R u121 Z1274 121),(R Z5453 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2188,Z6422,Z2188,Z2188⟩,⟨Z3341,Z7160,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z402 1),(R Z4732 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1555,Z5615,Z1555,Z1555⟩,⟨Z2413,Z6690,Z2413,Z2413⟩,⟨Z3609,(R Z7407 u16 16),Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R (R Z5097 u20 20) u84 84),(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨(R u102 Z1749 102),(R Z5831 u127 127),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2663,Z6803,Z2663,Z2663⟩,⟨Z3833,(R Z7646 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z1076,Z5223,Z1076,Z1076⟩,⟨Z1888,(R Z6152 u104 104),Z1888,Z1888⟩,⟨(R u121 Z2962 121),Z6976,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4188 u20 20) u84 84) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1119,(R Z5268 u107 107),Z1119,Z1119⟩,⟨(R u7 Z1981 7),Z6248,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7050,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4572,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1378,Z5509,Z1378,Z1378⟩,⟨(R u48 Z2253 48),Z6508,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3433,(R Z7251 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4809 u76 76),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5670,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2538 121),Z6739,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3665,(R Z7466 u16 16),Z3665,Z3665⟩⟩,⟨⟨Z864,(R (R Z5125 u20 20) u84 84),Z864,Z864⟩,⟨Z1790,Z5984,Z1790,Z1790⟩,⟨(R Z2740 u55 55),(R Z6845 u28 28),(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨Z3878,(R Z7741 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4336 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5306 u127 127),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u57 Z2086 57),(R Z6316 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7087,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4608 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5543,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6556 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3505,(R Z7303 u16 16),Z3505,Z3505⟩⟩,⟨⟨Z555,(R (R Z4870 u76 76) u107 107),Z555,Z555⟩,⟨(R Z1654 u128 128),(R Z5757 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2582 u58 58),Z6762,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3733,(R Z7525 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5156 u20 20) u84 84) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1826,Z6034,Z1826,Z1826⟩,⟨(R u120 (R u119 Z2858 119) 120),Z6872,(R u120 (R u119 Z2858 119) 120),(R u120 (R u119 Z2858 119) 120)⟩,⟨(R Z3992 u76 76),(R Z7763 u28 28),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4392,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1217 120),Z5435,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6374,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3233 u55 55) u64 64),(R (R Z7132 u28 28) u104 104),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4687,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1490,(R Z5586 u127 127),Z1490,Z1490⟩,⟨Z2346,Z6642,Z2346,Z2346⟩,⟨Z3564,Z7375,Z3564,Z3564⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5067 u20 20) u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1703 65),(R Z5794 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u55 55),(R (R Z6788 u16 16) u104 104),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3780,(R Z7590 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z1050,(R (R Z5185 u20 20) u84 84),Z1050,Z1050⟩,⟨Z1852,Z6114,Z1852,Z1852⟩,⟨(R u121 Z2950 121),Z6926,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4028 u76 76),(R Z7823 u104 104),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4462,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1280 121),Z5469,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R Z6432 u104 104),Z2207,Z2207⟩,⟨Z3372,(R Z7178 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1562,(R Z5621 u107 107),Z1562,Z1562⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z6714,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3614,(R (R Z7424 u16 16) u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R (R Z5102 u20 20) u84 84),(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨Z1753,(R Z5859 u127 127),Z1753,Z1753⟩,⟨Z2674,Z6812,Z2674,Z2674⟩,⟨Z3841,(R Z7673 u104 104),Z3841,Z3841⟩⟩,⟨⟨Z1082,Z5231,Z1082,Z1082⟩,⟨(R u102 Z1902 102),(R Z6176 u16 16),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4220 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u118 118),(R Z5276 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1992 7),Z6264,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7068 u16 16),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),Z4582,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1386,Z5515,Z1386,Z1386⟩,⟨Z2257,Z6518,Z2257,Z2257⟩,⟨Z3446,Z7262,Z3446,Z3446⟩⟩,⟨⟨Z493,(R Z4828 u76 76),Z493,Z493⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5676 u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6743 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,(R Z7472 u16 16),Z3689,Z3689⟩⟩,⟨⟨Z897,(R (R Z5130 u20 20) u84 84),Z897,Z897⟩,⟨Z1814,Z5996,Z1814,Z1814⟩,⟨(R u119 Z2757 119),Z6856,(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨Z3882,(R Z7745 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4350,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1172 71),Z5418,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R (R Z6330 u16 16) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7092,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4618 u107 107) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1461,(R Z5550 u127 127),Z1461,Z1461⟩,⟨Z2310,Z6580,Z2310,Z2310⟩,⟨Z3522,Z7337,Z3522,Z3522⟩⟩,⟨⟨Z599,(R Z4879 u76 76),Z599,Z599⟩,⟨(R Z1658 u128 128),Z5763,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2589,(R Z6769 u28 28),Z2589,Z2589⟩,⟨Z3741,Z7540,Z3741,Z3741⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5161 u20 20) u84 84) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1830,Z6052,Z1830,Z1830⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6878,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨(R Z4002 u76 76),Z7778,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4416,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1228 120),Z5441,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2171,(R Z6384 u104 104),Z2171,Z2171⟩,⟨Z3319,Z7139,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z365 71),Z4715,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1498,Z5592,Z1498,Z1498⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6656 u104 104),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3570,(R Z7390 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R Z5072 u20 20) u84 84) u127 127),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1726,(R (R Z5806 u107 107) u127 127),Z1726,Z1726⟩,⟨(R u119 Z2645 119),Z6793,(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3786,(R Z7594 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z1058,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1058,Z1058⟩,⟨Z1864,(R Z6130 u28 28),Z1864,Z1864⟩,⟨(R u121 Z2954 121),(R Z6939 u16 16),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4036 u76 76),Z7828,(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4478 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5477 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2214,(R Z6456 u28 28),Z2214,Z2214⟩,⟨Z3380,(R (R Z7192 u16 16) u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1566,Z5630,Z1566,Z1566⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z6721 u28 28),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3619,(R (R Z7444 u16 16) u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5107 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1757 102),(R Z5871 u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2695,Z6826,Z2695,Z2695⟩,⟨Z3860,(R Z7691 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z1092,(R Z5238 u107 107),Z1092,Z1092⟩,⟨Z1923,(R Z6196 u28 28),Z1923,Z1923⟩,⟨(R u57 Z3020 57),Z7016,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4237,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1135 7),(R Z5283 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6284,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3107,(R Z7073 u16 16),Z3107,Z3107⟩⟩,⟨⟨(R Z294 u78 78),(R Z4587 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1391,(R Z5520 u127 127),Z1391,Z1391⟩,⟨(R u48 Z2261 48),(R Z6536 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3454,Z7280,Z3454,Z3454⟩⟩,⟨⟨Z503,(R Z4847 u76 76),Z503,Z503⟩,⟨Z1635,Z5685,Z1635,Z1635⟩,⟨Z2556,Z6752,Z2556,Z2556⟩,⟨Z3708,(R (R Z7480 u16 16) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5136 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,(R Z6012 u104 104),Z1818,Z1818⟩,⟨(R u62 Z2777 62),Z6860,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3886,(R Z7750 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4371,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1203 u20 20),Z5423,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),(R Z6340 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),Z7112,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4628,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1472 u30 30),(R (R Z5558 u107 107) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2319 u46 46),Z6596,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3533,(R Z7355 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z612,(R (R Z4900 u76 76) u127 127),Z612,Z612⟩,⟨Z1680,Z5777,Z1680,Z1680⟩,⟨(R Z2608 u118 118),(R Z6774 u104 104),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3759,Z7548,Z3759,Z3759⟩⟩,⟨⟨Z969,(R (R Z5167 u20 20) u84 84),Z969,Z969⟩,⟨Z1834,Z6074,Z1834,Z1834⟩,⟨(R u57 Z2941 57),(R Z6886 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4011 u76 76),Z7801,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4422,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5448,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2183,Z6404,Z2183,Z2183⟩,⟨Z3326,(R Z7153 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z389 1),(R Z4719 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R Z5608 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u48 Z2406 48),(R Z6675 u104 104),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3593,(R Z7403 u16 16),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5092 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,(R (R Z5813 u107 107) u127 127),Z1741,Z1741⟩,⟨Z2655,Z6799,Z2655,Z2655⟩,⟨Z3806,(R Z7618 u104 104),Z3806,Z3806⟩⟩,⟨⟨Z1072,Z5216,Z1072,Z1072⟩,⟨(R Z1869 u104 104),Z6144,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2958 121),Z6953,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4121 u20 20) u84 84),(R Z7844 u104 104),(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4507,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1358,Z5494,Z1358,Z1358⟩,⟨Z2245,Z6472,Z2245,Z2245⟩,⟨Z3386,(R Z7205 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z440,(R (R (R Z4766 u20 20) u76 76) u84 84),Z440,Z440⟩,⟨Z1579,(R Z5642 u127 127),Z1579,Z1579⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),Z6727,(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,⟨Z3642,(R (R (R Z7448 u16 16) u28 28) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,Z5960,Z1767,Z1767⟩,⟨(R u120 Z2703 120),Z6835,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3864,Z7714,Z3864,Z3864⟩⟩,⟨⟨(R Z1102 u30 30),(R Z5246 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u102 Z1968 102),(R Z6216 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3030 57),Z7037,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4183 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1110,Z5254,Z1110,Z1110⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6236 u16 16),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z3046 121),Z7047,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4566,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1373,Z5504,Z1373,Z1373⟩,⟨Z2250,(R Z6496 u28 28),Z2250,Z2250⟩,⟨Z3427,(R Z7238 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R (R Z4783 u76 76) u127 127),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R Z1600 u79 79),(R Z5652 u127 127),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u57 Z2515 57),Z6735,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,(R Z7461 u16 16),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5121 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1777,Z5976,Z1777,Z1777⟩,⟨Z2719,(R Z6842 u28 28),Z2719,Z2719⟩,⟨Z3875,(R Z7737 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4322,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1158 71),Z5298,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2048 48),(R Z6306 u16 16),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3123 u128 128),(R Z7079 u16 16),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4600 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5530,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z6550 u28 28) u104 104),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3500,(R (R Z7297 u16 16) u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4866 u76 76),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1644,(R Z5707 u127 127),Z1644,Z1644⟩,⟨Z2576,Z6758,Z2576,Z2576⟩,⟨Z3716,Z7495,Z3716,Z3716⟩⟩,⟨⟨Z932,(R (R Z5152 u20 20) u84 84),Z932,Z932⟩,⟨Z1823,Z6020,Z1823,Z1823⟩,⟨(R u120 (R u119 Z2854 119) 120),Z6867,(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R Z7759 u28 28) u104 104),(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4386 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5431,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6358,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7129 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4646 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1484,(R Z5580 u127 127),Z1484,Z1484⟩,⟨Z2342,(R Z6634 u104 104),Z2342,Z2342⟩,⟨Z3548,Z7364,Z3548,Z3548⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5063 u20 20) u84 84),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),(R Z5790 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z6785 u16 16),Z2623,Z2623⟩,⟨Z3775,Z7582,Z3775,Z3775⟩⟩,⟨⟨Z1046,(R (R Z5179 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1842,(R Z6110 u16 16),Z1842,Z1842⟩,⟨(R u57 Z2947 57),Z6918,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4019 u76 76),(R Z7810 u104 104),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨Z156,Z4439,Z156,Z156⟩,⟨(R u121 Z1276 121),Z5465,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z6424,Z2194,Z2194⟩,⟨Z3351,(R Z7163 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1556,(R Z5616 u127 127),Z1556,Z1556⟩,⟨Z2415,Z6692,Z2415,Z2415⟩,⟨Z3610,(R Z7408 u16 16),Z3610,Z3610⟩⟩,⟨⟨(R (R (R (R Z806 u76 76) u78 78) u79 79) u112 112),(R (R Z5098 u20 20) u84 84),(R (R (R (R Z806 u76 76) u78 78) u79 79) u112 112),(R (R (R (R Z806 u76 76) u78 78) u79 79) u112 112)⟩,⟨(R u102 Z1750 102),(R Z5834 u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2666,Z6806,Z2666,Z2666⟩,⟨Z3835,Z7654,Z3835,Z3835⟩⟩,⟨⟨Z1077,Z5225,Z1077,Z1077⟩,⟨(R Z1893 u38 38),Z6154,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2963 121),Z6979,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4196,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1124 u118 118),Z5269,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1984 7),Z6252,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z7053 u16 16),Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4574,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1379,Z5511,Z1379,Z1379⟩,⟨(R u48 Z2254 48),Z6512,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3437,(R (R Z7252 u28 28) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4816 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5671 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2541 121),Z6740,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,(R (R Z7469 u16 16) u104 104),Z3666,Z3666⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1791,Z5986,Z1791,Z1791⟩,⟨(R Z2741 u55 55),(R Z6846 u28 28),(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨Z3879,(R Z7742 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),Z5308,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z6324 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7088,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4614 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5546,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,(R Z6560 u28 28),Z2295,Z2295⟩,⟨Z3517,Z7314,Z3517,Z3517⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4872 u76 76) u107 107),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1655 u128 128),(R Z5759 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2584 u58 58),(R Z6764 u16 16),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3735,(R (R Z7526 u28 28) u104 104),Z3735,Z3735⟩⟩,⟨⟨Z943,(R (R (R Z5157 u20 20) u84 84) u107 107),Z943,Z943⟩,⟨Z1827,Z6040,Z1827,Z1827⟩,⟨(R u119 Z2863 119),(R Z6874 u104 104),(R u119 Z2863 119),(R u119 Z2863 119)⟩,⟨(R Z3995 u76 76),(R Z7764 u28 28),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4399,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1222,Z5437,Z1222,Z1222⟩,⟨Z2163,Z6376,Z2163,Z2163⟩,⟨(R Z3234 u64 64),(R Z7133 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4690 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1495,Z5588,Z1495,Z1495⟩,⟨Z2347,Z6644,Z2347,Z2347⟩,⟨Z3566,Z7377,Z3566,Z3566⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R (R Z5068 u20 20) u84 84),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u65 Z1704 65),(R (R Z5795 u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u55 55),(R Z6789 u16 16),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3782,(R Z7591 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z1051,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1051,Z1051⟩,⟨Z1858,Z6115,Z1858,Z1858⟩,⟨(R u121 Z2951 121),(R Z6927 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4030 u76 76),(R Z7824 u104 104),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4464,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1282 u90 90),(R Z5472 u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2209,Z6438,Z2209,Z2209⟩,⟨Z3373,Z7179,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1563,(R Z5623 u107 107),Z1563,Z1563⟩,⟨(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),Z6715,(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127)⟩,⟨Z3615,(R Z7428 u16 16),Z3615,Z3615⟩⟩,⟨⟨Z811,(R (R Z5103 u20 20) u84 84),Z811,Z811⟩,⟨Z1754,(R Z5862 u127 127),Z1754,Z1754⟩,⟨Z2680,Z6815,Z2680,Z2680⟩,⟨Z3854,Z7674,Z3854,Z3854⟩⟩,⟨⟨Z1086,Z5233,Z1086,Z1086⟩,⟨(R u102 Z1903 102),Z6184,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6996 u28 28) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4224,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1128 u118 118),(R Z5277 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1995 7),Z6268,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7069 u16 16),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u102 Z286 102),Z4583,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1388,Z5516,Z1388,Z1388⟩,⟨Z2258,Z6522,Z2258,Z2258⟩,⟨Z3447,(R Z7267 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z496,(R Z4839 u76 76),Z496,Z496⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5678 u107 107),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6744,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R (R Z7474 u16 16) u104 104),Z3691,Z3691⟩⟩,⟨⟨Z909,(R (R Z5132 u20 20) u84 84),Z909,Z909⟩,⟨(R Z1815 u107 107),Z6000,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u119 Z2758 119),Z6857,(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨Z3883,(R Z7746 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4356,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5419,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u121 Z2117 121),(R (R Z6332 u16 16) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7093,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4619 u107 107) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1469 u30 30),(R Z5551 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2313,(R Z6584 u104 104),Z2313,Z2313⟩,⟨Z3524,Z7340,Z3524,Z3524⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4882 u76 76) u127 127),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1659,Z5764,Z1659,Z1659⟩,⟨Z2590,Z6770,Z2590,Z2590⟩,⟨Z3754,(R Z7541 u104 104),Z3754,Z3754⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1831,Z6056,Z1831,Z1831⟩,⟨(R u57 Z2938 57),Z6879,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4003 u76 76),Z7792,(R Z4003 u76 76),(R Z4003 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4418 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5442 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2173,Z6390,Z2173,Z2173⟩,⟨Z3321,Z7141,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z366 71),Z4716,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1499,Z5594,Z1499,Z1499⟩,⟨Z2401,Z6664,Z2401,Z2401⟩,⟨Z3572,(R Z7399 u16 16),Z3572,Z3572⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R Z5088 u20 20) u84 84),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨Z1732,(R Z5809 u107 107),Z1732,Z1732⟩,⟨(R u119 Z2646 119),(R Z6796 u28 28),(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3787,(R Z7595 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z1064,Z5212,Z1064,Z1064⟩,⟨(R Z1865 u104 104),(R Z6131 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2955 121),(R Z6940 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4042 u76 76),Z7830,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4490,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5479 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2242,Z6460,Z2242,Z2242⟩,⟨Z3382,(R Z7196 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1568,(R Z5631 u127 127),Z1568,Z1568⟩,⟨(R u48 Z2459 48),Z6722,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3620,(R (R Z7445 u16 16) u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5109 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,Z5954,Z1758,Z1758⟩,⟨(R u120 Z2697 120),(R Z6829 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3861,(R (R Z7692 u28 28) u104 104),Z3861,Z3861⟩⟩,⟨⟨Z1095,Z5241,Z1095,Z1095⟩,⟨(R u102 Z1955 102),Z6200,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z3021 57),Z7018,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4160 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4247,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1137 7),(R (R Z5284 u107 107) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z6288,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3117,(R Z7075 u16 16),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z302 7),(R Z4590 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1392,Z5522,Z1392,Z1392⟩,⟨Z2262,(R Z6538 u28 28),Z2262,Z2262⟩,⟨Z3455,(R Z7284 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z514,(R (R Z4859 u76 76) u107 107),Z514,Z514⟩,⟨Z1637,(R Z5686 u127 127),Z1637,Z1637⟩,⟨Z2560,(R Z6754 u28 28),Z2560,Z2560⟩,⟨Z3710,(R (R Z7481 u16 16) u104 104),Z3710,Z3710⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5137 u20 20) u84 84) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,Z6014,Z1819,Z1819⟩,⟨(R u62 Z2781 62),Z6861,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3951,(R Z7751 u28 28),Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4372,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5425,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R Z2131 u107 107),(R Z6342 u16 16),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3199 126),Z7115,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4635,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1476,Z5561,Z1476,Z1476⟩,⟨(R Z2320 u46 46),Z6604,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3534,(R Z7356 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z615,(R (R Z5058 u20 20) u84 84),Z615,Z615⟩,⟨(R u65 Z1689 65),Z5781,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z6776,Z2610,Z2610⟩,⟨Z3760,Z7550,Z3760,Z3760⟩⟩,⟨⟨Z1023,(R (R Z5168 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1835,Z6076,Z1835,Z1835⟩,⟨(R u57 Z2942 57),(R Z6891 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4012 u76 76),(R Z7803 u104 104),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4430,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5449,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2185,Z6408,Z2185,Z2185⟩,⟨Z3328,Z7154,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z392 1),(R Z4729 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5609,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u48 Z2407 48),(R Z6678 u104 104),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3595,(R Z7404 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1743 102),(R (R Z5816 u107 107) u127 127),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u119 Z2657 119),Z6800,(R u119 Z2657 119),(R u119 Z2657 119)⟩,⟨Z3817,(R Z7624 u104 104),Z3817,Z3817⟩⟩,⟨⟨Z1073,Z5218,Z1073,Z1073⟩,⟨(R Z1870 u104 104),Z6148,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2959 121),(R Z6961 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4123 u20 20) u84 84),(R Z7846 u104 104),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z194,(R Z4510 u127 127),Z194,Z194⟩,⟨Z1359,Z5495,Z1359,Z1359⟩,⟨Z2246,(R Z6474 u104 104),Z2246,Z2246⟩,⟨Z3388,Z7209,Z3388,Z3388⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1580,Z5645,Z1580,Z1580⟩,⟨(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),Z6728,(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64)⟩,⟨Z3644,(R (R Z7449 u16 16) u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5115 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,Z5964,Z1768,Z1768⟩,⟨(R u120 Z2704 120),Z6836,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3866,(R Z7723 u104 104),Z3866,Z3866⟩⟩,⟨⟨Z1103,Z5248,Z1103,Z1103⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6218,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u57 Z3031 57),(R Z7038 u16 16),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28803 ok28803)
