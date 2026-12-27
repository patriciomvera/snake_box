import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s31898 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362794036) (lf 909804095509102604) (lf 90117)) (node (lf 1035927981061849222) (lf 9150611967044938924060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845519) (lf 126456722931776) (lf 16040845519) (lf 16040845519)) (node (lf 1007675) (lf 1130511268676403222) (lf 1007675) (lf 1007675))) (node (node (lf 221195) (lf 900825487650652224) (lf 999907978994302998) (lf 221195)) (node (lf 1450033) (lf 125351036928052) (lf 1450033) (lf 1450033)) (node (lf 16711885001) (lf 9150620998433449492552) (lf 16711885001) (lf 16711885001)) (node (lf 3375389) (lf 134705073913892) (lf 3375389) (lf 3375389))) (node (node (lf 14295408787) (lf 1117009265149542484) (lf 7305703377987562766374) (lf 14295408787)) (node (lf 12684992669) (lf 1026920777309962294) (lf 12684992669) (lf 12684992669)) (node (lf 6778560549) (lf 1117012562409111638) (lf 6778560549) (lf 6778560549)) (node (lf 3342667) (lf 1130534361642156102) (lf 3342667) (lf 3342667))) (node (node (lf 121506572181645) (lf 85767678754844) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276696404100) (lf 1008911876090232890) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941681) (lf 1103486371437723656) (lf 1941681) (lf 1941681)) (node (lf 774704900767711243) (lf 8781397851398063046664) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1138823) (lf 954863185621057590) (lf 999910177346502668) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 8486322023603420708908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 8486484164185122619456) (lf 14295916691) (lf 14295916691)) (node (lf 69826975227967) (lf 138001058578458) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 774704907479523466) (lf 105562176995392) (lf 7305658335394219212826) (lf 774704907479523466)) (node (lf 100067571941522) (lf 1008916274136809524) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956933029609626) (lf 868438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375405) (lf 1130522264866586662) (lf 3375405) (lf 3375405))) (node (node (lf 10134659209) (lf 1026940571136852058) (lf 999907980068044838) (lf 10134659209)) (node (lf 12886466718) (lf 109963377180726) (lf 12886466718) (lf 12886466718)) (node (lf 61029808136231) (lf 1035947769519194202) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 7305541231908302716936) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 819740901202378780) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177416278150) (lf 15435874362) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007219) (lf 1130485979237498892) (lf 2007219) (lf 2007219)) (node (lf 1035913685262712860) (lf 7231979435594699227144) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1409392645) (lf 100064887128118) (lf 855765297221861396) (lf 1409392645)) (node (lf 59926403915789) (lf 11543429164) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307415701) (lf 1116998269160849472) (lf 119311307415701) (lf 119311307415701)) (node (lf 3449251) (lf 16443179040) (lf 3449251) (lf 3449251))) (node (node (lf 1140957193) (lf 109960491941960) (lf 792724797103849504) (lf 1140957193)) (node (lf 101717107957911) (lf 981901273039798324) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008927827197329564) (lf 15301853284) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3522871) (lf 1130514568956166192) (lf 3522871) (lf 3522871))) (node (node (lf 1269787) (lf 123154631475296) (lf 7969849220534656024624) (lf 1269787)) (node (lf 106115490054320) (lf 8412670160794827784246) (lf 106115490054320) (lf 106115490054320)) (node (lf 991333) (lf 1117019159881777254) (lf 991333) (lf 991333)) (node (lf 3285391) (lf 999881589775319048) (lf 3285391) (lf 3285391))) (node (node (lf 2886000675) (lf 864776898818342940) (lf 2886000675) (lf 2886000675)) (node (lf 14564270279) (lf 1035947767908483130) (lf 14564270279) (lf 14564270279)) (node (lf 958517) (lf 138003608600588) (lf 958517) (lf 958517)) (node (lf 11543085067) (lf 5682263784414951669772) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1105927) (lf 9060401210) (lf 7305604289999667413014) (lf 1105927)) (node (lf 6936768500368374268044) (lf 9150593961442522431532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769431) (lf 954873080621727816) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 1103473179177041956) (lf 3260687) (lf 3260687))) (node (node (lf 5570224147) (lf 16643981319) (lf 828755800930730020) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 1026943867054456884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305049) (lf 981901275455766612) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 1130511271360757822) (lf 3547567) (lf 3547567))) (node (node (lf 981870491076804746) (lf 136348770959466) (lf 130856783380590) (lf 981870491076804746)) (node (lf 55531042054213) (lf 9150593966940080570422) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 1130484879457419272) (lf 1941613) (lf 1941613)) (node (lf 3219847) (lf 6125057697579801018376) (lf 3219847) (lf 3219847))) (node (node (lf 55528894341157) (lf 8412670146501176623132) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860593516682) (lf 8456585274) (lf 119860593516682) (lf 119860593516682)) (node (lf 16712130743) (lf 1130514567077117972) (lf 16712130743) (lf 16712130743)) (node (lf 9060171828) (lf 6125012663782550487052) (lf 9060171828) (lf 9060171828))))) (node (node (node (node (lf 155655) (lf 9329000500) (lf 6494001588452941152268) (lf 155655)) (node (lf 319525) (lf 1035913684658733084) (lf 319525) (lf 319525)) (node (lf 1843401) (lf 8043735284817523802176) (lf 1843401) (lf 1843401)) (node (lf 893021) (lf 1103500666028621846) (lf 893021) (lf 893021))) (node (node (lf 1269899) (lf 954868683179196480) (lf 765696601867157530) (lf 1269899)) (node (lf 106114751766673) (lf 8456192052) (lf 106114751766673) (lf 106114751766673)) (node (lf 50033349713947) (lf 1117002667207360584) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178785) (lf 1103475378334548006) (lf 3178785) (lf 3178785))) (node (node (lf 14295408773) (lf 119856096297046) (lf 882806693175001126) (lf 14295408773)) (node (lf 35738356244527) (lf 100064014319670) (lf 35738356244527) (lf 35738356244527)) (node (lf 1099008066820260036) (lf 1117015860944044118) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490133) (lf 1130534361910591562) (lf 3490133) (lf 3490133))) (node (node (lf 990895282651873420) (lf 1035913683047710748) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 56630687883331) (lf 1116998268757737530) (lf 56630687883331) (lf 56630687883331)) (node (lf 1007735) (lf 1103490769484300296) (lf 1007735) (lf 1007735)) (node (lf 819740903416971292) (lf 7969759126551875895304) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1204363) (lf 100064886964278) (lf 6125012668180596998164) (lf 1204363)) (node (lf 11544125578) (lf 1035922479140782124) (lf 11544125578) (lf 11544125578)) (node (lf 1744981) (lf 8486511185782886891584) (lf 1744981) (lf 1744981)) (node (lf 1720444884832075838) (lf 1130512368456482842) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 81605370723245044590002182) (lf 954873081494143048) (lf 7305703371390492999706) (lf 81605370723245044590002182)) (node (lf 1387172460461588500) (lf 1117002666804314164) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321755) (lf 126458467762266) (lf 6510321755) (lf 6510321755)) (node (lf 3522861) (lf 1130500274902138922) (lf 3522861) (lf 3522861))) (node (node (lf 14563860617) (lf 1117012563415990362) (lf 7305703380186586021930) (lf 14563860617)) (node (lf 35738356162593) (lf 900819988146356278) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846534) (lf 9150612004428334268512) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490145) (lf 666607513789169672) (lf 3490145) (lf 3490145))) (node (node (lf 999903581552459926) (lf 10469457948) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4899528773) (lf 116554004594746) (lf 4899528773) (lf 4899528773)) (node (lf 2023603) (lf 1103472078054785036) (lf 2023603) (lf 2023603)) (node (lf 1116978478555529244) (lf 8781505937789120135176) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 4630683653) (lf 100064014286859) (lf 972858889278324756) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 11543593004) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9002984002601856041108) (lf 123158724870216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178761) (lf 134703328296992) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 14630469643) (lf 122056931065888) (lf 3288473609)) (node (lf 101717107859607) (lf 1117009263874179124) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269373598) (lf 16643981418) (lf 123160269373598) (lf 123160269373598)) (node (lf 3473723) (lf 1130534360165761072) (lf 3473723) (lf 3473723))) (node (node (lf 50031738740763) (lf 1117018059967332363) (lf 999917876343930928) (lf 50031738740763)) (node (lf 5033746499) (lf 1026920777310191670) (lf 5033746499) (lf 5033746499)) (node (lf 61030211084363) (lf 16845283360) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359091) (lf 6272586614173472079880) (lf 3359091) (lf 3359091))) (node (node (lf 15235063971) (lf 9150485866255372320796) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 1026943867054456890) (lf 13490495625) (lf 13490495625)) (node (lf 2023543) (lf 137998641659924) (lf 2023543) (lf 2023543)) (node (lf 94567328825388) (lf 6272559594774731063308) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 581639) (lf 125353654517818) (lf 6493992586751244533782) (lf 581639)) (node (lf 8707709974640019669132) (lf 9150620983040286703660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426865737) (lf 109958277021768) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227925) (lf 1103478676735262756) (lf 3227925) (lf 3227925))) (node (node (lf 14161191059) (lf 1138814) (lf 7010555471708161441828) (lf 14161191059)) (node (lf 136902151184567) (lf 125352782102580) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181475939) (lf 9150593983432754987092) (lf 7181475939) (lf 7181475939)) (node (lf 3260741) (lf 1130522266477199422) (lf 3260741) (lf 3260741))) (node (node (lf 18143888236557) (lf 136348502573176) (lf 999907981678657598) (lf 18143888236557)) (node (lf 117111478853827) (lf 1026920779055136822) (lf 117111478853827) (lf 117111478853827)) (node (lf 1941733) (lf 1130488177992351752) (lf 1941733) (lf 1941733)) (node (lf 3441021) (lf 7010501413119470108680) (lf 3441021) (lf 3441021))) (node (node (lf 125355869642914) (lf 1026906483659030556) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 900825484362317888) (lf 5302214727) (lf 5302214727)) (node (lf 8121147481) (lf 1130488178931875862) (lf 8121147481) (lf 8121147481)) (node (lf 109960223064116) (lf 7231817308207136849932) (lf 109960223064116) (lf 109960223064116))))) (node (node (node (node (lf 548883) (lf 9060728884) (lf 7453250294686092181516) (lf 548883)) (node (lf 3288637449) (lf 819749693805723692) (lf 3288637449) (lf 3288637449)) (node (lf 123159128375440) (lf 954868682575216704) (lf 123159128375440) (lf 123159128375440)) (node (lf 2056381) (lf 1130534358420930582) (lf 2056381) (lf 2056381))) (node (node (lf 80999653353768227677749252) (lf 1008911876090232843) (lf 891797393312579610) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 981890277923356724) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584816600607743361050) (lf 125358553464916) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293473) (lf 138001058676774) (lf 3293473) (lf 3293473))) (node (node (lf 10256632915856606773254) (lf 126452897726550) (lf 122058140074022) (lf 10256632915856606773254)) (node (lf 69823350956063) (lf 864791189785149494) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099008066820014244) (lf 125352782102614) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490135) (lf 138004683014254) (lf 3490135) (lf 3490135))) (node (node (lf 2214846491) (lf 819740897981153308) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821732469624815622) (lf 109958276907066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007667) (lf 1103500665089097736) (lf 1007667) (lf 1007667)) (node (lf 10469212171) (lf 7231916385199915925512) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1597587) (lf 1008906381418037302) (lf 7231817312605183361044) (lf 1597587)) (node (lf 26941055131685) (lf 9150449846254446313516) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995510293) (lf 8486529200181396406336) (lf 51132995510293) (lf 51132995510293)) (node (lf 3195139) (lf 1130534358689366042) (lf 3195139) (lf 3195139))) (node (node (lf 1695889) (lf 1008916276754251848) (lf 909828290133966874) (lf 1695889)) (node (lf 30239992635415) (lf 14630469684) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 125359358771296) (lf 6510321693) (lf 6510321693)) (node (lf 3391797) (lf 1130512369530224682) (lf 3391797) (lf 3391797))) (node (node (lf 14564139157) (lf 1026943867054456843) (lf 972878685991010346) (lf 14564139157)) (node (lf 106115691421881) (lf 119858981978166) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108016365720617126) (lf 1117015860944126048) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457381) (lf 999880490263674888) (lf 3457381) (lf 3457381))) (node (node (lf 10625756950164884652048) (lf 1116978477548388380) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899528713) (lf 1117009263874179130) (lf 4899528713) (lf 4899528713)) (node (lf 1859795) (lf 1130496974353940492) (lf 1859795) (lf 1859795)) (node (lf 85771236130844) (lf 7453376393276635529224) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 11074084997) (lf 109960223064122) (lf 972878684514615316) (lf 11074084997)) (node (lf 95119232770189) (lf 8265096202707324796972) (lf 95119232770189) (lf 95119232770189)) (node (lf 47834326425623) (lf 136352864600136) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 134703730999328) (lf 3326217) (lf 3326217))) (node (node (lf 1187981) (lf 15301927012) (lf 122060286918688) (lf 1187981)) (node (lf 105015642841239) (lf 125351037157428) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 1026937269984608340) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 134703463465030) (lf 3277119) (lf 3277119))) (node (node (lf 85232590957989897410068490) (lf 125353654730852) (lf 972881985465417790) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 100064014549046) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801067) (lf 138000521404464) (lf 61030076801067) (lf 61030076801067)) (node (lf 3252619) (lf 7305604282303086018568) (lf 3252619) (lf 3252619))) (node (node (lf 12013887651) (lf 123155772080156) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1035953265466703930) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 1130494775867523092) (lf 8121147447) (lf 8121147447)) (node (lf 1035922481355735084) (lf 7231790286609372577804) (lf 1035922481355735084) (lf 1035922481355735084)))) (node (node (node (lf 1630343) (lf 9060565050) (lf 999890386807996438) (lf 1630343)) (node (lf 4228259887) (lf 954863182198259764) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930389) (lf 8412724213885960978504) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227927) (lf 1103486373316771876) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 981901276328181844) (lf 882806693040783396) (lf 14161240211)) (node (lf 34638576115739) (lf 136347898544180) (lf 34638576115739) (lf 34638576115739)) (node (lf 15369789603) (lf 9150611997831264501844) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 1130514570298343492) (lf 3227975) (lf 3227975))) (node (node (lf 10478164982626875817996) (lf 8412490002516081475612) (lf 999917877283455038) (lf 10478164982626875817996)) (node (lf 117111478853765) (lf 1116992771199942710) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826438324327) (lf 1130493675550572552) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359103) (lf 6494001586253917896712) (lf 3359103) (lf 3359103))) (node (node (lf 125355869642884) (lf 8412697168098940895260) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695943) (lf 900825485704495168) (lf 1695943) (lf 1695943)) (node (lf 136905708437688) (lf 1130493676490096662) (lf 136905708437688) (lf 136905708437688)) (node (lf 425995) (lf 999883789067042828) (lf 425995) (lf 425995))))) (node (node (node (node (lf 1138821) (lf 100064886734902) (lf 972878683977744396) (lf 1138821)) (node (lf 1400875) (lf 1008900880973856812) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 1035933474257289280) (lf 6107619411) (lf 6107619411)) (node (lf 1941725) (lf 1130494776270176282) (lf 1941725) (lf 1941725))) (node (node (lf 95118293082253) (lf 105560230330375) (lf 6493992588950267789338) (lf 95118293082253)) (node (lf 3557187619) (lf 105561572507700) (lf 3557187619) (lf 3557187619)) (node (lf 122610245066907) (lf 14228111444) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 1130512369261789222) (lf 3195179) (lf 3195179))) (node (node (lf 10671546515) (lf 9060728918) (lf 999903582021468198) (lf 10671546515)) (node (lf 96111964126363120197550110) (lf 8486367065097252634678) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7449927719) (lf 8456585302) (lf 7449927719) (lf 7449927719)) (node (lf 3391835) (lf 6124949611188743929864) (lf 3391835) (lf 3391835))) (node (node (lf 4228112411) (lf 7822239228152575868956) (lf 4228112411) (lf 4228112411)) (node (lf 127007486189767) (lf 704570) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023669) (lf 1103512759717183496) (lf 2023669) (lf 2023669)) (node (lf 981870490002604060) (lf 999895883426693128) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 872488965) (lf 1035927979182309430) (lf 738671705165398036) (lf 872488965)) (node (lf 59926403964941) (lf 8486403088396713525292) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726246480931749908) (lf 9150620994035402981440) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260675) (lf 137999849668640) (lf 3260675) (lf 3260675))) (node (node (lf 1695879) (lf 1035937874518523976) (lf 7969849208440028119066) (lf 1695879)) (node (lf 11437512784544503578646) (lf 868404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853149) (lf 15033417824) (lf 14832853149) (lf 14832853149)) (node (lf 3522869) (lf 1130534359763107882) (lf 3522869) (lf 3522869))) (node (node (lf 118759605059732) (lf 1117015861950873696) (lf 999903582289903658) (lf 118759605059732)) (node (lf 869299194305118384) (lf 12214681654) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121016393) (lf 1035953267077333092) (lf 8121016393) (lf 8121016393)) (node (lf 3391851) (lf 6493929528659879837704) (lf 3391851) (lf 3391851))) (node (node (lf 10625756967207516209168) (lf 8043645193033766928412) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5973286921) (lf 7114244154) (lf 5973286921) (lf 5973286921)) (node (lf 2007157) (lf 1103490769752735756) (lf 2007157) (lf 2007157)) (node (lf 94561892663307) (lf 999910177078067208) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 13221601413) (lf 1138746) (lf 693636808134836246) (lf 13221601413)) (node (lf 103915728511117) (lf 1035922479141011500) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287348821) (lf 8412670170690432434248) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 16443490336) (lf 3260685) (lf 3260685))) (node (node (lf 1204243) (lf 15435874315) (lf 7305658340891777351716) (lf 1204243)) (node (lf 135801968320663) (lf 1008926169741606964) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556802080) (lf 116556688965716) (lf 193520556802080) (lf 193520556802080)) (node (lf 3440961) (lf 16443490488) (lf 3440961) (lf 3440961))) (node (node (lf 120407194820755) (lf 126452897923174) (lf 122059079745606) (lf 120407194820755)) (node (lf 14161633475) (lf 981884782781349942) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133265261609002) (lf 138004682154094) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3449251) (lf 792708304429383688) (lf 3449251) (lf 3449251))) (node (node (lf 3557072931) (lf 136349911810076) (lf 3557072931) (lf 3557072931)) (node (lf 12175328513094792527882) (lf 126450951569466) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986798679) (lf 1103486372243030036) (lf 7986798679) (lf 7986798679)) (node (lf 94567060717612) (lf 999880490532110348) (lf 94567060717612) (lf 94567060717612)))) (node (node (node (lf 13490069641) (lf 136348770959418) (lf 999895884366217238) (lf 13490069641)) (node (lf 7449468971) (lf 100062672109620) (lf 7449468971) (lf 7449468971)) (node (lf 16711885013) (lf 1008916276150272072) (lf 16711885013) (lf 16711885013)) (node (lf 3162395) (lf 1130512369127571492) (lf 3162395) (lf 3162395))) (node (node (lf 46732801187861) (lf 1035944471588290644) (lf 828755801064947750) (lf 46732801187861)) (node (lf 11585104751532957843482) (lf 954863182198292534) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693667) (lf 116556689129556) (lf 7315693667) (lf 7315693667)) (node (lf 3162443) (lf 1103500669249847366) (lf 3162443) (lf 3162443))) (node (node (lf 103914386186389) (lf 819740897712701468) (lf 8781560015069509140550) (lf 103914386186389)) (node (lf 954873085387358340) (lf 12885426234) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911055) (lf 1130496974085505032) (lf 16040911055) (lf 16040911055)) (node (lf 3506559) (lf 7305658325498614562824) (lf 3506559) (lf 3506559))) (node (node (lf 88859811120685952352403462) (lf 9150593952646429409308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 12885606464) (lf 14966972619) (lf 14966972619)) (node (lf 2056315) (lf 1130500273559961622) (lf 2056315) (lf 2056315)) (node (lf 9060401204) (lf 101164465258508) (lf 9060401204) (lf 9060401204)))))) (node (node (node (node (node (lf 155653) (lf 125351036878859) (lf 972854491231813644) (lf 155653)) (node (lf 126456052375686) (lf 1026906485403975708) (lf 126456052375686) (lf 126456052375686)) (node (lf 15101190345) (lf 12885770304) (lf 15101190345) (lf 15101190345)) (node (lf 2056411) (lf 1103490770423824406) (lf 2056411) (lf 2056411))) (node (node (lf 352267) (lf 12886007872) (lf 999917874599100438) (lf 352267)) (node (lf 4362477615) (lf 126450682773556) (lf 4362477615) (lf 4362477615)) (node (lf 1117015867454554312) (lf 1035937873914544200) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3440925) (lf 138003608797220) (lf 3440925) (lf 3440925))) (node (node (lf 117108525670547) (lf 116557293273172) (lf 7969786164642314584102) (lf 117108525670547)) (node (lf 105565801250972) (lf 1035927976698921014) (lf 105565801250972) (lf 105565801250972)) (node (lf 107598678076771388835266596) (lf 1026943867054456918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375445) (lf 1103500669518282826) (lf 3375445) (lf 3375445))) (node (node (lf 846763051944411276) (lf 981870486713958428) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 1026926274868150330) (lf 1630279) (lf 1630279)) (node (lf 15973843120) (lf 1130507969201946632) (lf 15973843120) (lf 15973843120)) (node (lf 85770967089180) (lf 6494019600652427411464) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1204359) (lf 954863182198259723) (lf 999917873928011788) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 819749697295401004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 9150566950839874437184) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884832141422) (lf 1103486372645683226) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 139271) (lf 105561572507659) (lf 999890387076431898) (lf 139271)) (node (lf 1387172460461703204) (lf 1026930672914726964) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224362949183415074970) (lf 16643981398) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440941) (lf 138003608813606) (lf 3440941) (lf 3440941))) (node (node (lf 12416376981) (lf 1035947770123173978) (lf 8781559997477323096102) (lf 12416376981)) (node (lf 105565935550622) (lf 7822320307239519846454) (lf 105565935550622) (lf 105565935550622)) (node (lf 131407143526567) (lf 1117012562409242714) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375457) (lf 7969624018563054534664) (lf 3375457) (lf 3375457))) (node (node (lf 12819095703) (lf 9150404801462079504412) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 868410) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056439) (lf 1130488178260787212) (lf 2056439) (lf 2056439)) (node (lf 1035913685531148316) (lf 7305766411889671651336) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 2483134469) (lf 1116992772206690358) (lf 882786895388737556) (lf 2483134469)) (node (lf 11068262641749675245580) (lf 123156845821996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510330671253) (lf 116561655005256) (lf 121510330671253) (lf 121510330671253)) (node (lf 3514795) (lf 16845832224) (lf 3514795) (lf 3514795))) (node (node (lf 2214731789) (lf 14228185172) (lf 101166210138144) (lf 2214731789)) (node (lf 105015777091751) (lf 1008922871206674484) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195679) (lf 15435907174) (lf 123710025195679) (lf 123710025195679)) (node (lf 3359035) (lf 1103500667773452336) (lf 3359035) (lf 3359035))) (node (node (lf 32437539397651) (lf 1035953267949748324) (lf 8781505959779352690736) (lf 32437539397651)) (node (lf 1597507) (lf 8486457137089800208438) (lf 1597507) (lf 1597507)) (node (lf 827465) (lf 136347898544234) (lf 827465) (lf 827465)) (node (lf 3309935) (lf 693629111553441800) (lf 3309935) (lf 3309935))) (node (node (lf 11208532131) (lf 109961632350236) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 119853881704506) (lf 13490512009) (lf 13490512009)) (node (lf 2040053) (lf 1130534357749841932) (lf 2040053) (lf 2040053)) (node (lf 11543863340) (lf 666609712812425228) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 73735) (lf 5771837451) (lf 7969687076654419230742) (lf 73735)) (node (lf 8707709976289488486564) (lf 8486529189186280128556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426882121) (lf 1008916274136924232) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 1130494776941264932) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 16644104312) (lf 7010528450110397169700) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1117015860944044084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958095064) (lf 8412724220483030745172) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178821) (lf 1130512370872401982) (lf 3178821) (lf 3178821))) (node (node (lf 981871590588432522) (lf 9060728938) (lf 7305793463174249873470) (lf 981871590588432522)) (node (lf 11953868501719538221060) (lf 1008906380545622070) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315742821) (lf 1103464381204840456) (lf 7315742821) (lf 7315742821)) (node (lf 3375485) (lf 6272631650169745866760) (lf 3375485) (lf 3375485))) (node (node (lf 125905692565667) (lf 9150539909450900865052) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860392116362) (lf 136347898544186) (lf 119860392116362) (lf 119860392116362)) (node (lf 16577781943) (lf 1103500665894404116) (lf 16577781943) (lf 16577781943)) (node (lf 3892740107) (lf 6272586616372495335436) (lf 3892740107) (lf 3892740107))))) (node (node (node (node (lf 548871) (lf 136348502523956) (lf 828753600296828940) (lf 548871)) (node (lf 3288653833) (lf 1116978477548781596) (lf 3288653833) (lf 3288653833)) (node (lf 15101141137) (lf 8265096213702441074752) (lf 15101141137) (lf 15101141137)) (node (lf 1711434936395595868) (lf 1130522263792844822) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1400971) (lf 105562176667712) (lf 101165404782618) (lf 1400971)) (node (lf 12953460909) (lf 900825483422728244) (lf 12953460909) (lf 12953460909)) (node (lf 12765696388745191374922) (lf 14227783764) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3211553) (lf 1130496976098770982) (lf 3211553) (lf 3211553))) (node (node (lf 117108525670533) (lf 123154362794070) (lf 891813892429758502) (lf 117108525670533)) (node (lf 69823350956091) (lf 7379562420672666271798) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099008066820260004) (lf 123153758814294) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3539285) (lf 138003609223256) (lf 3539285) (lf 3539285))) (node (node (lf 8117414155484147122316) (lf 85769020932124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687948871) (lf 13422362682) (lf 56630687948871) (lf 56630687948871)) (node (lf 974931) (lf 1130512367248523272) (lf 974931) (lf 974931)) (node (lf 85765799510027) (lf 999892584891760648) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1335435) (lf 981884783653765174) (lf 6272586620770541846548) (lf 1335435)) (node (lf 94569476931722) (lf 94565114003500) (lf 94569476931722) (lf 94569476931722)) (node (lf 51133264076869) (lf 1008911876761583680) (lf 51133264076869) (lf 51133264076869)) (node (lf 14093884496544902529086) (lf 1130514567479771162) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1187979) (lf 109960223178824) (lf 7969786158045244817434) (lf 1187979)) (node (lf 1499191) (lf 109959619084340) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 14630600794) (lf 6241869909) (lf 6241869909)) (node (lf 3178801) (lf 134702523826218) (lf 3178801) (lf 3178801))) (node (node (lf 14564139159) (lf 119855828156506) (lf 7969786166841337839658) (lf 14564139159)) (node (lf 175926223028272) (lf 9150485880549023481910) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720846502) (lf 1026943868799320160) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 6124985639985762959368) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 1026906483658801180) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 1008922871206674490) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056419) (lf 1130493675819008012) (lf 2056419) (lf 2056419)) (node (lf 1116978478823964700) (lf 7305793433487435923464) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 4630814725) (lf 100064887291958) (lf 6494001592850987663380) (lf 4630814725)) (node (lf 11068532859376786243596) (lf 136350985551916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002017000365523092) (lf 125357748158536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 138001863180320) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 14630871130) (lf 101166478606368) (lf 3288604689)) (node (lf 135802102669479) (lf 116556688949300) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008928926708908190) (lf 1032298) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506491) (lf 134702926594110) (lf 3506491) (lf 3506491))) (node (node (lf 85231410240267290920763402) (lf 1117018061242564708) (lf 882809992917844030) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 1035927976699150390) (lf 13356277955) (lf 13356277955)) (node (lf 61030211084331) (lf 134701181263908) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391859) (lf 6493947543058389352456) (lf 3391859) (lf 3391859))) (node (node (lf 11476983971) (lf 900805695837372444) (lf 11476983971) (lf 11476983971)) (node (lf 119310502109321) (lf 123152416636986) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523817079) (lf 1103472078591655956) (lf 8523817079) (lf 8523817079)) (node (lf 1008900880973791243) (lf 6493920523659648335884) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 1122439) (lf 126452897726522) (lf 828753600967917590) (lf 1122439)) (node (lf 8707709976289488437388) (lf 1116987273641803820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769417) (lf 1117002666804428872) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277077) (lf 1130500274499485732) (lf 3277077) (lf 3277077))) (node (node (lf 10403111059) (lf 116557292945492) (lf 7305703376888051138596) (lf 10403111059)) (node (lf 16711622839) (lf 126452293746740) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 1008922873220038740) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 138003609010238) (lf 3342661) (lf 3342661))) (node (node (lf 15944730714125) (lf 136348771008632) (lf 8781541996272953114686) (lf 15944730714125)) (node (lf 125907571876035) (lf 1035927976967716918) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941677) (lf 134699301470216) (lf 1941677) (lf 1941677)) (node (lf 3473789) (lf 7305649318299359805448) (lf 3473789) (lf 3473789))) (node (node (lf 1026915284114751620) (lf 85769021210652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 8265042170506912530496) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583256) (lf 134700240994326) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 109955995041803) (lf 7305604284502109274124) (lf 109955995041803) (lf 109955995041803))))) (node (node (node (node (lf 548899) (lf 8456142859) (lf 7969759128750899150860) (lf 548899)) (node (lf 401445) (lf 900814488306352172) (lf 401445) (lf 401445)) (node (lf 1728595) (lf 981890277923536960) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 137999044313114) (lf 2007277) (lf 2007277))) (node (node (lf 9887580933094851559428) (lf 1026926274868150283) (lf 909811792090497050) (lf 9887580933094851559428)) (node (lf 1466419) (lf 1035933474257109044) (lf 1466419) (lf 1466419)) (node (lf 122610379350227) (lf 126458065109076) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211559) (lf 1130507971215212582) (lf 3211559) (lf 3211559))) (node (node (lf 10256777031044682629126) (lf 7114244107) (lf 1071957877524906022) (lf 10256777031044682629126)) (node (lf 69823216705591) (lf 8043645207327418089526) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 1117019159478976598) (lf 1892455) (lf 1892455)) (node (lf 3227993) (lf 5460866824533992112136) (lf 3227993) (lf 3227993))) (node (node (lf 2214846487) (lf 7084369465202851627036) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 1117002666804314170) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811059) (lf 1130522262853320712) (lf 811059) (lf 811059)) (node (lf 10470121500) (lf 7305703361494888349704) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1597603) (lf 1026920777309929483) (lf 7305604288900155785236) (lf 1597603)) (node (lf 26941055131661) (lf 109962706092076) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632900) (lf 1026926275271098432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3219847) (lf 134701180551200) (lf 3219847) (lf 3219847))) (node (node (lf 1302667) (lf 1026930675263766600) (lf 972878684917268506) (lf 1302667)) (node (lf 34638307581975) (lf 15033172020) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 126458870415456) (lf 6241820701) (lf 6241820701)) (node (lf 3424565) (lf 1130514568553513002) (lf 3424565) (lf 3424565))) (node (node (lf 14564139145) (lf 1035951068658057312) (lf 122058140106794) (lf 14564139145)) (node (lf 106115691421873) (lf 123157516910646) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870067985174806694) (lf 1117015861346893920) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539301) (lf 5682272789415183171592) (lf 3539301) (lf 3539301))) (node (node (lf 10625756967207516225564) (lf 85770363158556) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5973286981) (lf 116556688949306) (lf 5973286981) (lf 5973286981)) (node (lf 1859763) (lf 134702523580428) (lf 1859763) (lf 1859763)) (node (lf 94561490010123) (lf 7969885227341442498568) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 13221568645) (lf 109955995090955) (lf 7969885233938512265236) (lf 13221568645)) (node (lf 130303739125901) (lf 8486457131592242069548) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104419557713788998) (lf 13422805064) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3178765) (lf 138002265882656) (lf 3178765) (lf 3178765))) (node (node (lf 11879456905) (lf 15301640203) (lf 6272640672762163413028) (lf 11879456905)) (node (lf 100617327796375) (lf 126450683002932) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555800609) (lf 1035944469373567060) (lf 53332555800609) (lf 53332555800609)) (node (lf 3350935) (lf 138001998348358) (lf 3350935) (lf 3350935))) (node (node (lf 87421711769747) (lf 126453166194790) (lf 122058542874686) (lf 87421711769747)) (node (lf 13624729795) (lf 8265123229802647207990) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 138001460928574) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 7969687068957837836296) (lf 3375481) (lf 3375481))) (node (node (lf 15235113123) (lf 125354795368476) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 125351439925306) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523800679) (lf 1130496974890811412) (lf 8523800679) (lf 8523800679)) (node (lf 1035922481624170540) (lf 7305577262904345001996) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1122313) (lf 7114014731) (lf 7010555464011580047382) (lf 1122313)) (node (lf 7449485359) (lf 100061329932340) (lf 7449485359) (lf 7449485359)) (node (lf 15101272277) (lf 8486511190180933402696) (lf 15101272277) (lf 15101272277)) (node (lf 3277079) (lf 1130507971080994852) (lf 3277079) (lf 3277079))) (node (node (lf 7748434236364146507923) (lf 1008922873824018516) (lf 891813892295540772) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 864791188308705334) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 1026937271729553492) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 1103500669115629636) (lf 3260743) (lf 3260743))) (node (node (lf 10478164980977407000588) (lf 774704904928591900) (lf 8781623061066245931070) (lf 10478164980977407000588)) (node (lf 125907571875973) (lf 100064014712886) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438324303) (lf 1103473177297993736) (lf 69826438324303) (lf 69826438324303)) (node (lf 3383707) (lf 828753600028393480) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 8486484144393913319452) (lf 1368103) (lf 1368103)) (node (lf 1827023) (lf 9150485886046581620800) (lf 1827023) (lf 1827023)) (node (lf 1121531563521802424) (lf 1103473178237517846) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 1138740) (lf 738667307118886924) (lf 1138740) (lf 1138740))))) (node (node (node (node (lf 1204357) (lf 864791188308672523) (lf 7453340366678639755276) (lf 1204357)) (node (lf 58827831877675) (lf 1116987273641361452) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151123) (lf 1116998268757917760) (lf 5839151123) (lf 5839151123)) (node (lf 1941693) (lf 765696606900404250) (lf 1941693) (lf 1941693))) (node (node (lf 6346382602072256233604) (lf 105560230330379) (lf 7305649328194964455450) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 13422362676) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 14630469718) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 1103492970520854566) (lf 3244331) (lf 3244331))) (node (node (lf 12282159251) (lf 8456421387) (lf 8781505954281794551846) (lf 12282159251)) (node (lf 106115691372703) (lf 864791191127326774) (lf 106115691372703) (lf 106115691372703)) (node (lf 6912794663) (lf 136347898544214) (lf 6912794663) (lf 6912794663)) (node (lf 3440987) (lf 6272523563778688778248) (lf 3440987) (lf 3440987))) (node (node (lf 4228112407) (lf 8043600157037493141532) (lf 4228112407) (lf 4228112407)) (node (lf 927851487757353094) (lf 14630469690) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056437) (lf 1130534357481406472) (lf 2056437) (lf 2056437)) (node (lf 1008892084880637963) (lf 855785093397463048) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1409359877) (lf 100062672109575) (lf 747678904554356756) (lf 1409359877)) (node (lf 26941055082509) (lf 9150485875051465343020) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400518164) (lf 1035933475868033088) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3285391) (lf 134701583253536) (lf 3285391) (lf 3285391))) (node (node (lf 1695903) (lf 109960491778120) (lf 7969885237237047148570) (lf 1695903)) (node (lf 11437512780695877238806) (lf 16643981364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 126459138850916) (lf 15101305045) (lf 15101305045)) (node (lf 3359031) (lf 138001058758704) (lf 3359031) (lf 3359031))) (node (node (lf 972878684649324680) (lf 1117015860944044043) (lf 855785096081817648) (lf 972878684649324680)) (node (lf 106115624304824) (lf 136351656640566) (lf 106115624304824) (lf 106115624304824)) (node (lf 991335) (lf 1117018059967381604) (lf 991335) (lf 991335)) (node (lf 3457387) (lf 7010438362724686807048) (lf 3457387) (lf 3457387))) (node (node (lf 1335331) (lf 8486367050803601473564) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 136347495612474) (lf 13490512069) (lf 13490512069)) (node (lf 991349) (lf 1130512367516958732) (lf 991349) (lf 991349)) (node (lf 94567328596012) (lf 999917873659576328) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 11074183301) (lf 116557292929082) (lf 6493947550754970746902) (lf 11074183301)) (node (lf 130304007577741) (lf 1116987273641639980) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106603593) (lf 8486457146985404858440) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 16846143520) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 15436177510) (lf 7969741127546529169444) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1026940568519524404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401323098144) (lf 8412697198885266473044) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3473729) (lf 16846143672) (lf 3473729) (lf 3473729))) (node (node (lf 711654513434574986) (lf 126453166358630) (lf 1071965575314260038) (lf 711654513434574986)) (node (lf 15235375299) (lf 8412724203990356328502) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261412394) (lf 1103458883646619656) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506553) (lf 891787497707929608) (lf 3506553) (lf 3506553))) (node (node (lf 3557138469) (lf 10470015004) (lf 3557138469) (lf 3557138469)) (node (lf 99740291233317385788735498) (lf 1117019159478976570) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798647) (lf 1130507970007253012) (lf 7986798647) (lf 7986798647)) (node (lf 94566456066059) (lf 8781316788803793485836) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 900799099506311300) (lf 9060728890) (lf 909828289865531414) (lf 900799099506311300)) (node (lf 4228243495) (lf 109955995090996) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930377) (lf 8486529204579442917448) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195163) (lf 1103492970386636836) (lf 3195163) (lf 3195163))) (node (node (lf 46732801122309) (lf 1035944471856726100) (lf 999892586905026598) (lf 46732801122309)) (node (lf 11585104749883086422042) (lf 100061329965110) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6778806341) (lf 1117009264277127252) (lf 6778806341) (lf 6778806341)) (node (lf 3195211) (lf 134705074192454) (lf 3195211) (lf 3195211))) (node (node (lf 103914386186381) (lf 900805692213329948) (lf 999917877820325958) (lf 103914386186381)) (node (lf 1026930679425286276) (lf 954868679756480570) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040902862) (lf 1130500272620437512) (lf 16040902862) (lf 16040902862)) (node (lf 3539327) (lf 7453232278088559411208) (lf 3539327) (lf 3539327))) (node (node (lf 127005875298467) (lf 1008892086894460956) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 119859653066816) (lf 16040714443) (lf 16040714443)) (node (lf 1040507) (lf 134702523662358) (lf 1040507) (lf 1040507)) (node (lf 5771788299) (lf 855760899175350284) (lf 5771788299) (lf 5771788299)))))) (node (node (node (node (node (lf 286725) (lf 125353654517812) (lf 6272631652368769122316) (lf 286725)) (node (lf 3288653861) (lf 1035913683316555804) (lf 3288653861) (lf 3288653861)) (node (lf 1695945) (lf 136352327729216) (lf 1695945) (lf 1695945)) (node (lf 1007725) (lf 1130512368188047382) (lf 1007725) (lf 1007725))) (node (node (lf 614411) (lf 12885426187) (lf 738675003700281370) (lf 614411)) (node (lf 4362477613) (lf 7114014772) (lf 4362477613) (lf 4362477613)) (node (lf 1794139) (lf 1117002666804592712) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 1103512761596231716) (lf 3490077) (lf 3490077))) (node (node (lf 10537312389) (lf 116556688949259) (lf 999895885439959078) (lf 10537312389)) (node (lf 1564735) (lf 100062672142390) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 1035951066443415638) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 1130522267282505802) (lf 3391829) (lf 3391829))) (node (node (lf 990878240020267148) (lf 1008892084880834588) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 47834058006599) (lf 1035933474257109050) (lf 47834058006599) (lf 47834058006599)) (node (lf 974965) (lf 1103489669972656136) (lf 974965) (lf 974965)) (node (lf 85765396856843) (lf 7010528434717234380808) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1335431) (lf 954863185889493046) (lf 5682272796012252938260) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 864785690750566444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569875) (lf 981890280339488832) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529086) (lf 1130507970409906202) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 647199) (lf 13422878792) (lf 828755800259641370) (lf 647199)) (node (lf 1387172460461703188) (lf 1035937872303685684) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956382669815962) (lf 123159932829786) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457325) (lf 1103512761730449446) (lf 3457325) (lf 3457325))) (node (node (lf 14563860629) (lf 1035947770391609434) (lf 999917875672842278) (lf 14563860629)) (node (lf 12819284126) (lf 8265042165009354391606) (lf 12819284126) (lf 12819284126)) (node (lf 135805726941351) (lf 119855224012890) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408225) (lf 999876092217098248) (lf 3408225) (lf 3408225))) (node (node (lf 14966579351) (lf 819740902544556060) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 16643981370) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 134699569905676) (lf 2023651) (lf 2023651)) (node (lf 85769020735499) (lf 7453340364479616499720) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 4630618117) (lf 1116992772475125814) (lf 891794094777696276) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 125355869110316) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834406084) (lf 13422477384) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3547567) (lf 134702925594656) (lf 3547567) (lf 3547567))) (node (node (lf 3288473613) (lf 14228217940) (lf 855775192826560544) (lf 3288473613)) (node (lf 105015777091735) (lf 1026937269984591924) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269373646) (lf 136354877866086) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391803) (lf 134705074012208) (lf 3391803) (lf 3391803))) (node (node (lf 50029725442067) (lf 125351439925259) (lf 7969885249331675054128) (lf 50029725442067)) (node (lf 4765294659) (lf 954863183674900534) (lf 4765294659) (lf 4765294659)) (node (lf 991305) (lf 137998776573974) (lf 991305) (lf 991305)) (node (lf 3342703) (lf 6051225685288554807304) (lf 3342703) (lf 3342703))) (node (node (lf 11476967587) (lf 8412616103305648078876) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125705) (lf 1117012562409111610) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007269) (lf 1130485979774369812) (lf 2007269) (lf 2007269)) (node (lf 954857684640038923) (lf 6051198665889813790732) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 188423) (lf 119852807700491) (lf 122055857274902) (lf 188423)) (node (lf 8707655931444491223180) (lf 9150611975841031946284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287332425) (lf 1026930672914841672) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 1103475378200330276) (lf 3326223) (lf 3326223))) (node (node (lf 10403094675) (lf 16643981323) (lf 7969759141945038684196) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1035953265466703924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 8486511196778003169364) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 1130514569895690302) (lf 3195205) (lf 3195205))) (node (node (lf 1286173) (lf 8456585227) (lf 7969876249829001691198) (lf 1286173)) (node (lf 11953940559313576148996) (lf 8486529194683838267446) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742765) (lf 1130485978969063432) (lf 7315742765) (lf 7315742765)) (node (lf 3391869) (lf 6493992579054663139336) (lf 3391869) (lf 3391869))) (node (node (lf 125905692565637) (lf 981870486714236956) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 109964048269376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136356019617974) (lf 138003608666132) (lf 136356019617974) (lf 136356019617974)) (node (lf 9328607284) (lf 828747003226963980) (lf 9328607284) (lf 9328607284))))) (node (node (node (node (lf 548875) (lf 136347495333899) (lf 7305658327697637818380) (lf 548875)) (node (lf 401447) (lf 85770363551772) (lf 401447) (lf 401447)) (node (lf 1646737) (lf 8486457142587358347328) (lf 1646737) (lf 1646737)) (node (lf 2056429) (lf 134705073799190) (lf 2056429) (lf 2056429))) (node (node (lf 1663115) (lf 105558888153099) (lf 855768595756744730) (lf 1663115)) (node (lf 11879686289) (lf 954868679756480564) (lf 11879686289) (lf 11879686289)) (node (lf 12765696388745191374874) (lf 119860995244116) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3244321) (lf 1130500274633703462) (lf 3244321) (lf 3244321))) (node (node (lf 954848892909928580) (lf 123151745466379) (lf 909828290939273254) (lf 954848892909928580)) (node (lf 69823350956087) (lf 105565330604086) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099004218327990436) (lf 1035953265466703958) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359063) (lf 1103512765085892696) (lf 3359063) (lf 3359063))) (node (node (lf 990895282651824268) (lf 1116978477548339228) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98530627489893313900199942) (lf 1026930672914726970) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 1103492968507588616) (lf 974899) (lf 974899)) (node (lf 864776894657298443) (lf 828759097586614280) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1597579) (lf 1008906381149601846) (lf 828747003763834900) (lf 1597579)) (node (lf 11476942986) (lf 1116987273641410604) (lf 11476942986) (lf 11476942986)) (node (lf 51133264076821) (lf 9150593972437638709312) (lf 51133264076821) (lf 51133264076821)) (node (lf 3162371) (lf 1130522264061280282) (lf 3162371) (lf 3162371))) (node (node (lf 1187975) (lf 981894678989979720) (lf 855785094605422618) (lf 1187975)) (node (lf 34638307680295) (lf 14227767348) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869853) (lf 136354072559706) (lf 6241869853) (lf 6241869853)) (node (lf 3309873) (lf 138001058709546) (lf 3309873) (lf 3309873))) (node (node (lf 12416360585) (lf 119855223881739) (lf 855785095679164458) (lf 12416360585)) (node (lf 175926223028256) (lf 900819989488533558) (lf 175926223028256) (lf 175926223028256)) (node (lf 1071983720075411622) (lf 9150621011627589025888) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391845) (lf 6493920521460625080328) (lf 3391845) (lf 3391845))) (node (node (lf 53330676293649) (lf 1035913683047759900) (lf 53330676293649) (lf 53330676293649)) (node (lf 5973286983) (lf 1026937269984591930) (lf 5973286983) (lf 5973286983)) (node (lf 2056403) (lf 1103473177566429196) (lf 2056403) (lf 2056403)) (node (lf 85770967695388) (lf 7969876220142187741192) (lf 85770967695388) (lf 85770967695388)))) (node (node (node (lf 9463472261) (lf 105557411708939) (lf 828753600833699860) (lf 9463472261)) (node (lf 97318390292645) (lf 11543756844) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834291348) (lf 126457259802696) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227913) (lf 134703462531104) (lf 3227913) (lf 3227913))) (node (node (lf 9731940489) (lf 15033491552) (lf 855780690384781344) (lf 9731940489)) (node (lf 135802102669463) (lf 119852807929908) (lf 135802102669463) (lf 135802102669463)) (node (lf 123160269275294) (lf 16644030584) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522875) (lf 138001461477438) (lf 3522875) (lf 3522875))) (node (node (lf 85232590831888008332066826) (lf 125353386295396) (lf 891817192172601406) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 100062672371766) (lf 13624713411) (lf 13624713411)) (node (lf 59930564976683) (lf 137999850315814) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424627) (lf 828747002958528520) (lf 3424627) (lf 3424627))) (node (node (lf 12013854883) (lf 116558702215196) (lf 12013854883) (lf 12013854883)) (node (lf 14564270217) (lf 1117015860944044090) (lf 14564270217) (lf 14564270217)) (node (lf 8121147495) (lf 1130493676355878932) (lf 8121147495) (lf 8121147495)) (node (lf 1026915279751708683) (lf 828743704692031500) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1237127) (lf 126453166161978) (lf 7010510428015306260502) (lf 1237127)) (node (lf 3288719403) (lf 94566456573996) (lf 3288719403) (lf 3288719403)) (node (lf 12691792317210438565960) (lf 9150566955237920948296) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162391) (lf 134702523777060) (lf 3162391) (lf 3162391))) (node (node (lf 12013723795) (lf 116554004594699) (lf 7969786163542802956324) (lf 12013723795)) (node (lf 16711688377) (lf 136347495776308) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 8486529211176512684116) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 1130534361105285182) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 774704901304713244) (lf 7969903271426765963326) (lf 18143888187405)) (node (lf 125908377182403) (lf 9150620988537844842550) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676909) (lf 137997836353544) (lf 15906676909) (lf 15906676909)) (node (lf 3506557) (lf 999889286356828168) (lf 3506557) (lf 3506557))) (node (node (lf 125355399856260) (lf 1116978477548617756) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 8412616123096857378880) (lf 7449731143) (lf 7449731143)) (node (lf 136905775325369) (lf 137998775877654) (lf 136905775325369) (lf 136905775325369)) (node (lf 109960491499572) (lf 7453178237092054122508) (lf 109960491499572) (lf 109960491499572))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329164340) (lf 999892585160196108) (lf 77978150488493595035746308)) (node (lf 303113) (lf 11543150636) (lf 303113) (lf 303113)) (node (lf 5839167571) (lf 1008911876090413120) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 1103472078994309146) (lf 2007261) (lf 2007261))) (node (node (lf 9887652990688889487364) (lf 1026926277485690944) (lf 972862187813208090) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 105560230330420) (lf 3691421747) (lf 3691421747)) (node (lf 122610379350219) (lf 14227947604) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227943) (lf 1103489671985922086) (lf 3227943) (lf 3227943))) (node (node (lf 10256777044239291965446) (lf 9329000534) (lf 7305766428382346068006) (lf 10256777044239291965446)) (node (lf 69823216705583) (lf 8265006136212335362102) (lf 69823216705583) (lf 69823216705583)) (node (lf 7449927779) (lf 126452293746774) (lf 7449927779) (lf 7449927779)) (node (lf 3277145) (lf 5682227753418909384712) (lf 3277145) (lf 3277145))) (node (node (lf 4228128799) (lf 7379517370382741323804) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 109959619084346) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 679987) (lf 134705073684488) (lf 679987) (lf 679987)) (node (lf 954848892238331932) (lf 7453277314084833198088) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 7158066364012550996100) (lf 1026920779927552054) (lf 7453178241490100633620) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 7822320301741961707564) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 1026926276613275712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227907) (lf 137999715434528) (lf 3227907) (lf 3227907))) (node (node (lf 1695883) (lf 1026930672914726923) (lf 122058139975706) (lf 1695883)) (node (lf 65425170161687) (lf 15301640244) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305051) (lf 15033253984) (lf 15101305051) (lf 15101305051)) (node (lf 3473717) (lf 1103500667370799146) (lf 3473717) (lf 3473717))) (node (node (lf 101165137297544) (lf 123152416636939) (lf 7453340383171314171946) (lf 101165137297544)) (node (lf 106115691389105) (lf 125356540198966) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040457) (lf 1035953265735155812) (lf 6913040457) (lf 6913040457)) (node (lf 3309929) (lf 6051207670890045292552) (lf 3309929) (lf 3309929))) (node (node (lf 87046201075363972919820304) (lf 7379562406379015110684) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166948361) (lf 123151745466426) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728691) (lf 1130507969470382092) (lf 1728691) (lf 1728691)) (node (lf 94567328546860) (lf 999907978054778888) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 10000375941) (lf 1105978) (lf 999907978860085268) (lf 10000375941)) (node (lf 103915728511141) (lf 9150539918246993887276) (lf 103915728511141) (lf 103915728511141)) (node (lf 12618104419557713788950) (lf 954873077937373256) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195149) (lf 134704670638112) (lf 3195149) (lf 3195149))) (node (node (lf 1187977) (lf 15301959780) (lf 6494001601647080685604) (lf 1187977)) (node (lf 105015642742935) (lf 136347495612468) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556802136) (lf 116555346788436) (lf 193520556802136) (lf 193520556802136)) (node (lf 3375425) (lf 138002266783818) (lf 3375425) (lf 3375425))) (node (node (lf 120407194837147) (lf 1117019160485757030) (lf 1071961177267748926) (lf 120407194837147)) (node (lf 14161600707) (lf 8412697182392592056374) (lf 14161600707) (lf 14161600707)) (node (lf 58830516477995) (lf 138002266234954) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408249) (lf 747672307484590088) (lf 3408249) (lf 3408249))) (node (node (lf 8338730055520019054755) (lf 126454307012636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 1117018059967332410) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523800663) (lf 1103478675661520916) (lf 8523800663) (lf 8523800663)) (node (lf 94567328989228) (lf 7453151215494289850380) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 9740205138888510980100) (lf 9329000506) (lf 7305703369191469744150) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 981884780365135924) (lf 3154468903) (lf 3154468903)) (node (lf 136903762026697) (lf 1008916274808094792) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293463) (lf 1103489671851704356) (lf 3293463) (lf 3293463))) (node (node (lf 1220629) (lf 1026937269984591883) (lf 8781505953182282924068) (lf 1220629)) (node (lf 11585104751532957909034) (lf 900819985864540214) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007331) (lf 1035944470984310868) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 138003609059396) (lf 3293511) (lf 3293511))) (node (node (lf 10478164982626875768844) (lf 9150359765465805717532) (lf 1071978769856446526) (lf 10478164982626875768844)) (node (lf 125908377182341) (lf 1116992771602710582) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324271) (lf 1130494775062216712) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408255) (lf 7010510420318724866056) (lf 3408255) (lf 3408255))) (node (node (lf 6912663591) (lf 9150566931048665137180) (lf 6912663591) (lf 6912663591)) (node (lf 1958095) (lf 900825487046672448) (lf 1958095) (lf 1958095)) (node (lf 1121531563521802424) (lf 1130494776001740822) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 116557292929076) (lf 747674506507845644) (lf 116557292929076) (lf 116557292929076))))) (node (node (node (node (lf 1335429) (lf 900819990092513334) (lf 7305793435686459179020) (lf 1335429)) (node (lf 58827831894059) (lf 100067101294636) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698586323) (lf 105561572687936) (lf 14698586323) (lf 14698586323)) (node (lf 1810621) (lf 1130496975293464602) (lf 1810621) (lf 1810621))) (node (node (lf 702640716170477700) (lf 1116998269764829248) (lf 6272640667264605274138) (lf 702640716170477700)) (node (lf 12282388643) (lf 954873077803057204) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675210) (lf 15033172054) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260715) (lf 1130514568285077542) (lf 3260715) (lf 3260715))) (node (node (lf 12282224791) (lf 1008926169741606923) (lf 7453376409769309945894) (lf 12282224791)) (node (lf 105565935550622) (lf 9150449851752004452406) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029808365639) (lf 9150593986731289870426) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490139) (lf 6493884492663606050824) (lf 3490139) (lf 3490139))) (node (node (lf 10671579287) (lf 8412535038512355262492) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 15033172026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007267) (lf 1103463281961631756) (lf 2007267) (lf 2007267)) (node (lf 1026906483658555403) (lf 972878683709308936) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 2483101701) (lf 100064618692662) (lf 765693303332274196) (lf 2483101701)) (node (lf 59926672416805) (lf 900814491930394668) (lf 59926672416805) (lf 59926672416805)) (node (lf 117112149942421) (lf 1116998268758081600) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 138000118136864) (lf 3318163) (lf 3318163))) (node (node (lf 927828394321723526) (lf 1117002667811340360) (lf 999917874867535898) (lf 927828394321723526)) (node (lf 105015777091763) (lf 1032244) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101304989) (lf 15301689444) (lf 15101304989) (lf 15101304989)) (node (lf 3408183) (lf 1130507971886301232) (lf 3408183) (lf 3408183))) (node (node (lf 118759605059720) (lf 123154363039840) (lf 972878686393663536) (lf 118759605059720)) (node (lf 106115624304816) (lf 12214845494) (lf 106115624304816) (lf 106115624304816)) (node (lf 843849) (lf 125352782151780) (lf 843849) (lf 843849)) (node (lf 3539307) (lf 7305586267904576503816) (lf 3539307) (lf 3539307))) (node (node (lf 2617548835) (lf 864776897476165660) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125765) (lf 8456421434) (lf 119310502125765) (lf 119310502125765)) (node (lf 958565) (lf 1130514566540247052) (lf 958565) (lf 958565)) (node (lf 864785690750451723) (lf 1071978766232567816) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 13221666949) (lf 116553870163979) (lf 828747003898052630) (lf 13221666949)) (node (lf 103915460010125) (lf 8412724198492798189612) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882133) (lf 954873079279550536) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 134706147213344) (lf 3211535) (lf 3211535))) (node (node (lf 1812111379) (lf 868363) (lf 999890387747520548) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1035947767908483124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321437) (lf 8486484175180238897236) (lf 15101321437) (lf 15101321437)) (node (lf 3506497) (lf 134706147819630) (lf 3506497) (lf 3506497))) (node (node (lf 8043492070650799079562) (lf 136348502524010) (lf 122059348181066) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 8486511180285328752694) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288167125515646877738) (lf 1130480481410842632) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539321) (lf 972852292208558088) (lf 3539321) (lf 3539321))) (node (node (lf 6778363941) (lf 954848888681562140) (lf 6778363941) (lf 6778363941)) (node (lf 981897982089117834) (lf 126452293746746) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986667575) (lf 1103489670777962516) (lf 7986667575) (lf 7986667575)) (node (lf 94567329153068) (lf 5682272791614206427148) (lf 94567329153068) (lf 94567329153068)))) (node (node (node (lf 1138699) (lf 8456192011) (lf 122058139942934) (lf 1138699)) (node (lf 7449468967) (lf 475188) (lf 7449468967) (lf 7449468967)) (node (lf 15101272265) (lf 9150611991234194735176) (lf 15101272265) (lf 15101272265)) (node (lf 3244315) (lf 1130514568150859812) (lf 3244315) (lf 3244315))) (node (node (lf 10182981046450943836164) (lf 116557561544788) (lf 828759099599880230) (lf 10182981046450943836164)) (node (lf 12953559213) (lf 981884780365168694) (lf 12953559213) (lf 12953559213)) (node (lf 59930162520133) (lf 1008926169741606998) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260747) (lf 138003609075782) (lf 3260747) (lf 3260747))) (node (node (lf 121506572230797) (lf 10469408796) (lf 999917878088761418) (lf 121506572230797)) (node (lf 8412670170696942895236) (lf 105558888153146) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958125) (lf 134702523547656) (lf 1958125) (lf 1958125)) (node (lf 85771235328007) (lf 7969741112153366380552) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 100066766635142) (lf 8486529180390187106332) (lf 100066766635142) (lf 100066766635142)) (node (lf 14966972615) (lf 123158187999296) (lf 14966972615) (lf 14966972615)) (node (lf 1007723) (lf 138001058545686) (lf 1007723) (lf 1007723)) (node (lf 119855827861556) (lf 882782497342226444) (lf 119855827861556) (lf 119855827861556)))))) (node (node (node (node (node (lf 548869) (lf 126453166161972) (lf 7969732107153134878732) (lf 548869)) (node (lf 2617548809) (lf 9150620974244193681436) (lf 2617548809) (lf 2617548809)) (node (lf 1843407) (lf 954868679890862144) (lf 1843407) (lf 1843407)) (node (lf 958573) (lf 1130514567211335702) (lf 958573) (lf 958573))) (node (node (lf 1155211) (lf 12886040640) (lf 747682203089240090) (lf 1155211)) (node (lf 11215908654132681342992) (lf 136347495383092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51133398212635) (lf 109959619362888) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522845) (lf 1130534359360454692) (lf 3522845) (lf 3522845))) (node (node (lf 14295474325) (lf 119855827861590) (lf 855785095410728998) (lf 14295474325)) (node (lf 35738356244535) (lf 1116992771199549494) (lf 35738356244535) (lf 35738356244535)) (node (lf 130307497435301) (lf 123152416637014) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424597) (lf 138003609108554) (lf 3424597) (lf 3424597))) (node (node (lf 990895282651873428) (lf 1026906483658752028) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 56630687899719) (lf 105560230330426) (lf 56630687899719) (lf 56630687899719)) (node (lf 958563) (lf 1130511267736879112) (lf 958563) (lf 958563)) (node (lf 85771235524636) (lf 7305676339897124077576) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1597575) (lf 100064618528822) (lf 6051225691885624573972) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 11543199788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981901281160872082) (lf 8412724209487914467392) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1720444884832141374) (lf 1130511268944838682) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 647215) (lf 954873081225707592) (lf 7010528444612839030810) (lf 647215)) (node (lf 11363716796102272647188) (lf 109958276907060) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810525) (lf 125358956118106) (lf 1810525) (lf 1810525)) (node (lf 3506477) (lf 1130534359494672422) (lf 3506477) (lf 3506477))) (node (node (lf 12416376969) (lf 119856096428122) (lf 7010555475006696325162) (lf 12416376969)) (node (lf 1581121) (lf 8486403093894271664182) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 8486529217773582450784) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 5682263782215928414216) (lf 3440993) (lf 3440993))) (node (node (lf 14966841503) (lf 864776894657544220) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 1032250) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023635) (lf 137998104789004) (lf 2023635) (lf 2023635)) (node (lf 85771235967004) (lf 999903580008202248) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 2483200005) (lf 100064618856502) (lf 909808493555613716) (lf 2483200005)) (node (lf 11068532859376786292748) (lf 126455380754476) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9003002018649834406036) (lf 119860189937736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3383707) (lf 138001460477984) (lf 3383707) (lf 3383707))) (node (node (lf 2214731785) (lf 1106006) (lf 891803990382395424) (lf 2214731785)) (node (lf 135802505339063) (lf 1035944469373550644) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008928926708908190) (lf 15436071014) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440955) (lf 138003608895536) (lf 3440955) (lf 3440955))) (node (node (lf 50031738724379) (lf 125353654567012) (lf 999907980739133488) (lf 50031738724379)) (node (lf 5033730115) (lf 954863185017077814) (lf 5033730115) (lf 5033730115)) (node (lf 1621361843396968520) (lf 137999045009434) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3482023) (lf 6125012661583527231496) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 8486403079600620503068) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 119855223881786) (lf 14564270277) (lf 14564270277)) (node (lf 2007253) (lf 1130488178797658132) (lf 2007253) (lf 2007253)) (node (lf 94563771711499) (lf 6124985642184786214924) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 319495) (lf 125351036928011) (lf 6272631657866327261206) (lf 319495)) (node (lf 8707709976289488486540) (lf 1026915281496997932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769429) (lf 1035937872303800392) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 1130496975964553252) (lf 3195157) (lf 3195157))) (node (node (lf 12013707411) (lf 16644137080) (lf 828759099465662500) (lf 12013707411)) (node (lf 12953526455) (lf 1117018059967332404) (lf 12953526455) (lf 12953526455)) (node (lf 6913040483) (lf 1008922871877861460) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 1103500668712976446) (lf 3227973) (lf 3227973))) (node (node (lf 18143888236565) (lf 9329164394) (lf 7969885257028256448574) (lf 18143888236565)) (node (lf 97926681115941660810297348) (lf 1026920777712959542) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693613) (lf 1103466580228128776) (lf 7315693613) (lf 7315693613)) (node (lf 3416479) (lf 828752500516749320) (lf 3416479) (lf 3416479))) (node (node (lf 94569074278532) (lf 1008892084881113116) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 7822320312737077985344) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 1130534358286712852) (lf 2039929) (lf 2039929)) (node (lf 105557411659787) (lf 7010456379322219577356) (lf 105557411659787) (lf 105557411659787))))) (node (node (node (node (lf 286739) (lf 136348770959412) (lf 828755799320117260) (lf 286739)) (node (lf 319497) (lf 1116978477951549468) (lf 319497) (lf 319497)) (node (lf 1843345) (lf 954868681233039424) (lf 1843345) (lf 1843345)) (node (lf 2056413) (lf 138003608682518) (lf 2056413) (lf 2056413))) (node (node (lf 1155085) (lf 1008911878707740736) (lf 882790193923620890) (lf 1155085)) (node (lf 12953460881) (lf 105558888153140) (lf 12953460881) (lf 12953460881)) (node (lf 12765696388745191309338) (lf 123159530176596) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3277089) (lf 134702523793446) (lf 3277089) (lf 3277089))) (node (node (lf 1237015) (lf 125353654517846) (lf 972878685722574886) (lf 1237015)) (node (lf 69823350956079) (lf 7822284278442500816950) (lf 69823350956079) (lf 69823350956079)) (node (lf 9003074083391570215076) (lf 1117018059967332438) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424599) (lf 1130534362850115672) (lf 3424599) (lf 3424599))) (node (node (lf 1302559) (lf 85770363109404) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 1035937872303685690) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007699) (lf 1130514566271811592) (lf 1007699) (lf 1007699)) (node (lf 10470088732) (lf 7010555456314998652936) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1335443) (lf 1008906378532012043) (lf 7010456383720266088468) (lf 1335443)) (node (lf 1417261) (lf 105564659515436) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 1008911878103760960) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 138003608715290) (lf 3187075) (lf 3187075))) (node (node (lf 1302673) (lf 981894679258415176) (lf 891813891624452122) (lf 1302673)) (node (lf 34638307680279) (lf 704564) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321749) (lf 14630764634) (lf 6510321749) (lf 6510321749)) (node (lf 3375413) (lf 1130507971483648042) (lf 3375413) (lf 3375413))) (node (node (lf 14563844233) (lf 119856096591962) (lf 909828291207708714) (lf 14563844233)) (node (lf 175926222913568) (lf 116560447045686) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108012517094375590) (lf 1035951068054077536) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424613) (lf 7305577260705321746440) (lf 3424613) (lf 3424613))) (node (node (lf 10625612834976808796176) (lf 85769020981276) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964745) (lf 116555346772026) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056371) (lf 1130494775330652172) (lf 2056371) (lf 2056371)) (node (lf 85770362912779) (lf 999906878543134728) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 10000343173) (lf 105562444922938) (lf 999890386673778708) (lf 10000343173)) (node (lf 97318390292621) (lf 954857684774584364) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 13422641224) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260681) (lf 138001997414432) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 15033524320) (lf 122059078811680) (lf 11879456909)) (node (lf 105015642841255) (lf 123151745466420) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610177917086) (lf 1008922871206690900) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244351) (lf 134703329247300) (lf 3244351) (lf 3244351))) (node (node (lf 85232590957989897477251082) (lf 125352782102539) (lf 909831590682116158) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 1116992771199778870) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801099) (lf 138000118751274) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506547) (lf 7010456377123196321800) (lf 3506547) (lf 3506547))) (node (node (lf 15235080355) (lf 10469687324) (lf 15235080355) (lf 15235080355)) (node (lf 972888033719779464) (lf 123153758814266) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121147479) (lf 1103473178103300116) (lf 8121147479) (lf 8121147479)) (node (lf 1026915282369413164) (lf 7010429357724455305228) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1368199) (lf 7114014727) (lf 7305658333195195957270) (lf 1368199)) (node (lf 3288719399) (lf 1116987274044571692) (lf 3288719399) (lf 3288719399)) (node (lf 123709622493385) (lf 981894678385999944) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211543) (lf 101166076616740) (lf 3211543) (lf 3211543))) (node (node (lf 14161207443) (lf 116557561380948) (lf 855785095276511268) (lf 14161207443)) (node (lf 136352328261814) (lf 8456585268) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 1026937270387376212) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 1103490773510832196) (lf 3211591) (lf 3211591))) (node (node (lf 10478164982626875818004) (lf 774704901707366428) (lf 999910180701945918) (lf 10478164982626875818004)) (node (lf 125908377215173) (lf 1035927978309894198) (lf 125908377215173) (lf 125908377215173)) (node (lf 1957999) (lf 1103472077786349576) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 6272640657369000624136) (lf 3539325) (lf 3539325))) (node (node (lf 1026915284114751620) (lf 8265123215508996046876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695947) (lf 8486403099391829803072) (lf 1695947) (lf 1695947)) (node (lf 136905708437720) (lf 1103472078725873686) (lf 136905708437720) (lf 136905708437720)) (node (lf 1105972) (lf 7969687071156861091852) (lf 1105972) (lf 1105972))))) (node (node (node (node (lf 1106053) (lf 100059450884107) (lf 7969786150348663422988) (lf 1106053)) (node (lf 401417) (lf 981879282806980652) (lf 401417) (lf 401417)) (node (lf 6107603027) (lf 1026926274868330560) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 1130493676758532122) (lf 2007229) (lf 2007229))) (node (node (lf 9887652997286160605194) (lf 1035933476740448320) (lf 6272631660065350516762) (lf 9887652997286160605194)) (node (lf 3959857203) (lf 1116998268757737524) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 136353669906516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162411) (lf 1103490771497566246) (lf 3162411) (lf 3162411))) (node (node (lf 84023517546408279781031942) (lf 136348502523990) (lf 7969849215037097885734) (lf 84023517546408279781031942)) (node (lf 69823216705567) (lf 8412580088802280210486) (lf 69823216705567) (lf 69823216705567)) (node (lf 7449927751) (lf 136347495776342) (lf 7449927751) (lf 7449927751)) (node (lf 3359067) (lf 630578716770140168) (lf 3359067) (lf 3359067))) (node (node (lf 2080595991) (lf 100066027552796) (lf 2080595991) (lf 2080595991)) (node (lf 127007083520195) (lf 14227767354) (lf 127007083520195) (lf 127007083520195)) (node (lf 111830139851395718072385586) (lf 138003608567816) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 85770967367708) (lf 7969786148149640167432) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1089541) (lf 1035927978913873974) (lf 7969687075554907602964) (lf 1089541)) (node (lf 59926403964965) (lf 900814489246040108) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974708232082422267924) (lf 1035933474525855808) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3252619) (lf 134701314785312) (lf 3252619) (lf 3252619))) (node (node (lf 1302663) (lf 1026930675532202056) (lf 7453340374375221149722) (lf 1302663)) (node (lf 11437512784544503578662) (lf 15435874356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853205) (lf 136354475212896) (lf 14832853205) (lf 14832853205)) (node (lf 3506485) (lf 138003608846378) (lf 3506485) (lf 3506485))) (node (node (lf 118757323341960) (lf 123154631311456) (lf 7969849217236121141290) (lf 118757323341960)) (node (lf 106115557171377) (lf 126456051843126) (lf 106115557171377) (lf 106115557171377)) (node (lf 843877) (lf 9150621013826612281444) (lf 843877) (lf 843877)) (node (lf 3359083) (lf 6272568599774962565128) (lf 3359083) (lf 3359083))) (node (node (lf 10625756967207516225552) (lf 105563585773596) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4899512329) (lf 125351037157434) (lf 4899512329) (lf 4899512329)) (node (lf 9224480056518695862450) (lf 1103489670241091596) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 819749693805658123) (lf 8781541966586139164680) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 11074117765) (lf 475147) (lf 999917874464882708) (lf 11074117765)) (node (lf 97318390243469) (lf 1008900880974135340) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 8265096218100487585864) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 138003205521440) (lf 3244301) (lf 3244301))) (node (node (lf 1450129) (lf 15436144742) (lf 828753601907441700) (lf 1450129)) (node (lf 135802505322647) (lf 8456421428) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401323098144) (lf 1117009263874195540) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3408193) (lf 134704671424600) (lf 3408193) (lf 3408193))) (node (node (lf 120407060603027) (lf 1117019160754192486) (lf 122058945527876) (lf 120407060603027)) (node (lf 15235342531) (lf 8486484158687564480566) (lf 15235342531) (lf 15235342531)) (node (lf 109412288176133265261609034) (lf 16846143605) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424633) (lf 765686706262507528) (lf 3424633) (lf 3424633))) (node (node (lf 1351717) (lf 10469851164) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 125352782102586) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523800631) (lf 134702523645972) (lf 8523800631) (lf 8523800631)) (node (lf 1116987274916986924) (lf 7969660049559096819724) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 13490004101) (lf 136347495383051) (lf 7969786155846221561878) (lf 13490004101)) (node (lf 4228243499) (lf 1026920777309929524) (lf 4228243499) (lf 4228243499)) (node (lf 14564368585) (lf 9150593976835685220424) (lf 14564368585) (lf 14564368585)) (node (lf 3326231) (lf 1103490771363348516) (lf 3326231) (lf 3326231))) (node (node (lf 46732801122323) (lf 1026937272601968724) (lf 999917875538624548) (lf 46732801122323)) (node (lf 11585104751532957909018) (lf 12214288438) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 1117009263874359380) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 1130514570432561222) (lf 3342663) (lf 3342663))) (node (node (lf 86322065875085) (lf 774704906270769180) (lf 7969885260326791331908) (lf 86322065875085)) (node (lf 1026937276696404162) (lf 900825483422728250) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13503516619794991923246) (lf 1103475376321282056) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441023) (lf 7231871349203642138632) (lf 3441023) (lf 3441023))) (node (node (lf 56628540203047) (lf 8412724189696705167388) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198023) (lf 116561118134336) (lf 13893198023) (lf 13893198023)) (node (lf 136905573990584) (lf 1130496975025029142) (lf 136905573990584) (lf 136905573990584)) (node (lf 116553870114827) (lf 765688905285763084) (lf 116553870114827) (lf 116553870114827))))) (node (node (node (node (lf 1597573) (lf 12214951990) (lf 7969885229540465754124) (lf 1597573)) (node (lf 58827831861283) (lf 8412535047308448284716) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916739) (lf 8412697187890150195264) (lf 14295916739) (lf 14295916739)) (node (lf 1126034063100707004) (lf 1130500273828397082) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 774698310208405636) (lf 1116998270033264704) (lf 828753601236353050) (lf 774698310208405636)) (node (lf 12282388627) (lf 109956934729780) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 15435874390) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326251) (lf 1103500667102363686) (lf 3326251) (lf 3326251))) (node (node (lf 819742003734659206) (lf 1008926172627337306) (lf 7969885243834116915238) (lf 819742003734659206)) (node (lf 12886466742) (lf 864791192469504054) (lf 12886466742) (lf 12886466742)) (node (lf 56631493189671) (lf 1035947768177016922) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539291) (lf 7010393326728413020168) (lf 3539291) (lf 3539291))) (node (node (lf 12819095707) (lf 8486322014807327686684) (lf 12819095707) (lf 12819095707)) (node (lf 1035937878814244998) (lf 15301640250) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007251) (lf 1130484879725854732) (lf 2007251) (lf 2007251)) (node (lf 1026906486276390940) (lf 122058139828232) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 4630585349) (lf 100062672109579) (lf 101165002129428) (lf 4630585349)) (node (lf 59926672416781) (lf 116559775957036) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510599237829) (lf 105561572851776) (lf 121510599237829) (lf 121510599237829)) (node (lf 3416479) (lf 138000520839200) (lf 3416479) (lf 3416479))) (node (node (lf 1187857) (lf 109960223506504) (lf 765702099425329184) (lf 1187857)) (node (lf 101717107957927) (lf 116554004594740) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803997) (lf 136354743648356) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 1130512369932877872) (lf 3424567) (lf 3424567))) (node (node (lf 118759605043336) (lf 123153758814219) (lf 7305766433879904206896) (lf 118759605043336)) (node (lf 106115624272048) (lf 8265096208204882935862) (lf 106115624272048) (lf 106115624272048)) (node (lf 8121000009) (lf 126452293779558) (lf 8121000009) (lf 8121000009)) (node (lf 3211631) (lf 7453160220494521352200) (lf 3211631) (lf 3211631))) (node (node (lf 2885984291) (lf 9150449837458353291292) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 1026940568519524410) (lf 110514274869385) (lf 110514274869385)) (node (lf 958549) (lf 1103500665357533196) (lf 958549) (lf 958549)) (node (lf 900814492534374444) (lf 5534689831825006821388) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 13221798021) (lf 116557561364538) (lf 7010456384819777716246) (lf 13221798021)) (node (lf 130303739076749) (lf 8486511174787770613804) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348809) (lf 9150539933640156676168) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 138004682096672) (lf 3244303) (lf 3244303))) (node (node (lf 1812127763) (lf 1138794) (lf 6494019616045590200356) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 1117012562409111604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321433) (lf 9150566961834990714964) (lf 15101321433) (lf 15101321433)) (node (lf 3522881) (lf 138004682702958) (lf 3522881) (lf 3522881))) (node (node (lf 981871590655615114) (lf 136347495776267) (lf 122060287705176) (lf 981871590655615114)) (node (lf 1613893) (lf 1008906379203444790) (lf 1613893) (lf 1613893)) (node (lf 109412288176132714901618730) (lf 1103463281693196296) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3187075) (lf 122054917750792) (lf 3187075) (lf 3187075))) (node (node (lf 6778429477) (lf 8265096193911231774748) (lf 6778429477) (lf 6778429477)) (node (lf 113263322349706) (lf 136347495776314) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130791) (lf 1130512368053829652) (lf 16712130791) (lf 16712130791)) (node (lf 100059182432267) (lf 6051225687487578062860) (lf 100059182432267) (lf 100059182432267)))) (node (node (node (lf 106507) (lf 9329164346) (lf 999903580947726358) (lf 106507)) (node (lf 7449600047) (lf 5771837492) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 1026930674659786824) (lf 16711950553) (lf 16711950553)) (node (lf 3277083) (lf 1103500666968145956) (lf 3277083) (lf 3277083))) (node (node (lf 10537312403) (lf 1117009264881107028) (lf 7010555472807673069606) (lf 10537312403)) (node (lf 12953559197) (lf 1008906378532044854) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 1026940568519524438) (lf 7315693637) (lf 7315693637)) (node (lf 3293515) (lf 1103512763877933126) (lf 3293515) (lf 3293515))) (node (node (lf 103914386137229) (lf 954848888547082268) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276495052932) (lf 981890277923356730) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958065) (lf 138001058430984) (lf 1958065) (lf 1958065)) (node (lf 136348502523915) (lf 999890385868472328) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 126455045701766) (lf 1026906484061798428) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714439) (lf 125357211287616) (lf 16040714439) (lf 16040714439)) (node (lf 1007707) (lf 1130507970141470742) (lf 1007707) (lf 1007707)) (node (lf 119856096297012) (lf 891789696731185164) (lf 119856096297012) (lf 119856096297012)))))))
set_option maxRecDepth 524288 in
private def p31898 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37da947c205041635c2942c68d24831d4432646378c06363c8d88d8a8c5f29641398633251a18dc920862f03463aec1628e19063e38e41938191024e048c6ba8dd100c6059c911462f8c66490431b8df50c5e064c71c524180fa02040418e191d16067c9204637819638e2317c6331bea019452c928d04e602a432d865f0c5e18dc34486711c724a14032860302220aac18f8327036e13442628ea2a51b180c1f583ed1d3a46c474c411780ca02a49248116a50b036406f9284a517180c2678ea2a5130a8c0e782f6a50f1dcc3615285a4363862941c0bb06494a06301927f811a0f8293ec0cb019235b293dc087013d49e60c981971c2549de3068582a4eb1ac415152739d3a148477b46558ec219528c5c5970c16462c3a452718c8e189a937c5bb0c8e479a936c05701351a4e349926b8ec21a62934c3fd249d499e0c8816924cb02a404992638cb61d7c32952618c22183c92fc121030d4976308860f009a013c0c5525387de494a92dc3eb07da3bda92cc65f0151495e3a886f0a4ab019c0348e98a4a7021c928c60307c1493e30184cea48347d491fc02f0459483e30183eb07da3b048d88ebe9d77022490746ada3623bf2319ca591d7618cc3564dab811a0fbc05e4633a456484c037860305860c940fe80b30176063c0d380330376070c1f2923f1d8e019475b8f070c6608c41198daa9d7701bc75d81c324821ab6356924d834e3b6a31dc63b0151492e3a88670a49319c43a8865e8c7718ec33046ad8c2247ba331c0a90cc60a1c31ec63d0d59491e2a98e06a48b02040418e1c9d77184475d8321064a0b0c1a052158ebe19b275dd2150c221834043923b04c601bc30785ab0b4602bc0d3819f1d0607f40ff82c31d76013403d809b030e03fc01a83970a514836054920d0c91490e0379241858607f233fc7410cfd18ce13c808307d6154c11186990c66197405480cb1cb53aee75d82111afd48fe0d381a31c1d4856308860d010e48ec1319214a42f184405791eea42b0074902c08701a2027a52cc6110c1a296490b8087240a48c490a923d84c648ee0e5822ca4730cd4161831ea463481474382091d4d18ee31d8673022148169029230a46f0c9c155831ea46b021c04e5233832e0442918d21714b2095c3088325064248be1738340a42b481490a8320a45b1d8433d5217a42e296490a922b8c221834914c26704d63b7e0458edea44f09ac76fc1c504591bb63af86ec8dfb1d8432e400b829a19ec33f86330c76197437e80a900160f5a52cca591dbd489619080bd064e0f9c911c1af0152483434452218c06487e044815e9bcf379c0b480871b85296652c8ec9066a0c8490ec0af052129669098eb914b208c474382331b8648746cd9205064a0b0c1058ea6a43b015c04386110c1e03340f3809b005e04b40c3921b833e47d290cc66d0ebe192252cd2171dbe0cd4764920514b207a474382051d4e0b0c1925217a40a0c8290ac3351dbd484e0458228a4231dd439cc7670e71483e301920e83d307a400e81f0a41f03ac0b1520d8ebe196a6f3c16502ce05a46f38dc32417015404d52099e0246c47845207816e0c9252cca59064a48160d38f10a40702bc192520180de47c60e181fca3df0d041904a5994b218342d5859b0a1614248f783c7146547be02f92010b56168c1d88f01099247c42954a5994b247ba900d1951b3547fe038834b073d47f600f91fb8066079a8fcc053232947de31286478ee2191c3b1c7630c1547be2d1859b0bde292a52cd1ef14b147d63018f0f8112058a52cd1f11e1e16ac2d18e110a56180c52c844f1e223c040d391f387fa133a52cc53b14b147c61618edea3df0b1476f46c18af602ec19046458c8a1b0231fc2f70d861b14323863f0d5e1af415191cd84120ada0e7d1cd0d8507360e681cf0b6d47b623c85c305da17ca8f5c5c308ea17ba8f4c5c70c3d479e2e586b2a3cb1d9c35851e38bb20e1c22951e18b860bac2f951df834e0c82321c7290c861b7419641c7838e00d28eec6470da9476e2eb8626a3b31b548ebc7730d75475624091c2a3a706ac19651d1820e061a359c5fb0c4d1906359832d0c821b628e7c771239b1dcc35751cb854a072630581c90d6547262dd85eaa38f0a540fa82b68e9b1d342cb47078eb21c1a8e2c71d0e561b2a38bc7730e2d470e2e185ee8e07114c381870d8ee61c328e0c683237f1d6435951bd851e02f28ddc2ff0c3d46e626a87570eb21c9a8dbc5c50a12186422251b58bae0c3415b51b3803600c41bc51b1811a0fdc1a983e4a35f325c2a08c90a35b0bf430f51ab80e20e6a8d4c6f3234f1d0433951a5816a02e401a51a38c161cbc0e4c7590ed1071e0e381c90b6d468603883f70735467e20080bc8beb177c2fa519d806204322fbc5c30bed466e03580d300f5466626e861ea32f02341a683dc89930fc403883bb06960e72262c4c9017613128cac06b01aa464e1e4807aa32301ac1f883c307390f761f783dca31f0fc41e1839aa31b182c19587650ece1b5a8c5c7730ec51cb63b3872ca31312a4246440b8806102c05e51878ea646163b98770a30703c40ae51818b62169c0fe852ea2ff16ec2e885ea883f107c2108034a2eb16ec2f5858d05452fae8ba91690a424462245c4a90bfe10642454be997d211842318bea97d32fa42358c149837306c616845f17e5) (ReplayFast.packedGroup 6 0x1c6404d8ebb0c222c6c96183050676183c2cd85ad1bca355c18a8d9705da04cc2238b4c8e33026c75d87190576184458d92c3060a4afc19e47199d76184458d92c3060a0cf46f88a7903b60a2c511409b9d76184458d92c3060a0cf438c83131456026c6fa91f116e237c204dcebb14562f2c05783130112184458d92c3060a0cf43078603013605840c68a6d0112184458d92c3060a0cf402b8d1984ae027a04dc0af1d763714044801b02a629b4506816d1b42095c04d4bcb9d7628ac3088b1b25860c1419e871923ea00bc0fe8df5257e29b61048df094570c4c3088b1b25860c1419e8719056628ac8fa802f03fa2bbc95f8a6d1cc52dce30587550ece1d92515c1a105663a8c189861116364b0c182833d0e3247c45778b731456076c7414b7396360a2c961483d8c4a0ab438c8b1b25860c14308883d06260cf47098ebb1bda0acc71c91f11c6a2dc65778a6d83b60a2c536483d8d76189458d92c3060a184419d8e131a92372475d8ded062a20f46b64b298036013441fc18d02c120f66e4860f0b3616b4176813316e2111c72b8b45085e11a472583c916510c5606d86110c4a2c6c961830506760ab45b98317062a20fc41d86bb0bf201cc08882ed026e19cc53c8b7108ae1d0414b85cb0bd61a743aa87670d621b1415182fb03b2076c11146bb8c4a0ab430186bb011203940b091f5034220f25dcc7410cc120f63088b1b25860c1419d810705da04c45a6831319f2350c41e8d18969b2d145b88b4d107b117478546bb8c4a0c1458d92c30c7e35a415686bb0e33258c189883c8d7708541078e1723e2386231fc611025a0cea156c62516364b0c182863f055a37a435d861102460cea35dc2ad0c06371c71784c50c1e166c2d686bb175e11cc22346bb8c22183c0c389af01f22a12156cebb0c7e0ab407291f50577068470742ad8c7e3aec6a28b0517c2175c307859b0b5a0ab422382bb17722f7a15dc60308e2131470742ad9d7618fc6e28b0517c2175c3128b1b25862ebc15d82ad25a62a141768bdf0d76115c234842f026e2e441e48e008d77351470585eb02661d546b28767040e49d215dcbaf1d762a1431f8d45160a2f842eb862516364b0c14a82bb25a61aec176877317be1d4c8c985ea8c7f2c145f085d70c062f0c3128b1b25860c142fc863f247a0bb45428bdf0b822ee45d784170956464c2f587550ece1c642464bb98c062f0c307859b0bf216b4223845708e62ee42f58bcb08321d5461f9188a47b184419d463f8c4a2c6c96183050c2218fc5ef887185da0cea31fc625160a0acc1578be10bae21c443a86030c7e464c5d78107020205847108e19025a35a48f882151c2d464e22e8bb88c7f16ec2f587550ece1ac407a82a51509189631f862525b238943018875021e48f46ed92dd02c6006c0af88710c22183c2cd85ad25ae3ba42238baf085e3b840c68137019a464a96bc60325ae131477552d788fe11f45ef8545172148f607292dd23e9189631f8a8510ea21c431292b50c061844307859b0b5a371c0c389af01f22ebc6a9c44708e64b5a312c6110c1a18bc71086c31c3e354c70b81db040a189491e8e189aa718bc3618e1f23e23864105812d1ad11b0e19a831e8c7f18fc95a92e7064918fe31f8a791aa618fc2cd85ab0bf2183414b82f70d861dcc35782a303ae077c2858b66a5cf069c71752dd83423baa95fc0890c06058c0af86110c1e00bc00d80e503ce095c0c64c3f8ece1c6231fc63f0bf2476c3ba87670d8a4aba31fc29b0bf230fc6a185bb0ba218fc5774c3fa57e30fc1768ecd256a388295fc59b0b5617e43068327063e354c96e829b05ee1b0c3b986af257e2bbc15192e583ae077c2858d3ca57f17e414d82f70d8e1d6435f92bf041a46d2971c5d1056e083419552e185024b7e2b78582a5bb0c9c18f8d530bf229e414b82f70d861dcc35786d50546084c19552db8eb21d5a96cce251d7637fa96bc4c51c5d4b56173833aa5a737f4968cebb1c414b3e388872b0ef14b363b38704a597170414b82a4a5930f9477252bd845a3aba58dc32716364af45f052c396362e1a515d2c314554b1e70c8e250b5e168c6f482e505662c6c58252c5866a3882961ca6d0626288a58dcb1b060e0c4c61f4b1b96e60c2c58d52c1a3ba0bda95fd2af23bb0cac8ee86c2a57b0c3458246278baa189a95dc29705454ae677283eb1dd94ade0448228a56b067c19252b3a53237a275dc19d1d754ac6044860301ca05dc0b052af85360c4c17b47718ee61dc48f346678cce1d8432552ad9c3a154c71551ef8c4a0a0430891ef0c4a4932955c3f501794aa6136826f1d154a9e1088e628c5f039490d46258502083431783050c22183c95192a1033e18940c38105025a084c10b8d751ae225de0e181e68c4b15bc2fc92a712da25dc4b789750b820a5c2e582130c4a473c15152a7815e02cc953812d24164aa49558169042e35b2955c2171ad14aa610b8d5ca41702bc059920aa54f0284952d2a5254e367c0b38da2a54f05b40b48dc6a54b3724709816b1b4d4a262e09288a5470bb4175831ea5430c941738320a53f394c0c98e06a5130a5c944529da4f237a40c88deca537063c71e81910326387475d8df6a533044406f80db1b8d4a5e11186fd81521bf434c52958c063acc8d88eb0a527070429081f88d2b1d4434a52918222)) (q (ReplayFast.packedGroup 6 0x4b02946c0bb0c0616bc2d585a3251a3a9c751857b034e0b947498afd16360f4c74e91b10a5d4b060b480909c1715ec76446ab864e000c308860f03124b0435580810c22183c001818900c6063c3558a79040e082c33887510cfa037c0b2814b1cae382c7638219034e303a72bcdc70d2e3a0c73381a71cae39ca355c0030416081c3558e1ea4a302ec0599250a583000c0b280c7021e063c05d80b300c6180c70c808101be29e433986710e821d44330867d0296053496083e11d394b06040818f0b5e168c75181a705ca3a4c58d830907a602a2001c1a1041e000c7515243810601fc04291899b62494c75942bb84ee09b475e400397e2490c15d81a1033e063c05780b300c6180c7758e5b1d6e031c0418277258202a432d865f0ebe1d4432986890ce2462408883270652036400180db1d8e05846f2829102ca4ac411780911b814b065f881a11d6e020c05d80b30c064afc78391b107ca3bf4018834d07da058477a8f1102ca00fc1d592531b8215fc55382331d8d4afe05d83e907d63bf478892998a4e15ea921c1a10556083c7519243042a3a0a93cc5531e0d49d6031803f076e01d2936c27f1d71498e10a8e66a48702dc8f8523d8a4e085473c51dd87560e3a5acc51303fd0aee75d82ba95fb180c5ac830b15f9464e72991b11c9d46260c780b300c6180c08881af01b205940b04e6b9d7a0acc6fc4e5781be065c04182f30566052c53c924b0cf9392e58d8b869c1739ac76f8ea8858b0b143614e019c0238c25d7c1c5175d38061798eb89b9b0f9476046e78ea21b9a6e4c1c504cd1bde36986f69b8f021c12782289aa7498c0544d49838a079a6a2c65d015134fe30192990222022406c8160981f3aa41798ebc97e3022c91d4baf811609341154b9182ca06ba5b8c2c306792d360e1924292ef016c4bb4b4585e6052a553c0630182024403a8a85a482195a53cc0df02211d5e17982208e0b12a420c848c8d63020c11045eb8b5e168c04d83151d7629e410b85eb05ca067c95f820f1d1917ae04d8215169a0c5453c8d3f16e201cc51182e7042e303c0f6859b0c1a16ac28485cb0b763aec04485f900de151435885eb08ae04dc072803506d62e445f88b45154d1ac63aa87570ece1d6435887050db23514195835f0c060c2c5e18a8517220a8c154836f0b2a03d45d781370956115c2194bb9977202a26a2cb8725762a525efc5790b56168c5ef4a79842a0c5475d8df11a8a022404d82ab00c601cc30885af0b4618345b88a231c6a031c0c98a7905ca48ec13492b11b9a00ec06d81110cda1d7c324854500e9351610a8315013601cc6a28a2305ce057c10b8e6a82bf0224308860f0c060a4405780cf02be351e8fa80e50319351618a809b181e079c69fcebb0b5e168c01781c324360b9261ec285065d303e04486110c1e180c00d805b00ae20fa5efc3f10a512f2e185832a96e30c5404d807316e2288c1758aec96e32d3404d831500e6288c17582e70bf230f45ef8b4586162d125a6c09b062a01cc5118be115de0bac6a18ebb0b5e168c53c82e5052e17044b186031a4a02242cd85ab0c1a2dc415186b90dc21c2c2a2853b0a82321c69f8d3d03f6142c284835f00be0dbc1b58cf9006a105c25580e5169a10ca5b8caef0b3616ac30692e4969b115c09b4b45852e4a2417b821123b929e60cf92a094473aec2d785a3026a18bc16f4a0d8eea1b163b386c49317018c0638193035e044435dd24b0d1918960cf8320862b0c546e386250d7635a2312c625107b085c70f46bb825a3882312c3151b8e026c2d785a30c4a01ac02780d300f604b409082df0d760c6c71784038c06131420184ce8c4b35a431283151b8e04c471046259c5a0ee4312483b80e20fc438cc34b07351aee97383208d57385c34bc0cf04ae0a42312c063062a371c04d82ab042a083c7108e171c32016c0e182c90586079c6f48e25045e095c12692791c26368c70e9245018e00e413b80750c921d7c33686970222003c11143159c42026c7098315032a4a741628e24862b0c5470f86110c1e03d40c38e2101360b9c31292a5055a385c067808705561aec7128719059237a491d829100ca4a6470e9245045e19cc13b81bf0e821aaa38cc09b1c420b9c70c92c7040e049c6b446bb862a387c308860f01ea061c710809b05ce189495282ad1c2e033c15582c3058a38646f4829100ce06f494c822f049e19cc70e92450e8209d4355c69d044518962fc898b137a28344d7829706164b0218ac6110c1e03d40c38e130136388417385f9062a262c4de89af06524a2471282050586386218ace130c22183c07a818701363884173859b0b5a4a940438625088e0c541948e25058a04dc02680cd01390c5618a8a948c4b03d49528e130196026c71082ab025604cc6f4929d1ad2019494c8211041619b470b8e190ebe015c16181c30d5638940f38271065208bc143431581f2303a156c087019e095c93641b3a5b61b6204dc6110c1e1aec04d8187055a18940d98313141a180c6e3859b0b5a2bbc07c8d5319f106ce308860f0d76026c0c38dc71a8e189458d92c3060a0cec2cd85ad134229e407c8b45088e04ac0998de9062a35a204dca23034247d406c80890c06057c0b28625055a1aec41e8719013620ec58d8195022219b43af8689036628ae26884c49447189415686bb107a) (ReplayFast.packedGroup 6 0x6a49808a58a60b1aac0c786030cb61d7c3449303251a3742981c65f0ea219c432d875f0d124bfc15a80370006063c03181a92472390c9819237835e48dc53c53039c1e4bfe355810f03464b9a5acc003006e2fc492292ef031e018c355920f1dda3abc13c80a9017602dc059860307ca2d641a68ee08287050c964d2c9034e4bfa980c2791d6d4bfe96482b51b9a00da964c1650d564bbc90782b5000600dc5f89245031e018c7578eed1c8e09e40b381690152376c6da865d055a482c3b08e73045e18c434c92c89c4f4bbc9078037000602ec05b80b30c064bf41f28b59069a389a6f8cdf71b4237c49058d19837e3462928c0630225374e05780b3013a3702355c003006e2fc492292ef031e018c907926d0152197c3a886710cb61d7c344925125fa4bfc71e92f50d564bcc75b46ab806e2fc405780b302ca059c3558dd2a5ff483c92892fd000600dc5f8924525de063c031926d015219743b0869905e64c04110822f25fd4c069078037070602dc0dd85ab0b4614a40ff52ffa41e494497e82f3000600dc5f8924525de063c031926d015219843a086d107060ad405780b70b56168c294820305220aac1938318a5fb00dc5f8800325f717ac97cd2ad1c610f6e2a983daa5ef0bc48c552f3800600dc5f88e1d031e018c97952f5806e2fc471e80031c3a063c0318db102d23adc979c1a51bee29e433e8307035d49b613b926c96b3197c3a886f1068600cc03183ab16b20e3a978c2ab03f94bbe9078383006e2fc4001818f07da496c7188eb914b23c449298eed034a370c1798e5f1c2205a433e520f8afe0ad275fd2391c85382e6e88e5a9b9b48e476d42b5842e0ad475e81a71d8d0ad601b8217017602cc30182b5241e3b2494c8ebf07d20f8476042b5806e2fc410b8ea904ee000c70f9245031e02ec0318603015219743b0867b0d321bec15a8ebf23623b0400992991d920f562a983d8802709dc1798011002605441ea8226856b000c01b8bf1248a085c7548277031e018c054865f0ea21bc405d80b30c060ec415a838f06860d246e642b58176144c28b8e0a855f0ad4157918aa5db46c478352c9806e2fc47578003248a02ec05980630c0600f40df801504460d0c2a992c8a4b7496c78083e91e114b9e77581a51bfd4b9632d80a8944b0ca41798a24a5a70aec1388eae806f083c969857f006d4776064857f1c7d00de01b81a323ba09f6972827d04fe3a4a972cea704f63bb28eed2e51e224b9c01b81a325ca000c3018ea31dd638bc9768eb705e647741f583ed0d5b1ab478351dda5da3adc0e080031c5e02040c780bb0166018c30180a90cba197c3b087510d321bc411385531e0e46c41f28efd06860d3429091dd1de94bb6059822d038a081c74152eb9c32082c70f52e9975e081c70b52e7a5ca4b5e0638e5a806f00dc96b52e5806e069496bc20f1be9464e30183eb07da464a953c22f0451395e14592129ba3069c7234037841e00da3a5c7670e96165a68cc22f044130963a8867114f100de01b8e3895fb180c57e8307061a2f1a5bfc603162630941898b7e806f00dc10781a71d4500de107803685070a2c19e4037806e043c00181a90506063c0318e191d26037c53c8d19131619c46d7816502ce1d446e886cf2416395c74582771d430bcc18c4037821e000c0d48283018e063c03180371c323a4c04080df1d2234646d792a702ca059c6e8920b045e395c745827705e64b4c1568e63026200f40df8ea104421a6c34c87510ec21934338868b00ea044c22f81b6a5a7085c7464e579b8e094472b52a79a3236bc0018e19018e063c059867d05e63a2c1168dc7038a395e9538e8c9a33000c70c80810506031c0c780b302d206bc33e868f05e61d047458659045208bc01c80908cfb037c04092c1029500de00180c7031e02ec05b80630c22183c1598e25257a020406f803702ca061c0c48e57035e015419e868d0d1e371c3a887411d5e18d432686710cc209d408980a90cfa01d400a83a5070a0d0c1cd8ee28cfb02bc059803d1a3239ca01bc2b3006d0a0e193828305560c7c33e82b31cae00de38c8003021e06a43018037098a13449694037815e02cc01b8039013a36d2969c0031c4a031c0c7806300ea19343a8868d25a606c295ec0b30376070495e4719821e000c0d48603074a1c6477083b51dd2137c26247198006389406f810f0352031c0c780bb015e018c38c81130cda1d7c34492d30362134420852d3815e02cc963c16702d2376c3558db48e3302ec05b8603098a137c774844f0e323b8a72bc00305560c7c1598e2501be043c0d480c7031e02ec05b80630c06059496381b10d1a1d4432686711cae044c1d284c509be3ba422783b51dc61c6477052c780060aac18f810f0352180c5154e578c22183c001818902ca0aac18f82b31c4a043c063806300ea00f41058e571cd54b06301867b0ec21a2c946ca2b036119f6193828305560c7c0638003031e018c308860f1c323a4c04080df060e0c34748928d02ca061c0a58107026219f433d8bb31d421d443b086710d16044c22c81b0a51b000c70c80af016626cc0b381691ba236bc355c05501390a0e063810f0006063c03186ab041e38640408a790cda19cc3af87410ca6198494680a9050608547314283800638640408327018e02bc1418e8d055a0a446d7822f0072))) (q (q (ReplayFast.packedGroup 6 0x1c6620084ce822f037c1598116829f193496b814e8cfb145c5ec42279d463c442d585a31dfa14cc110c52117b1053e1108f07044e3bac0a78ea31b9a18ca0a7c6ab0006053c190422784423c441f5808100c6066413f80a90cba1d8433d86990df6089c5f883d51d6d089e1108f1107d602040cc806304fe02a432e87610d323a8c33e8eb70aa60bcc0e082268cfb3a8c1108f1107d602040cc806304fe02a433e86ab84163b1a33ec08b0cb61d7c32980811b8e08a46e0822f07b50f8604683ef07c100f60468603007919361f79280807b0fbc06b803d07c9154652c8eec87b700e404a439b818e394a15ac3fb250108862bf82171d8d053e19a8eda828b36f413381438466289201ec027017900de11891ee8027022c11680330c060fec1f2400f87ea16ac2d1808b24760016297857a8007000c00280c90182003c70f8da324a615fc97e40118afe3b1a007c0050192031c01b8e3f1d7e001406380c11b4e494c729803717e238f40078e5f0aa6391c1798ba2801f001406391dc800b00dc00180bb0c06050c0028e2923624a6497e4005800a050c001803717e249140c780bb00c6180c00881a7034a1934907800f007a46c400981450cf61d8432e80a9168a4ae41798bc7178619f42b98e5e828b05340a780df05e637fa009c0bb006e050c0d3864d00062fc4922818f00c615440a280a8801f483c00881a7000a02ec30181650442003c00991b125720bcc5cd4013a502496a007c1650442483c05d8037028600440d3864d034a001415a800317e249140c780af00c6180c054865b0cba1d7c3b086490cf61a6437d800f073646c400980df02a20bcc7238ee50e320f6c0038074802737fc703801307b50e6e77182f31a31088690780bb006e050c00881a70c9a2fc42a89208802300dc5f88011241e02ec0a1864d14b209e415a92391d5900469078037056a050c6f2800500062fc4922818f00c602a4008923914b21aac11086032362000c01b8bf1248a063c03180a90cba1d8437d865b0ebe1924002839b07b63b521cdc0bb016e018c1a1800707360e9403a46ab82863b4a110c03717e23ab2008c65d0ec21bec34c867b248a063c3018221029e05340088eb705e63b8c77691b107b63b9231ac3c1082108860c780af0166059475b800f04424b1c72342218c060bcc68c8e271785003e72f8eed1bce0bcc1178151001e0882053c665015100160a18037031e02ec3018b59034e0694002864d0c6a1aac01e91b125324ae41798b450cfa029a5a2ce1107d6381a01ec1a5034e050c001803717e249140c78e4f258200f2355cbf11d624a642a8464d8c9a09dc13c8ee325323bb2326cbf11d5e3ac494c926c8c6b00145ac81a5034e050c001803717e249140c780bb00c6180c054865d0ec219ec34c803d23624a640a286350296003c06f8227248e384231acb59000a051432d875f0d12069c0c7860305e64a3472341458cbe1d44338865b0ebe1a240d3803717e23abc9798e3c807b38147588ee301be2d12002c005241e00f4053d1931cbd00f601b8bf1028615440538145028e059415a8003248a02ec05b806302ce05a435583eb250237846de8ef7055a482c73e822f007a06fc110869b0ea218d4326801500ea0d0c1d2839a8d57051c35583d3174515563a886348aa34a541f58eb8800b2d640d3803717e22f04002854ba4da4c1a002cb59034e2f040a3816502860ad4001803717e249140c780630c0602a432d865d0cbe1d7c3b087510c921a2433d86990df619c49048d192362001472f8dd11ca60f5600983d4800b0514256814702ca06940d38143056a000c01b8bf1248a063c03186030bf2059c0b48dbb24a229e420c82ab098a13440db8555000a152c2a885531dca35541574005800600dc5f8924500c6089c58d80050e3201d22aac2ab0bf2356477686ab163615542a682ae9b7737146d082ad1be134660b28e4f02ce05a46ef8dbb055a482c68c8e78a413000c01b8bf1248a063c03180a90cbe1d44338865b0ebe1a2415a8eaf25ea0ab49314bc182ca050c15a8037017615ec94c8e4f02d236ec156923c96b3050c001803717e249140c780631d6e37945e081a92412296413c80a90cb6197c3af87510d1219c45ac8e0f246e396a5acc003006e2fc492281431bca063c0318eb7178206a49048a5904f202a432e87610d32180c0b2814716b23bf2904c2b5006e000c0d49239028602ec94c8ed2978300dc0a18de517e23adc0019245031e018c30181a31dd60bcc13b80a9178219743b0867b0d32483c0a5800f044e3bf47888e27a36249e26f2c6031dfa4afc9764bc182ca00dc5f881431d6e068c775827705e6000c922818f00c6180c054865d0ec21a649078efd1e222d6672d91b102ce05a47838de51b82154c905822f04491aae30192088287000c01b8bf1248a063c031920f25de050c7188e1d1c4e09e405441438d56483c01b8bf10c06050c9648bc31782069c7578eed16b2154c7724bc18c06050c9648bc3178e4bfc9078383000616ac2d181a914b215c42948bc0a593050c97f86ab031e4b2498081a71ba219f46ff5301a5fe4bbc9078003006e2fc4922818f00c64c0c98080a8a6074c0c964c1452591050e0a192ff0d564bbc9078003006e2fc4922818f00c64c140549301034e4c1e75782791dd94c0601b8bf10006) (ReplayFast.packedGroup 6 0x2dac1eec2f10912121c31082b58a9e15248c5414f9d460acc707403d829e15fc18a866b107a49a41ee803d1dd649a41c18315248a248c35682f324d20fac2a9886f07aa396c3b0865d0152030c6e083c30569248e9348f10907b168c2d5853307ba034c308860f107a3b947498ee30aa2248c290855317b2051c92f8a04907b180c41e8603099e089a18ad2f906291aae0938ed48cd715fc0a783f307cb0fc47838eeb044f3c441798553044d0f7600185ab0b4635d46c18d8f1b360bcc2a98d9724d214cc1108d8a82c7049c76d414f829e058a1cdd25f01390ad602680d300da01ea0b1c603099e3ada0a7c3f31d6d00f601e827704ea3a4a01ed2511d5d000e00183dd007a058c1908325064e0aac16a814f056a4a741cd83f924150ad60a78163056a0f720a7c3dd02c6000c19282c3064218441a083e507ba058c001832505aa0aac190832717e2482c0a7839b080229621f2c3dd1c42058e1ee80030c0619ac04686ab02c600c41f283f906420c9419382ab073519ae00186030d5602240b1802f045a1aac75d83dd1316053c52c45eb8e8219aa0a7c03d029e17ac94d8553253d262e1ee80030c060c84192832705561c641cdc6030112000c0b180d92442059475d8e0f1316396a064c401000900f61ee839b007a2f0c06482b5856a18ca064c3dd073600f45e18003064a0b541558321064e2fc40468603249248840b18dcd2416059406c83fb24c609e452c403d800600f4064439b87ba053c2f580030c06491c5f88321064a0c9c15582d514460e6c75f80892442058c064816501b215fc931855314b1288e1ee924700060c941618bf1244a3b4c00183dd064a01cc5114ed3829e3b4c70e826d0afe387a912c3dd248e000c19282c30642184492483411b9b180c044800302c60364017922102ca0f7419282d505560c841938bf100de018c905926301620f9c0419225015237346f6524987ba491c710c003064a0b0c0a78e20a48f0f742d785a317863afc75d80c91ddb189495a833505c13afe063814f1c252f0e1ee80030c0616bc2d18bc306420c9419382ab1d7e022475d922102c60b840b2802f01b20cd41168eed24c53afe1ee80030642053c70c826f258a387a5e1cbc307ce180c35580890006058c011922107ba18bc9234bc38d56180c044800302c60364017922102ca3aec1ee806306420c9411683270556498c04180a90cb6197c3af87510d1219c40d781111bd91aae92483dd029e000c2d785a306420c9419a92d105c10f760a780030c061aac712808902c600c41ee814f0d564b6471286030112000c0b180d9004600bc75f80c90bd602141078e9317e23abc15d85530aa249e45e1928b80c63734054527987ce0fa494c8ee29b9b018c32f87510ce24bc40884bc38326391a355c6ab0c0602340018bc3029e000c30183ef099e38ba5e1cdcd02c520f62678f068d5720f43558bf1178649e2940c329035d49e60a785eb1e0e3adc2a98f10a47b49e4708523b9d823aa42a98ec88d57053c355923707e648f2355cebf107a09f492486030112000c0b180d9005e3aec064923b099e20f413e8ebf2492022475d80c90c06000c0b1802f01b248ec9458ebf0d5548ee116923aa48f02f4308860f248d49260a792ea907b0fd400186110c1e180c41e80892442058c01180e5017a491e068818ca47b053c0018603099e48da064c0c7019238fa41ecebf029e20f215dc2bb25a63aa275fc14f0bd6000c301857f1d7e38942a8808902c600c491e855307bb0f74772523da47a3afe75f80030c06133c75f80032416053c717520b8c22183c30192469da7053c97d4ebf829e17ac001920b17e2492475f8ed2a49302e42bf8bf12492180c05a800302c600bc0ff85ab0b460e0c29452639bee262c71e5249829e17ac0018e31007a4ab2905c3f324153afe75f8553007a0fc477b520b800600f40a792370afe09f405a85eb0006180c9248ebb02c600bc06c822d2476031c75b920b1cbd49260a785eb1c62386497492aca4770f9c0a785eb00c648ec04180a90cbe1d4433892490aa63a749318e06a493018c70892631d4d48ee1f380b500c648ec7458df7010a0acc0549249252149e62a98df6a4c70acc08852539d721484745525184f63a2a923c0892442058c01180e5017a033c0c6523f8dda192291ec14f0006180c7128eaf2473022491c523b829e000c3018e2b1d6648e691f8162a46f066c7078ebb1c5d483e7598baf1cf9347e74985510c0616ac2d185331dc6148468f520b8aa6394a5bfc4cf1dd52bf657e8b7ea4130ca45bf46ad8c061ab28eec6f70719464e0b2809c9ddb4aa413a8e8c9da70fd41f88f009d7f0fc47584e7983323baa491c5511d26180c2d585a3070614842998923124a02f2727c28b0451389e06b80bc8df71bbc3b086fa9be3022c05e4de7851a02f26f2ce8b1b8e36ba6efcdb51b8e3aba6e6c03107c5369e05492490225053e0a786030006369c2674dc58152196c32f875f0ea219243788075000e0e326dec6031b7702341f24da787e6053a6acc571174135561598d198aa62c1233dc06f017900162d585a300090f5633d86990df60f525e3cbc7099d045e0cc8081022d2f1e1fe84011e010f560cc808107a92f0e0018bc18c062d661f984ce801f2d640078eb096b30e0c1f4800f1d652896138827b1d19)) (q (ReplayFast.packedGroup 6 0x19c51283eb0152197c3a886f10c220cf4194806b0d56121c2448d5707d6019c2d585a30bf214cc77e83490a420e545c28c3b186e175417882b48cd7184419e860f0312396c30185f906523c446ab8dc107bb05a44dc89a713820f744de41638c062d647634149811618443069227045100f6002803d011608b40e28025003a16ac2d18149015e02ec2bd8163124619aa0b1c033004a000c2d585a31af6463c29741498c1a18440458229045a0714135802502c60524335c003251e35d20b1c0031af6052606692aa807b001401e8e9d041a3b0201ec163017615ec05780b7000a18442d785ab0b460cf401e81a505ca052433582f30d320134491c52f0d570f0c03d4699800635d46bd8d6d1aca0ca41598af2829316bc2d18163007a069417281488cd73aa41068e8a807b00f4751416382c6180c38c8f06828b3acc76086110c1a05120b1c0050c220cf40b18e8b1d1a38e432ec2f306522de20b1c3f50c06133c01e409f84c6027a0a7c1990102180c7548db11c7a05a40628329036a26f44dc868f07a62ee20a1c661015100f60338611000a0cf451281990102089c75b82f31d8e00f472d832901962e1c1e980a90cc21d043688ea102c6053a01ec611067a16bc2d1803d02862bf2110d209007a050e09382e48193184430682671d6e3b1c72d81431b8100f630885af0b460b7419c8afc800b00f4059818f000a38947158e19010a019c13d857f062a38c45d78dc704520fac70b8da3045e010c04a80c31c25001601e80b3000616ac2d180050192360c2bf82211d5e08b40198922844303242bf92b90aa209f401e8e93257a3b940018d83000a063c05780b70aa608840d48dd107861ab403380031b0602046da80c3015219743b0869900f6088c02882351ce503262d785a30afe032474e86ab05ca381c159866b1e1216ac2d182f316122c142b8852b16051aae06480030d56363a064c57f04fa001401e80b30b56168c0648baf1b8e08b401989230102000c6ba8d9b1ada35c46ae806707d6010c41ec0c324cd032601e85af0b4620f4172857f000a02bc05b80c907861ab44c8499b8aa6392a4c8c5af0b460b9406486110c1e06244cd82f31322154c58d89af170e18fc95249919d4e397c6e18e11056605a44c8499b8c0617e475c8d4f1d1636c46fb8e3d056605a44cd899113420f744d249238a56464241ec57f000a00f405981a5044e0f0c930883d003a0134116867c907b02bc05b807a8cfb3adc1798f111cb637042a98169135d19ae104920e8293184430781890cd60bcc57b867d056638e40a48dae8cfb37b40a48da08cd738f47458db11bee05a41598996829305a44d44005810200f40c780bb24aa001492d827d02923b9474985511dc64af41a482211bfe037c33585531d5e377c5d78e730086005431887610cba02a40618e0a8cd7168c74980bb000a154477185210006360c2d585330c22183c68f8bd9028e2814766812d030d088608792e68293168c01e80bb000a16ac29980b30b5e052474e8f0924e620f40d28f06829300f405d80050b4616ac2999255010202cc308860f0b5e248c1728a59044208645d78dc7045208b40c4822f037619ac33e8e991bea38e46f28e630692037c0b48043018600540a480908cfb0acc536466b8cd619f428b8e988cfb1464335c60316062d5c0a3899e8443168c2d585330cd6088474c8e8b05e6154c33e4a598b4616ac29986110c1e180c7538e111e020acc28d8b0316ae38040a38dc70312267a491c03d034a058c113483d85ca381c1598b0316de0bcc1858eb31c9e2c62110c2b304420bcc6fb466b8cd60e0e1798d188193000c6bc82f3124500f601e80c924d238ba064c03d0afe38c470c8e250b5e16ac2d185331c5214841c182e514b237a201ec03d011608b40128b6b007a086441e8ddf175e39cc0218e9300ce15fc95c8ee5010209f4045822d03763b8c1a480c91bfe037c0cb80150c621d8432e80a90186391a064c0030192360a41ec03d011608b4012883d16d7035c1f880bc819300f404580c9045920f601e808b045a00942aa883c94b30acc59b483d9e0e15fc2d183830b5e0b940a785a30b5614cc7518603107a2d5c28c8f10907b17e424484871e22355c28c8b6b16062dbc2a785490c430bc4310918a870700f4045822d004a0e0c2aac0d707cb0fcc05e4383807a022c11680c9044f000c6cb41498aaa195a064c02f004a16bc2d1812705ba047a04acd53012900f62d585a3007a032418a81991cf23b947498eaf0aa249a42a985331dc6347c290814917b103261138e25019248da113ce79019349a4064403d8c0600f42bf8315107a089c1c183e516fd0e0e301838323e63c1a1c1c5af0b460b941f2838294470acc75343838706288c30184cf029d0f961fe83e494470bcc3018b050aa62f1c7884227907a15fc18a85a3000616ac29982271b063b947498ee30aa201ac06985210aa6347c5ec81471dd6281492e840300f5089e2d1857f0b5614cc41e83150b5e00f417282f3044e3a747038f0924e60acc5814227907a15fc18a8bc1044d262e4c8830d134d08861598e051c2248f41104923800635d46b28d551b3520f62bf83150b5e168c01e82e50c063abc7598e8b1bee0acc33591f31d6d1ab6026807a8cd73ae46a786030b56168c2fc8eb10a66494c5818b5716de) (q (ReplayFast.packedGroup 6 0x48820f8cafd0282026c1e98085144a3aec05180890006180c6ba8d7b24fa35946b682b303360ca4054865b0cbe1d7c3a886890ce2057c6b080e5172205820afc0db0221003e0078bf100de001475d81410c2216bc2d1860d03e20cec16f815f013647c40fe826904fa007495880cf00f60ad61e6813884fb003c5f880031b1e35e42bf85531b3507c6007827d01a60014110806f025a04cc03d8ebb0b3616ac2d1860d0afe46540b183c30a1214a40f88e0f1e223bf47418f0b1dea145c22785011a1909f6007806f000a000c6cb8163811206842aa41498062006c1e4837c8193000c6bf400f800a003c77280031b060224308860f0c0603246e3822d005e05840c6812d1d9903260a08ebb0b5e168c172809b1d5e154c2bf8550801f001475d85af0b460b9400780890c22183c30180c91b8e058a064c0051d7616bc2d182e50afe09f430880c906760522110c04f056905260a0809b1d76052476a40c9801e034c2cd85af0b56168c306812d026608840ea82b5232a14242f782ef064e0a2c06442b581121844307860316510326035814101363aec04486030b5616b403d9195078610241ae84c5006a48dc06c8eb7056a3a7470382b301910ad675b923d0aa6288c0644221801e04b42cd85ab0c1a01448ca850903e1052691e8221029107c604486110c1e180c0f681f1005e095c41f422185663a2c2a98ea682c708b40178161031a18fc096814f9bfa05241598e9082930bc458641458bde0bba064c5ab0b4614bc05181110ce21d4436783190436288429b8a1e814701940338df4801f050404d80031aea363c6b6806704f602140ca857f1b360fac2a98d79256e2ebc6e3822f1ae235740618043012900160028bf1001e38ac18a803d1c520fa41a480a317e249147128e13032a00f471480691c3a09dc70f80cb0152197c3a886710de2196c3af86890652000c6b4806f0b5e168c0a281c3019207f40ff82df0a2606dc094838f072a117c71641459c3e084c70b40c9807a38a403480031ad201bc0e181fd025a049c15592b28147003c0028bf10afe0c5204fc03306fd003e0028bf1248a028c0078ee524ee3af472380cb0322000c6c18bf1057600f493c8ee300d20d24054865f0ea21bc41fa857b0a260e3c1d491f91dc1003e30880a3067a00145f88003001e363c72981451e0e01340b1400f800a028c308833d0292003c0a782f304420324043814905e6088406a8bf10c22166c2d5860d232a142404f8229838607b20dac11b01e503265f880c902c701bc0b1414f81aa184419e8bf1057601bc7548eb91c7a0ca40a783c30d5a38f46a786110c1e180c2fc818907ba36c20a7cbf11d5238f41948eb701960fac0cc92450c063ac403480a90cb61d7c344814f010e06d4262414f80d23adc308860f0c060624515814e802302bc05884ce801f00140518611067a05240cc8bf105764914037803d07ea03542bd85130022003c17981630443013c026925d254a26a20b1c0d50c0608a2007cea91c7a003c75880cb00d20d24054865f0ea21bc41c78213074a088473340118c220cf45f88eb70022197472d414997e2000c6bc8d7b0cba35b2051c00517e201bc001859b0b56168c306857f0146360c7728eaf0aa2154c0b18ee30a5207fc28b801d03864654739850b1dc2140469a40a38afe00145f8806f0006166c2d585a30c1a028c6c78eb31e120bcc0b18ef70a5207fc28b801d0386465473e850b1de214045e840a38afe028c002806f0c0616ac2d1814901a6058c29481ff003a08a6114807a844b145c2278d0d0a82344a0b1c0d3078601ec00f918e82932fc42a5806f0006166c2d5860d1b3635e41f5855305e60f543b0873f0292362c2bb851303fe13240e18d870a1235c42808bd282930fac28b857681473bac7838e79000a2fc4922857f24da089c0698163052208bc1c18edb056a028c7888eb70aa60bcc0a4822505560b2434d8c251c1d0e0e1f58f10856b2fc49368e79248a3c4475b855305e621bc37e822482c72fc4308860f0676058c0c4867c82c7034c03785ab0b46013403d82e7078614a4101403d87fe4a62002c005007a38641068e1e807b00f400281631d250abe035822084531024262422180a201ea0b1c20d1d790526179899a822f1224243918a807b00f40028a250332020430885af0b460cf40b180b3022e3a747608f091ca6019c19480cb1e0e06941728e0725860acc5798b1f05e615cc75992a70cc5045e0b180b30c22001419e803d0442069408b8229029209441578e391c7e081471a42af845e16bc2d182e515fa121c2448a25033202042fc83830652032c96183d30c42153c2a4866b1a9a37d415782b48cd7019c33146219d4e081474343838b5e168c1728e8d1aa23b2473582b505e32bdc1858b3c856b2bf424384890bf20ad496141178b5e168c1728611067a289417881171c7238f472f8ded05660e0a08bcafd090e12240cc80810bf20ca406592c307a648f403280a90cc21d0436886210aa6153c2a48d4f1d160acc08b8af3163e175497b462183323a9c75c82b31d410bc691d8c0f1c95088600282211d8d058e301816316b23c1a0b1c00502c62f0411042b58a9e15245798621163d06d626880cd009a464c0da4221800a00f433582271cb63a8c066804d0c220cf42d785a31e2208840cc80810196) (ReplayFast.packedGroup 6 0x2a04ac07f01291ca62fd92708e4301748ce471d81061d5a38ac06925251c4e2fd926e8e2301fc553470f97d2306a0afc19302bd1c260388b6a87b701fc1ed47058c024a22380c601255d1bf602d81e68df317ec8ed407580c601d22afc5fd0abd156e2fe855a8abb17f42ae45598bfa15622abc5fd0aad123e2ff848e8a0716f4281414b8102052a111c08304450536040814c82a302040a8439180d20e421c7c069071d024603f809087b302141ec438d80d20e321c9c069072507e603381f882270194089411580ca0452088c06502210f5e04283d6812701fc049409780fe025a153c5c1054d0a962e082a48553170415444378b7e10da21dc5bf087510e62df8438886b16fc21a42a38b820a8a311c5fb0c450bd630082f4892317fc248448d8bfe123217dc60105f50be630082f885ef180417b44338b7e10ca315c5fb0c5518a62fd86288de31d643a646eb8eb21c3a35fc7590d7d1b963ac872e8ccb1d9c33246e18ea21c4a334c7510cd11b7e3af92e48c5b1d7c31646d38ebe1be2368c6e10dbd1b3637086cc8d731b8435c46a98dc21aa2343c6e10d0d1b3e39587288d871cac38e46bb8e561c42356c72b0e111a1639586848d571d1c39d46a58e8e1cc231cc7730c711a6e3b987368d331b4c3a2468f8da61baa33ec7210e8519e639087348ce71d0438a46718e821a3a318c7610c6119b63b086e48c171dbc305466b8eda182a332c7650c1519863b5860a8cbf1da430545978e9e165a31cc7490b2d005631c80148c6318c400a462d8c5a005232ec0df00ca48ca32dc5c1257518fe2ff87048c4f17ec31346378bbe47aa2fac5c30be91886038918e8a17171428541fd80de07f21efc08d07bd0f8e04683e2840301bc10041ff80de07fa101c06f040508b6045822c8457022c11544478b8e111a24fc603093d128630184a08947180c251449d8c0612721cec0710739047e036811e8143021c05045098b8a1422288c5c50a2114362e2850c8a1f1714287444d8b8e1132224c5c7089111162e384448897171c225407b80d601ea2f8c5c30be117ce2e185f28bf302248c1415d811205720adc08902b505860448160894b180c252439f80e20e7a1d0c0710741003e1e8800e8007000c31b45ef8bbe470a2cdc35323411546028919a8a97000c6cd45498006364a244c0031b1d121e0018d8a8807000c6c343dd800635ea1eac0031af10e8e0018d748737000c6b84395800635b21c1c0031ac90c660018d68862b000c6c142f184920aee35a827d8e8e1a920c2c2fd04c5060e0c2861d03050886110816902ce3f52110d00102d6411a0f8c19903e21aec0d741f18332019c1598a78815309c4143409d80e20e8a04dd10d056641ea007c0050b5e168c0078ebb1dd9003e002800f0d8600149268324801f00142d785a3001e0b840d183211cae02742d185af001e0b840f8809b0c22183c0c48121015107c62d185af05c2034c043804d0c22183c1cd40a38da61c0204dc005001e026c756409d8192003e155800f000a0cd419080af0166184430780a303e201340968187013907c6308860f031204b4054d2a513ad028e00283350642069c113400f801e001419a8321034e02cc162929d01460c14308860f0152371c909822d03120074113812d1a7e4a94336875f0ca6382c11780851ba6030c04b414f8ebe19e2054c005066a0c840d38eb70137154c2bf9230801f001419a8321034e0b14707400581523b54002800f015216bc2d18ebb05be184419c8ecd029e026c5f882ba8137001400780a9019205042d785a31d760b7c04d861106722bf41e9814f03e247d40d0827d0632390a0f8c06b005e07f20a2c07f018a08ec021809081530014001814503e2360c09681331dd24b74002814125b2391c0078ebd01963b9404280031b0608840c9806517e20aec03780890c22183c910818d019a01ec8ca83c3074a0c547708ee301520d1c22791dd0cc907c60a2806f000a000c0f88d8f025a0bc40d08f0685e3000c6c782210c22183c910818d019a01ec2018f0683e3003c0a28bf1057600140f8812d04fa0bc40d092bf1cb60c660cd8ec701960ca403280850112180c18c816102ca488a18cc065010a01bc01780d903fa0aac08886730e82198405480cb1d8d0bc6002800f0c222fc415d81f1044201bc044860f24420634066807b062a0bc42018e5a862b01bc1f380bc85e300149108165001e2fc415d81f104fa066c032808505e2032c194922285e301bc00282210c22183c910818d019a01ec00784031d8d09f6042800f17e20aec308833d000a3aec6f68df906520bc413e83e9168a00f470242f197e201a444c8e05007a48f20f8cebb000635ec93e8d651ada066c19481f100063aec6b28065010a180c9108165035e1a3c3a0866101520f9c2678d9683e306846cb4145800a0504001814525b2360c110812d026607c496e922083e3166c30785ad088e3ba46ed8e930006360c03586110b56168c0c680cd00f646541e18ee11dc614bc217851b089e334a0a2c0051d7616bc2d182e50c22003c19e80030c1e166c2d681451b1e3a747608e531c0e088409682b30652378409984471e0a2c3c21791951de10516002800f1d7616bc2d182e50c220cf40f881330b36051213ecebb1bda37e40ca80cb065202a432d875f0d1206bc0b28e0f0342))))) (q (q (q (ReplayFast.packedGroup 6 0x90417f818a848320243c942378f12209473c87890ba216ec300808701161e5425784670f0e47243aa91e50cca196c1208237201d209614d85bb0c02021c04482ff0312060c25380f50fe60a9435c8e830c151e2626885bb0c02021c0448e3d0f120bfc4148e39104a12bc33586ad0312060c25c80f51ce520a617f8e9290131f0c2dd8601096220247538e3d104a1d8c72f87171056051c31f88289d4f39e43e185d1096216ec300808701160224741866b0cca1b3c3aa91c908c22454258821b214a403c0b484d890131f0c73c84b108ce3a9c356842902ca180404380290032202407c810d086a162c8e48fcd1c261d52404c467096216ec300881f22fe1d5440486649d4f16ec300875b0cd645fc71e4e9da07e40b40b48fcc9cf339e474e4ea3854a3a8635c875d23913a7672b87c29c5b12b4465474f9ca638b4179874e8d4b1a9435a4e5785fa021c045828b1cad3a6614a82a49cf339e442c4e93810e02240c5c4bf020e062a745c2ff1c6939f681c81691f8939e617688e71c3639e4745802b045e00640f38e93005607f404590d31cfa083486f4e7d8112022c84b802b03fa0cd473e4e93805607f404581db1d323a7474982151edd3a4e043808b040e3a4c79b8f1b066a3e147ab82b302d21e2274ec12d1ca61e1a74cc08b0112082484e49438a7615044a1474f810e02243a78e2c9d27081c1028f829d0f072432d4e7d9cfa3a1c3c44e8d8eaa479432d4e8b8436237a729c08b1ca63a2c0b4816b20793a2e729808701163f240b38ff69d0f021c045900502d242fa741c56511bd39e617f8087011238d40c1818901ea041c25384b90fe64b2c35b86ad119e231473c88ca9cfb438c83382b321a539e620b84349ce710d420b882a9cbf023404484b71cbd39ae21a8e67854a398e35c870a9cbf1074251474f8e9e0acc812905902da3f7270dc0b30052047a3a7c0870112421c814816d1fc10bee300808b01120bec70d874e9cb72d141344e578ad6099a729c087011602247f1908902da40aa727c92f062620aa725c2691c8f006401581ec9c87180433248098f6a15944044e2d810e0224712ce2d1c4a41040b58ffa9c7f1b1435e4e2d9c5a423271ec56510812a1614b91ca87b700e403a8a8507b5233e4678467118938e64128467106138d60438089097a0622378c6f10eed38be6bc84329c5b40bc0b68fe69c4b059c0b48fce9c4305ac8014e1f839607fa70bd27524320442709c5c123ca199412082a89c2307440e985b69c1f070c0ff462da40a0c0491a41bd80ce06f43164e0b8a420e4a703c5d30c551dc63b887529c0b13a428148d1914a0d844684b1f963e0e320a5c19701be052a700d1971fa9199e1da842f0cce01d26ffc0db01be3f02333c66701f937f62b5927a9b4f01946d34df980be00d26fbc5e30b6d37d61f68517071d37b605881ff003a01ea6f4c19d01d6047a6f2d1bf0db13786189917f230e1aca6efc5550681376e8c286229ba711fc2fb4dd1860a0cea6cbc4bb1b2d373620a84590869370e20a8dc29b8f1b3c3bc4dc388b2189c21a87070eed370625e84e29b6b12ec30f4db1897611126d7c5e10be1368e072815a9b4310742224d9b88e235d26cbc4e30682155419d4d938b26140a6c7c5690c3d362e2e18d8786020e062b5861e86ef0ddc00f83809b0701646bfc34d06f135ee8e185a50a1535e6356866a9aeb12dc20e84469ae3158c5ec4d6d894e19926b4c41d0895359618582f89ac30dbc22642b9852a0c3415c4d5d8cc21aac2ae434f8b62142c284805f069e0de2350c69b0d41355e36391bf2595355622e8d4f0869354e39284d49aa30dbc8db4d4f8d5a1d6c8e44d4d8b96472269fc755239134d627884ef00692f4e2588bd29a3f107424e4bc789562f1a0d9c1b3065934660838446986f03e40b94c258d52092260dc45d16e5162630585892391303e3b18297250e0bea5f4c29705f52f66042808317a12dce5b991c897a7020403f81ab02e12f46274855c978f105c2484bc3810a0fac36f4bc18036079a5dcc34b077a46aa5c8c05924692dfe02d81ec96d7010403280c316ae057c90a865296af05b40484b458b8a07b259ec4bd03192ca601f83ab071e2c7e91f807496370674075815a8bf312642fc4afd80b249ea579c3f309992a9e25f861e94f30d5c1aa85b68137026c8a74a6d86a20de212dc25b24f5296615d8244945701b40d180bc944b0cdc30f4a2380aa49ea510c3350639275e3b580749373160430f49af802e48d24d3c0552469266e067805713352686180856b04d115560d385549337095c93d4991834e467a491c34507192266071811e90df017c1bc483f834601b495547738362024c32a868a8edf0ff41d046698cd2195a3b6c34b07fa46aa39bd2410cd2492c39b80748ed7192c32a80928ed30a5c17a47678cb6073c17a476587e246aa3b0c2a323ca1d7e36b832a8eb3044c3abd1a70029097e1f8841082ff05fc30f425d84be097430f475181a2060491a474fa50e1d8a3a6c5c30c3d1d2601281e68e8f015c91a47458c721aba3a1c3f101390996026923484c3099430d82608e83468c28146bb8d76165a39fc05701a248d239dc34b06f91cde07e845b02251cd6368832c86a30d441a785b68e63475c357472f8cd60b8e36784d485b70b6c2d482e28e5701bc945400b810a) (ReplayFast.packedGroup 6 0x3df46c880711f6602dc28d8f2f235a0c047278f5302d21e8476085ef0bc60bba797c06b1e6e13747aa861b1b2202b47ab8f2f05223cc27abc06f00d608347be4f5580d636440388fb3074a187c7758f4387523eb21c0c0ad002e18b41c092049e6301c40358f309e6f02e405b924e9e5f01c40358f2f23320cdc798cf93075a3e5a797c06b11a20f72796c23304763d8a794c2351f053c6e1d2807100d63eec7da83a71f5e138c013801708860de278bceb31e0e01ac78b84df02623e7a01bc03707a9234605c806f00d6009c6de800f801e1222461c8d111853c5e7598f071e2e0eac03884df1e353c5e7598f0709be3c5a750cea125953c6e09891589e2f0e942398f170262455a78bc027002e0de278ad1e51d313c463aa92cd08753c1e783806b00e23cbc82a80b9016e0ee48298f0b89be1332783c3b11e0d3c26013801708e60de2783c06b1e6201b4782c13709be3aca780c4ed0a153bf63d481ab113920f6040883c97872f0c3244531a3ca0aa2296c5310b4a14b2759c3a51d653bde038806f041e442a4d7c0ad135d19a60b686689deb056c778cef1212205ac7ff4ef182da059c7f54d8f8b8a363a776c5cb0c453bae01380170ad20dea774c6fb07ad3b9605c802707bd3b8e1a483d69dc31d548f282a29db7077c32d4ed59d8e3ca478981691e4d3b1e7638f1702d63d0a763c16d02ce3c52334c0930cd203f275ed2cd0e4a12bc26b4ddb8ad214221b2c03f00ea0d94336864a965310548f1496385fa0a2c1a042e98bc20ba42f8493d8ada187a447c41508651d8614a876091130d14594480180e201bc0358f790e4f4364108910085631c9c15845ed8d4a0a8a158c5ed100201bc8928889056120062f682b1100201b403790711113083c39148018562113c2f6872300de01c410791208e4701c4036806b1f763d042278fb48563200405b888905620bb417583230e46209a158c5ed1002222415882e9104e07d42f78910856301b448c8801016e222c15882eb0646209c186907e8563222c400888905d6209c3fc820b040e0acc15887609113246405b806f05da0bac4458323104e21ae1869118900317b43938800905b44942279070900301b4038806f22be456483e9111089e470c2ef85e1122207d44134727817202dc266472380da01ac7a082b31f4d17b622b807100de120423c886b05da17b41758ebd0e461c9c29888010ade246448585d7105920062ee807100de3b04297853109ca15bc400893d120620444a689630b7e12bc20a82951d8d2006416888f10422002416c6230ef21b3c26a84af11121fd4410c30d1da91c8e038806f105a20844138847106e12bc2ea853109aa15bc6ed87229d7b144c393486b88f2120422b8daf0f8621ac75e883690d702dc05c84cd1db636bc23c84570be217242ef920722a63b84771838712b20c4c4354ee3816e02e42669153090222fc18988509dc32464485891111d612bc26a8723230a145c3114edb80e2456276ac2950bae1be43ba877723ca1afc8e682a29da70c3437c8ecd86563b26368877a9d8f158c2fe918a9267187c25f8378916308347b248ab9eaa08347ac48a7841e085c860481d8972187a3e8cf2d041e412a393c7d1117224cc47c8911106e12bc20a85dd09aa1c9439392cd0dd610cc1d484528fa31f4429e88aa8fa314f445888a7095e135420a87250e4e479496686eb0866478c1af881d0fd20a5415181d703be076c45987d10ada144275ec81d105a209c75e88209d8301c40378ebf89da14ba35dc5d90d76478a75ec4af082a478c75cc4d50e1a1c8a759c0b9015a104272dc6171cb53ac61a283a707193abe25f84449d5b007c013802d0066107c224449989323c3a754c1cd03f91bfe1ec85770cfa1bfa753c35b0b6d39ce24d91b083f309d40fc4e6b81de047a34fc0cd00f51a66111869f0d3215da727c1791b4538f61fd835b07bd1a6e34d86ae8fa31f448f187be8e871d0c1e7458b8b1616347354dc3895e370a71cc61b0c320624511ca23030d35fe276850891bf142c284805f1afd20c61b58373006920ae186832c905311cc6ba48258b823a1a40fcf7322120eac88547d5a1f244342a991128f2b395c0c547878cbe46fc15142fb88f217ca0c5c8591cf2207c3c3818b05f611fc2f987d5016a02cc2ef87d30af60c943ee85710626455217dce791d1602cc04582fb0f4e086c19287b1062644b217dce79016a02cc04482fb090a051c26790b485f739e470d8795104a086c046808905f6249a3cac3050f123a2c3ca48258166022c192912c8317062c473478783161e1c4734809811a022425c84a08f0f1e1c17f8e7901660c9419d47c38bbe17c23c3c81f1cf202d405980890f0e131c19290b522a60c4c72781470f611e5601480190e9e043423c85f68f1300ac0fe47879cf217c43abc0b50166023404485a7099a129217dc4b50946169c120c47f0be5062e0c5881e84731d5c0af418b9c3639e43e1818b0482174417d879304723a0c72f87ff1c5a16ec300860b0cca1ae43aa92cb239203d42cbc457027108e62dd8087011600ac04484ad028e0a6c30090a51fca417411c860b0d9a0bdc15981fd213d0bee3e1818b1cf209043c988df118a086c2b2829b010e022c25982fb201e05a486542419d16209441842378b2e1ab4219418b8f86021c0448809046e)) (q (ReplayFast.packedGroup 6 0xc1c0d948bd870222f2440c3811101434e2dd85c1101538c62e78e30a19700bc116508d81764232863cc3f1aa5430606a807aa17f11846684bd18ac62f4285ac4591a1d42762eb830d0c55425e3bc8622950b18042e08a84a12b47145e3509186b60d3428441d383a60714285508d845a00cc6dd508988ba11a46344d0788ba341a3a2c2950e8a3a6283dd1cf0c5541be0ce80eb02b93d6e8e4875523ca4b347ad50679cc610d282ec30523a541662769040a0a706ac0ba4fef9fde10d2823cd79087141062ef8528a07f1abc1514c5588c211ac62a45318a621d52505c1ab141540be07c902ea07b017c0f6502f83563a646f2832e9aab10546aa502d8ac6309a815c01f03d940962cc861e97d3119c21d41cf97d2073c32d47718ee247222afc4eb0ae2157a80ec0f917b1355607c85cf1aa9403e38586b91d3106ce0d9917ea01b079428750058b7616fc564500385ce0b6a800c30b0e091fa61c087e89fff11942338c7c9ff7119c22c8916879704e41e581349fef03e421d8fef9cc60aa26aec5bd1ab93fae2328459153d3f761e0852c9ebb03940864c6b88ca119c22c8c6a9abb17f42b18d5c9eb710d42ca82a4981f18046074d5d89d23572783c5fb0b962dca763c46708b22b5272dc2ef1dad2bbe2fd85fd15dd38c62308b729c571f0430f46ff87d61bfa6f0c5d71bc138a63098e5a9c3b021c7ae4e1987623c1a6fec0d11bf9382e1f68e0a96af01045ab448f8952123a38ec2770e391c5613c87148e2300e43884e0583423b1a3c7c1a10f1d37360208f5a9b8b158c7024c25861a1be25ecc4af1b9918b6068862c84b7034412d415f80ca057a46ec0cf242d004e0408603010a38ac8d88e29010638745f88e19002638c42d585a311b91fc630181610062487c05d8dbb033e00123e0c0b700d6180c05c84cf044d03c60d080f08d3f013434f45f9834217e23a8c0550ea1094e12987f08f0301fc04187a50f021f043ce47f18fe249ec00e822a963f02040418be88fe302c4115803307bd1a8635087f091bb148429988d891a71074083844a8cc317ec330424983c20922350c5690d42234a3e0cbd903c2309439e46a18ad6158403f80830f82078446e82490d422f62006c02f003607b2000cdc50002003458f4fab8b6614ba7cbd21900e90e461a2839083f307040fc4f0580b60432710cf051c4242527c8c4bb088d3dde2ec85cf0baa35024e2c5e309da14a224ccaa318b203e44e240f181e212627aec06b019a467a132c0cd04c907ae0e281ea9eab107424f4f378342368a797c5b706a23c6e27a80349e13072c11547278e4e082c7ae4ec787f2126c265496d9d8e25b40ef89709d8f076c0ee89869b0f12f46c342d98a5a14a416c811e92170bfc19d48f3803e46aa468c8d111e6118447548d188ce117448548c38956105c21947a18c46461c8e443819e5e3c241c0478f893605721c0cee507011606270861e87033cbc7cb87a1015a005c1c0862d074a02e4056806b0822137c2398faf0c36187405b8023002e009446185811e6e12740ad85b106021cde0f3850e8b0303d40358ec703061e3a1c0c7371e5e3e5c1c083a5017202b4208858109c211cc468861f00de01ac7aa8f77041a3e42468c06b0b8a230c6c248018b8e170c2414581816e4a84002438187023e5c3d087371e5e0e9405c80ad1f5601ac1d28fdd0b02234405c80ad1372200423f8410900323440358fdd1e3602dc0358023060209640ad8ec710013f761d48d849f5713842084f9787620e027c1d2cd08653df621385b69e5f1e8407a8f589e0b05b40b38fee9def169c8e14ef5865e136c36786dc9dd7169c2da82e49d67152430f4db98192187a4d7d16122ba154c89948d786c2116c8bb4749876e3bba1c0ceb3070201c4037820f218d1cde3d080f51e5d0e061c0819300da01c484087a100d603d47824381874a02e405684111d661e84775868d0e9226bc063803b00e201ac243806f00da235c8378e9701b61cdc1c0911e91af01c4035848701ea01b410388d7026e0e06270838091af01c400b8025168a39da3a4c7a101ea01b40358749167a36e409b847f100315143d447499d661e84063803b0d161954038806b090e186c30b861d1dea2d5c1178ef71e361d2446b88011ebb081c8754749802e1d2278dc0ad144a0a4277ac07100de083c8064eeb89a23acc3d080c7016e01c401181b102ca26bc77a4db9816e059401180710f423acc4d78ef102ba12d40b683a51b723bac1db901c9b7301c46dc8f1a935f05944d74f5b82da3c8606180929d673acc268806b00e201b479e8d89090e1e8407a83a5004e005c7ad81931eb21384239837907023eac790804902da1dce06187728cd3010406186689eb301ac03681369eaf15fc2964f558ad2230e1d288c29e8715a46bf4f09874a3c247594f37816e008c7874f318d720aa2797c06d00d604d2791c5cf23913c6e03584870c3d3c5e1d683b31f553c1e1db83b922ed3b061d88ef9076a3bba3d0c7a107623c5c3d0807100de3b04107911e9d830ee43d048d78502082c40047a19e2e01b4035813d1d663c1c78b8f1b00e201bc03587a1075a3de4760857f0a5a3edc28c88d69d8301ac038806f1ef2083479847a180e201ac7d98f4300d63cdc26e83a51b220e047918027002e0dec79b84dd1eaa186c0358f5d00de) (ReplayFast.packedGroup 6 0x3e66106820f1f314c6e84485830d831b04002518788220fd42c14c398b96461a5edc4c50972128c0aa8af28c53188c31485d317b60c2c61c47a18b961e8258ecb8906262c7298cc153030d4c5e02c931586f213bc285531386161acc50682f8a3430c2c6ac493380b224ca54ad1a1152935666ac8ba2a62312bc64c530982aa061a499c3010ad2171428585ab09de24ca8bac15301fe060a7f5c183026e067408d8f0e9a833fac55f845f1539348625f841f006a040c22348c39186322429e8d40918733a48ba88c30a7634828bac70b0d5a1ae43ad91751e2315145554c79a3923c446744c63a61231e4631530f823a04da986cbb30cb62b2a607c5c1181d2bee185830d15f54c2e2338af8a613322467d84651a6531e6234846718f14c1e18582f4800301a40004b7b96f60c4c5874b07861a0c2c58353058d7e1dda428c30b10a14c0e25e874ca603039c07485b6a5d3172c97452f5897e06327c6d2f521fa083c7c652ff9e1e060a97ec4b909392c267538b08a39f473c84e52fb83ea46d297cd1850c5134b60fa8d2ca5ef109424f4761860e1d8297ac20d25e7085c7b95089897a187a66ac1a3149f120c09b4a3788123352372c017004e01ac038837f079d10ae0f0842b0dc928d651a846908ba28da51aca4f08c628d266ad08918ba118c66a47bf87021efa978c5d31a254bbe2d38d1899f317ec2fe8cf8a5db0c341954c13882e105460952eb88fe17ba535c5d514d6188a974c5d50bae2d3a973cec90c5547d62ef91f4a5cb32b42558c96a5bb0d846285247882e491a96cc4af192138c62dd8e30a59f11845684f1b88ce32526e2d1bd068134fe2798f1a8dcb158c2fe85bd03c2197c8df86e525b129ae96784548ee3172c3b846a588c2119c52745ed8bda3712218c5670ac629aa216c5d11a7d10ae218842b085a1a9296ccdc5085e0aa296bce63087147b625f91ec99c312bc2548ce0a5a705040c351eda3da169c96352d18bbe4aba39ac7350c4d4b2661291cfa39e3a9a963c10708f2111a962c4e90ab14b0e6f282a4a3a70d8454d4a49a3a62922960ca790139461e8e491870c554afe05d8410a57b16ec78352bb87f249fa95cc48124c54ace4188508a563142c28491fb80be47ec1bc52af85d617c2956c2851da54aae0e1852ea55312bc55652a781621332952c6650eea188a950c5fb0bfa350a94fc3f907bd46768ce8cb68a1b13b42864c1b8b9e306a922c5691e0148ee91d9244a53b15a428851f18ad247c294dd1b923914a6664a8565147d47768ee8ab8a527007401983789bef17142768df69a4b17f469245898b121ae415185910b1a2dca246c4170919342665a8565148533a629d8ce8914b0e044524ce98a8a316a635c4f103cd318e675846b18c1315e142832a98ab315c6358c5525252fa62578be898af315c6318d0898af333c674846318ad4a568d5852c9a1331dc22d8d08a527335c22f8c5ea523172c2e885cd16dd472e2e091ca9a4717fc2fe8d228b131d742c4528f869a0f7a665cccb0aca2932863d0c709154a36664856514954a2e25f810708ee1132944c5690e993b36766862aa4f3076c15152738a5e14ac1ffc3ff235549c684e830d1d9934962fd85ff1a4949be0ed8ea698d31b5c1974175835631a40ba4ebd88b23af2936c23b055149a6083844ca4cf11e4931c2ed0bed31a62e086830d0e46fc3058591054927fe230846b18d125ce4ff856712e5498665684a9196d49562f184f50b6d2b662d885a724a926169308985095a2b62930c4a90962260a92fccb9095232ba92ec5bb16e5496e5fe84a917f549560fd8532a40f15a490352538b961734663525188c6340a352c6a51b8925c62b1856512e1493e4ec84b1196d484623b84469e5f32c425889d29c0f178c79747378ad21cda2abc5710aae48447035245a48a3232926c563192149261868760a48f106466b52458952323a8c5c4151a0132762338c9c8deb05f4134467d8cfa1bd227dc4fb231548f62b885d30c4534fe14a874b1a7d48ee25584af194948de10c8268a46716642ce85288f0f17043c35231890217da733ce670875489e00e81fca44b177c17685f0a0cf116c20a9066a4470a542ed8638a17f42fc67146a58d4a0aa2910c5e305c1485e0eb850aa01f403c5ec520f97b23072905d0671d3136be1758dae98c711742348c62a2ff15145454e2f8b7e38ba88fd11f22fd10c68e487550e5a47946e284310551482615482a50b2a140421c51a1a3422a62903c737230547d623d91c2a3e70784753c29505450d661ac8ea69e633cc430551f183ae3c028f1c1e10551474e2b191d28e6f00cc00f87368aaf13ac2b88556a3bb159450a51db8b0632f606b829087f70fec05e4a49997a159c52451d38aca291239bc35b069a1cda4e8c46701f2162a4e6c9d1139a12c464749d1895e12cc4e849dd88c227728e6c2810b053d6e2308c8a8b17162c7ad4c9d88ba32728e2c45d159d46de13191a38e7e099a8d0c5711525467622c8ca2a337158c65f51958ac6274a8c9c0f90b1614c28c7d09107bd460e1f783de8b1f1adc35c86ad0c16163c21c517788ce32c275ecebd17b135e66bc843aa16b42d469443f786a60fdc1ef516188c2338a39ac7350ef5457622e89e6a23f0a5477050eb9aba200a298c5312391438e6e384d4a1bf16ec2de8ae68367))) (q (q (ReplayFast.packedGroup 6 0x2c1c26f9152947311cc27145399472332c08285390d8331045378af117c61b0414281db14b24ca229cccc70a72314a575c21b26521a6e34d85589473041451c85cd8b9a4c9a51cc5cb23921d4c8c2875523ca041451c87a10d663564185932922fd1c5614b93468b9b301455d8ba50a970c2c0ed854a82af404c2e68f4302ae4a3c2b48f0103ae1c546668ccb0b76497c2c48f108b9b055c80988dd0ad22bac6668ccb149a173420e844b0a1214440858c6a95d7055c8098a4d199a332c2e6928f0e291efe30085fd17c117362dd8d2524be2dcc2e68aeb03b616222c2c4a9218d055e809810502ae3d0c94785850e2b2f6c99545858bf61c549468c0524c2161452547158bf635342e5875d0da2300c38a90ed0b76234c5b987bf1739234e2b28ba28f7f12a45cd47159a9a1d4c8c28a270616479a0abd013020a23740ab87bf264e301446987148f7f055c809810511ba234c5c74157a026041446e8157264e301438a841d174a0c2c87686d70daa1b148c2928f0946050417b858d8b1a1aca38ad28d0bf649842c2cba5061643b436b86d50cca46142c286b282af404c1ba836d020a23742b48d4d0ea61d748c286d10f7e4a3c5c78e5f083a128c0ab87a123ce00d427891a10f4235343aa91e5152a1c5490b865a971f35343ae86d1180628e48768b8e980716ec92d8a2f1e0e1594601512b84321da2876c30b18ad220664b84af196d2146898913d046640623dfc881070221443df50e5a62232e266ac08d19a9405e308800524360622809d33f14d34c642b4931c947329a451c5007a00e44ac80b823521d9401e80382310476404a803d007046643929a3c30b05ed4d162578bf6a68702ac14846ff8692154c29086fea5ef055c97b4d478c3e351c0c45341899a128239bc73707bd4cfe2b48f4323f63c0295fc0af257d237698c84bd097e15a446e91fb1e864c768c3931d0b05237698c80370ad23c0425e84bf11ba4cf698e9186a633041465e52ffa63a0a42317c5690a150e6e0588290820b00dc2b485c505fe041425e9089031206341cd862f0505041617f80370ad2171408284bf0c3e4c642b484bf073547be90991ef04660f521cdc5c505fe187c2d587c125fe143a082c2ff006e15a42e2839b020a187c97f9319851648aa98bc1c504554bfe17f8189031a4cec37e4105820a0bfc2b4828b067a258c1738325015e461a787c183026e06747874a4f833e3c3a082c39b0ad2293c08281e7006613c41bc8508a5bf086c0e74a4f89720e6c01b818317823c3c05782af033a293a5e0c02f178147462e58d4d0ea6461496f862a9b07017c284439b85fe00dc2b485c50736187c2d5850f0f831f040c4818d01124cec072862f00ba001466ac34d00690e6e01b8cd50ad23c0425c850b0a2213bc8d98379073615ea66ac03711bb12e42b4850b0a22160c27791b301ae10441bc839b8176017497f4251851609aa01bc25105fe1a7c2b485c519aa12fc30f85ab0c064c5c287805907c2001446e839b097e0bfc19a83dd006e360c99d91d091bb258c46e927aa62f09442e2856905fe335425f861f26324c5c99f88dd26794cfe12885c50ad20bfc25f861f0b56168c2d68335169a041c2b4844b06da49cc2c184070af54cf602b896324f54c6612885c50ad20bfc66a84bf0c3e1a7c0649317066a474402b85692676079c04c9186a62f17142b482ff097e187c30183e1000933562b48cd5262e4a726c1c28b045a098a576caed143500de909803699ab094417f869f0ad2171466a84bd2112360c2d585089b07360c9914cd584a20bfc34f85690b8a33540c0861f019204c462a854899ab094417f869f26320a2c19e896305ce33541925331a6622e9a99dc033005e180c787921b01764c866de8004a633015c90247bf8f7e315c44046418c820a8a978c0ff264140162e090049eef3ddc978493385ba04ac172425184a224cc2b4933d00ae079c27885089a8703fc0794715970a14e45bb46c19a8629ba349cbe3060e2dd2319c30b0659152e62b8de50cb509464998f430d3e15a42e2822f06024cec98c84bd211216ac301850f07c6094412b86c1091200141ea83dd0a960c7c319826d073e154c15583a3090e070438a869304454c6604c89330ad24c642884fb387523eca99ec9332539491e25c842502ae491c94f84a2a48f12e497e849f07be055c8d2518ba48e462c66f42b99d4e1cc415c533b8ad213bc4998508a66b055424f4a398a7628e298cc257230d24ce02c869f010e15a42e289331e024cd425e9323060202640f1825d1b061f045ef836d006a02f408193189b07360c04385690b8a026412b825d0b061f040028991044d4cd699a9322a673169c9395335926615a4780809903c64cd42bc8410a66f178c98d85b6a66b10441f8852d138a07f258ecb0716392c263aa933323ca2c2454453338eaa4794998c65b15792bd61858af4971f151429d8b8ea65f154c37f532d83b6073a995c41d25f94ca60ed865a95db2a1c10d8aec9a87350c10d8be294d31514534493392664c8a993ca3b14d314f453453258b764a445b9531b853a4c6a360c6c10c3d4c8e02c9204a6430bbc98fc11b026d4c76058857a926724cc947c3ef251d2f6e262841d17b54c6e14f8034a20b0fcc20849339266095c04c83010ad2171498d91869f333e6488282171efd) (ReplayFast.packedGroup 6 0x1e0a070c7fd016e008c0b2815d217a051c3f04061817202dc266841d096e127c05b802310b6056a013c2b1119a01848e08061004e169c46681f701c23bf20fbc061035b245c05c80b700e201b42669065089e433a070c0e1122d03de764863281c3115c42d88d080c31fbc0fb82b1119a1724030885511fe12bc20a8eb908a5018601381f70f520ac445e84770fde0ac40fb80270fb202e405b84cd00c203842f1895507160aac037806d20e21ea44b4880b0efe233403588ff04720c14187831105b604c4864904f035a03dc31d42399b86446407a82c7026903864b480b700de210c191886a80c31fbc15881f712d2009c3ec880b21a623342e4885511fe12bc0308843061a35e2030c415095e17ec3bf85c900c20aac2f189550712148428f862314d61dd43bc92cd0e961b3c5ec80e10532135c07d823890ab009c0fb82b1117a11dc3d4c0b9016e13341588969119a1f642d3807100de01b483d917b224a420c47f90190ef21b3c635885b0f511fbe0fb82b1122d1f66158889c83ef2334013888303ee21542e491c90eb61b3c63587ad0eaa47943ec87ef12551f662cc84b910f6196c99481df0fb22534180856d1c5521563b8830b10a91fbe77291c883ef20443b8830b0fc102b606d841b08a9009e68c87ef119a238c2f385c9004e47243a99185202e47243ad86cf19c21352013c0b9016e13342d380ad00e201bc036806b00c2009c0118017115a0e9423b912521063eec8bd885b1b7648d40ae917d204642f4042834907d200e4060819700ea192437692150dbe0e3c0fb865c915b23342e48381239222b4772c75b09520b8a68cd1fb11c5216e25f8d188fdf233447191c10fde02e405b84cd1dc91fbe80181410fde233447185c900da01ac908921705ce3ef418286b30eea1b1409a917f01ea21846e1885aa42f179c2f2807100de1e842b7852ca37312bc8dc52118b92240c257929aa00702e405b84cd0b4e009c1ef84a49f7b01bc03690029f6b01c40358fb50a423ef2903ca4924b947ee46691c188c2231a8d2c0f91d31468625f81072421038607080db086945fe14b82f6a27b1584287894ca18f11dc466806d00d6240c8638bd89dcb169c772513185360ada871c56f0f41437e03682b320f9431e07a8134835f031c0d79089a50a01d2471c2b111c541ee257807100de01b4892908322f6438c80cc5c90d66188c15985211086178c4aa50178b9201c4037806d0d66188c182856f0a5a400c2f24ee5896e3b9424e501388ee443a7f5c36f1bb53ece259843a9f5b427498291b49f3b01bc03685b30b4a0b827c8c29b060e0ada7bbc56b0516160a788c7551e1f4b344474f0780e201bc0368eb38bc6055c2d982e49c3b15a449cc36f1afd234646888ff08b224e2709c4bf258d381e2b192c49b8f069c70e4b5781862d5a6dcc4b925ed1b562b686d48f7f17ec3df4da1896e3682634c5c121bd09062f082eb0481045e2ff81168c77019431d46059b7208fe302823f1c2631a26dcc6650cbe1b5c8df926d065d35e626a8dc70d6535662df8d789a8f01741bc4d25a3824b2a674c4731f2131e6961863298d706ac25884d698cf022404684a298c738647d98fac9807169c2d480f297c3033493d4bdb89de0db42844ba38956232a5c7d3150a212dce2d985a505bd2cf6916864a8a4b14942db4b0985fe2cf246ec4170871055e2f1852e820b0f8c0024037820a055c180803710a3041c97a46d589e2078c28541d383a608b2082c6d509da15a446f8f4302ae3c040f283790696009c016834f2366078c1808105006e171446e822d04ce15446dc901710a1237636a84ed0ad23d0c0ab8f0103ca0de41a58027005a0d3c8d981e30602041401b85c50c1e12f4534855110a23d5c9008e0705a6120c09e485185de178c70382bf0a5d1b5601b856902ae0c04914828110a204146668c05174a0c2c19586d5230a2372349c693188123767bb86b290a3055c18080370ad2171442888dd21122cf40c48d470c0603fc52780bb14b349fc00248dd806e055c180885111ba078c2b485c50906315452c82670aa23aca52ccbaf14d121460ab8301045e00dc2b48165097a21442418c55203223740f18a690aa23e742a2871091bb15a413488dd0a15230e278862e90a315a442888c302ae00dc180885114b2078c0f28105097a15a42418a69051a154497891a5082129a6116826694b315a4134850f11bb13c411648c389de1422428c4bd0972055c18080370ad20d7c4288c6311ba00cc3e081d7118521461af810505de12f425c84a702ae0c0401b85690b96214401987c1263a15442418c551fd603d463c485182ae0c0401b885091bb0c04428c56906f200740f287c1845a09a2210c10708e6138c0c180f1088d055e2108f430f820db42b48f0100be13b40ab88dd03ce070c22b92ef24e51f0699f84208d830c2c2e6d07b0cb510862108ccd020a1734210ca6902ae115c46e80370ad2171436087c1240e108420e8d7502f2128a210c1570d8200dc46e845714d249a422b91f9020e3e442108f0e848b086c12247c1a1121f042d68db08d83055c674845d08d214ec633453980f604da0abc1050a7213b47a185691e0247ec1b6805f03ce070c01b815724e6178c2e4931703ae101c94a856f0afe214466586c116124722428c2ef063e1e845258c0510a2)) (q (ReplayFast.packedGroup 6 0x5942e384bb01520e948fc816908da0fcc19b833d00ba0bf430d84df07020c9c268838506da06dc28f8bc10a16050c27684c88a3f0bf430d851f09e2142c4bb91ab1ea242a410590a08287036407181428a3f00d41738e78870b01741c083a506f600cc01680310696147c10881b7875a0ec47a94143818601fc3708065032606dc34686712496044c108844f070a42e48558271028508467a8909b042242a2370cf3320c60ebc8304337866e26e2236c7f1063102a6054861b0e6205a48fc846d0dc20d04091877f1e66085c82d477f8152186c3708731067a12ec22084e3034e05946d146e18152186c30684bb0b8e26e2236c4bb0e621104271816523f20c9c26884291e6e1b82143c44f08d909b6119826d050d1b860c9810f02d2030c3bf81b70d1a4904370878308da113c7a882d7877620ea054c4bb018647e40b487310882138c0b285c71e6e0c6430f832709a202a43c1864f0ce206dc0c7819503261e5c85684bb0882138c0b28f3707e610f42e3813d11320b4416b84cf09ae16da2a7c1650a9d1e5e198812320bd02a625d80c323f205a4398844109c605942e38f37063246b430f805d064e13443cb8195036e1a4431e80a90f523d2c119823b1e9235247a247a98632171c3d447ad86920fa41c740a9863202a43d4ca251e9902a619380a91e951e5e7a783311e991e0e01c80748eff030c7a990630072064c84481b68e6347e425d8473027e138c09b844705ce0694735470b82b6006c38542f785360bda28fc05f006a0db428f4723810602047f1470b80620dea378c05103da079c35dc56d0a111ac60e581fc8cfb349c67684671a6d199e06b8623878601ea2bbc67d0aed06162b581848a9f05b40b490511e6e42ca299c0f90966162a171c53305c6292c50a853b0a82291c522924503ae29346a6875523ca196c513453394820b8c525846308ba28cc51f853b0a82291c70e8a448a3f017c0f742e385c6147c1758a1c8a3f2934299851f0a9e291c8ea8a33267e150c522454f8a7a47545194533942a0a5417185a50bbe291c29b81f5148a15a428581d705da28bc8da87311d4d147e28f84750bde47ac52385a70b4a14dc6a88a448a3f28cc23c853d0bde291a28ec05f24e614560fd81e685c717dc1718479147d0b8e2fb82e308fe290a171c5f11482105450a85e1143a0a542ef8a470bee115c2e48a4d0bf61704257848114661aec1718515212d135e2d8849f09460d6c94f44518de21aca0d6c603035910b620f844485730c6c19f428385fa0a0a053c45d1e223532051c5d70571012e1a483e900d202140cb80a71a8a028c935865507ae1ac40a38096802b0d1c0258014871b00ec06e8167018e053459e80748717035403581a707c90e261f4834907190c461dd876c861f0ed44eb42c781d61e3a158c03b0ccd0a661e680d50527137c882423981a20fbc91a801f1b7507de25b8f54835b12e43a640e1a59602e67318bd880c3173c7504027919a018447188c7004e115c79187e90eb61b3c23b87f5095e1352013c1ad004e018447188c701c2233405c81f7108e256417380b706423c1a0fbc4571e460e043d0856f03ed02e60d6802700c2238c46380e108ae02e405b84cd02620a4c87182388527038422b88cd1e461d5496691e5070202dc037806d108e22fc1738477120612bc447835f064221ec17286010cb616cc71881d703be44f211cc38100de01b403587a1052641c48648f7f0472413a149c07100da14847da90cf2102415411cc0c702be00ec7cb41ad804e018447188c708ae23347918753230a0e042e785bb017202dc266807100da0a540d685fb0c4e1e842b781f704720acc2909080847301c4037806d224241c428e84510c7107de22b807100de46e40fb88b90a6613b42a088b283ef01c403784770a5a23e20d6c06111c6231c22b8381117e11dc4668903095e21ec7918755259a223c1af841523ca16ec300865b085a306c0eb81df09ca44f2070c4571e461d4c8c28755259a0e0405c80b7099a06b407081f6835b115c7918755259a0e0405c80b7099a06b40fbd0c7117d06b67918753230a01c4037806d0c4e1e848ac9111060a15bc28d82db0a5a20da070c06f0532189a030cf59004e018440880e1035a24640fb80f5119a01bc03681070f5a470c4b485cf1d463c8c14982950eba211c36882e705ca417445041f7919a11841588968835b01b4035813c81c3018448c881101ea23344818bd90e161ae4965887a80c302e405b84cd00de008c00b802500c204340b280e10e460ac446891250702082c103914921ee079c11782570e22408a070c06101ea1fe447588cd095e0ac47fd858b122d018605c80b7099a009c4668061056203843fc8917120e12a40d6882703ee08e214cd0df222108e607a91e71e2a1dd20fbc907095206b4413831310c106b60d681f710c20c2c173888a83ef479c3bc86cf020e0b9c3cb888b035613620d6c07100de45648888f9d0a5e146c48840e180c20ac486980b9016e133407081f7125202e405b84cd0472106446685d5056217ec07a8107035a210c14a8e990d5e461438b86390c46122c2a7895c847301c4036823920f906b615880b9016e133446682e71dfa06b48684239a2be113c8ac41f781c21c8c2ea88cd01ea01bc2309125040e14c2070c2b1119a202c23080e1020e) (q (ReplayFast.packedGroup 6 0x453488390ad0e5a082408b88e30a0520e62d48faa8e9f2114059808701120c9470d887903061d3c3d54835816a02cc01080ab0052006403d804323aa120495c811f0bbe17dc191812d106a14dc047c0870112060c3d1895b10da023c41c4835810e02240c188350f3e1d3c43449179f8a14047e84911a3861d5e04680890b4e1d5c468c4b50945225603e88e70bc202ac00c807b0902478243ac21b21c101f643a807d016622544ab895b10da0ba419088970616006401581ff03da3dd41048f68912b21d403e88d10a3614dc059802b1296254443482e90642225418581ff1ee922c64588f6090eb01f4468884f0a36236a427c02b040202cc04580891ede3d1c1928f750f2a2106179884f10320c3443f4331805608040598325066221044a9896710ea146c1898f748663386c0158201016a022c2bd83311222245c28d883912b60c4c43649179ede154c7c049119f0a154c7d44331805608040468fa51e7e3dec19882b3107101f6059807d1222178c192491180fa02cc19292af11cd238e1a483e907523ba41c7419b82d206c203ec8d111c64b4470d89111e82245c0cd851300d20234043807d01163ee47928f8b07d209dc48c925724b2030c7af4919811a3ee41a483e9005a00641c783a507520dec7d749179f4e24462ef89079206137c8e14903816a02cc26648e3901e252c00c808b0056022443c81ed03be3da47a282f31ec5234647188d111cd23fe05a80b3099d23e61798fa291a3177c2f882eb005607f47bc801911a123ae7db85191ef1238e00c802b03fe3de4468c20903da3daa466c0b50bde15ea463c08b1f0e02347d88fb70aa6258482c8952917f15ac3a648bd8ada0dd480648b984d2033c91a48b386164b9c31948ad89621992450c6170c26022c0438267031522762e185c718a922660ef8cf091172b840ee8a189107077c0ed8a5c8b27164c15141c58b8a01440f681c503d2185c309869f0aa2099a423c5c50b8e211c0ef8cd090f717142e38ce303be2b0a435d23f0711218632a8dcc902317142e18811140121562e185c718be2aa407c89c8908f171c55646ff9c9a397471d8e370dfe3942421cc711ffe316239dc0530e7520de2e285c70e7520ae05e81a10c79209e2e185c716862db4233840916b920462e285c713c2119c4fb480b8ff2202c2e18ca29017171423484670a82340c2048c648ff3170c2e387f919ad1ff61e1869e8ff317142e3854119a11fd62278efa8fdf178c17247e981ca1e3a04cc09904d51f86300918c8fb3171c1808aa68faf15b428547a983ea44c23cbc06300ca01a479e47898c32186c0c4477f83862dfa398c5c70c0612dc30f472788e61132381c6190c3a099a216c4bf08591b860268be08c1b4c841a6800485eb223c20a8702828b0c4c14d82f48153183405481448d2312fc225463d8c2e18540c3460d82da0512243c16d02ce3f82236d14d0a36441a21ecc3b170a0c4c58c43d58bb607d47c843a187e20e821c0c3810426082487e4381a1ce083486b43379d9220aa199c47123850cc6198911d0a2e448a198c51b0a3245e2136c26d02d6059c7fe426d9fd205b484741bd837a3f4a0dcc1b91f8d08d651a87d684231d940f8c01f00f507367eb903702d241220ded04502d240ca0dcd02902d240ea0a2cff902ce3f92054c16b2115025e0ed81dd15cd02460488a7703b6287a048c1df03ba2842047c3131c49010e3c480bc8073084439891f9011e4a3c1c0846d087a024401c800507ba48ac8f74039828a12ec21e85c70c3e46b406191f901521cc4108832709a206e4346868b0caa4a3c1c0846d0a3e1104271868924823cdc02180910d2218f40e6803912ee06f201cc0c3012e024c01c8f2d1ec90736198813c837b06f413681cd04163e241d68f86839b085c7b741bd83e244041d88f70836f080c0ff82cb0399051621e84bb0b8e46b430f80c323f202a43988211064e13440dc868d0d1619541c0846d0a3e110427192411e6e024402e813d06620cda048c4bb0882171c0db8549075a121a021c043012208bc11a814524260f540dbca25027905160218091045e051403f860d066606dc7a58f951f263c2406f8349037a3dc2199c235045e075c04783331e12401c1d79128887b147c947843d0e61183683b8f39075e41d221ec4bb0882138c30d85c707e618344dc833d034e10f479b84a3099d153e01c80908a3f1cc4220843d10b511b6204883a870b037c0894381815210243988107138507c6061820f1f1e3d2c0f88f38866f030c7848d49066e0e041c28f6121b643641d78782870b082c7b48f3503e23d121c0d06921d242640f890d4866f030c0a283331f1e3d2c79c81f11ee10cce3c182070e4e0ebc88142118e62048c94784bb0882138c0d2806d087a084463384a31c9e365a108c4bb0882138c0d28b58836f010c0a28f29012106be17f81888287064c0d740a98e6212ec05491f902ca05a40a1844109c63cdc0db833106223d340b4854f075e42ba0dbc4bb0882138c0b28f370b8e02a41d291f902d211b40a18333068220ec10881b71ea108460db90a90422082c5a690a086670ccc4dc4143815247e425d81430e62110427181651e6e11041d28169107606dc8574143897628e405483a502da05a40b291f90976137c0a18447107617e48198f27075e40da0a1c1651e6e) (ReplayFast.packedGroup 6 0x185c2b587951b123be42bf8133038a1a7c094852905c2387c1344795874a1d3c2bf83f10f2a46ac019822d0f251e566cc85c50b86093c12b8d771ade14041fb8d8d0aa6151469d47938066007c7144789842a39d23a7c3a5051a0842396c01f0ec917a602c88368b1717142e383768a9b12c477a45038a06083c1048f668a07435c10a8f7288df11bc78e820d1e3111be1078217201111a645388aa88c7034488243db86160c3457f409d8996027405e42db8fa20f6c1068f2a837b0b6c0de44398a02316221bc30d15e910ae5a38bb3060e3042209cbbd16a20c1c60e42db842608541048f70837b06f4458423587e64afc266422185d60b6a05ac0d300c3014c03d40218442008443684130fba08bc00c802b0e9d008611a8413045e1f741108019005600843a788968043104c11780210fba088403085bb050a02d4215872d12ce0c2c3f0442b8bfe159430586a9048a47c446d441390b2008411a82210fba018444388db05c61fcc14b924503ae196c35786b9250e1d742098793028e4d1c4744413860238d474988cf1a9a23a211ace570fba062c17382210032022c01581e7248a1f3c4a9880710da076c43a42218a7600820f7c3bb0a1102d6242808701122054281810703050186110846308720064014810d101202d4059802d00c246ac20484cc80c30064014810d0972022404680870f12128c2d8802103120c042098509046a00ac0f780f508de169c294809d09a210dc21587b50f9201843dd44378ade00843d087d28857021c045857f200d08d6043808903120c0401085e70bd2233c51b8409046a10ac29f846911ed10ae3f688b7085622a2209c0190052043404380890972023425185b108261e2407a802d06be0dfc6a3850b03ae10dc20488ce886f1fcc15486b70d5a10dc47785cf0a6111be28487948873088423180f500421ffc21c81d705521adc356854d1c8e3d0c237454d91e203d4016835f17d2247c2048d468873008421c801900520884231810d0112021c3c480211e0211be29d892488c7397c46542218b16008411084398a822482110c58b0ffe249c043808903061e64716802108720884484846308c222bc237891e8443021c04481830f320884729854d0bfa0734239891f1c62242221cc0210b76021c04481830f32249c716843911e1162e3cf858b0fe510e607c84388b171e9c01080870112060c72f87e50b761e8c40280f90b1610e422e8914900b008429d88fa8f47008429d87a28f4f008404380890306397c2dd924503ae1e9c3c985fd010e02240c187e51ca6088421c854d01f23a1c42f47a78042397c3f287a711fa27448c9893708d2102445d479f810e02240c180210f3e397c0108819100a03e44224805900a008240cc021103220162a08804903320641108e53010e02240c18e5f0fca00842a68841108b150447b47d392a2250423e87d2908317f42dd866b0cbe1ab48df88352412243a41ac41508ba10d240cc0210a82251a0e6ce210399205671687928fcb1e4c25988c48fa7008429f88c084430234043808904421f4c849816d1fd91e7e2a0879e88731f4c72985690bfa153433591cb0cbe1ab42ca8297237e0aa40eb851106be10e442f47d3811a021c0448221206911be25d846f1ac11f3e01085410a761f3c92287d28fbb00842a088d48f63021c04589a08f2b250c010474f83ce4912396ce8305c5140e5d188c4866f0cdc6124331805a00a421340218042239a04ec0b50166023404493408043008405a802d066202721edc20f042e412a198c0b5005a00848d583238bbe475214dc0870052006404481890219087e2d485b30a51012e14b8c788043012c01088e6815739f481340439fe642140b59038804336bc01088ff0eae241a010c21f004202cc05a80ab0086083c05983230116022487d91191082428a10fc2e90f2906f61078217042a435208bc0c107b5012e0258daf11cd01f60b58ff4809701f402580b50166008405580431d7e177c473404b80fa012c08b80b5066215ec14d88c6822f06f42b680ab003200ac03d8e57022e12048ea8d7b0b4a08768fc86f0822f0bbc08b41bd81561e54148411781660c740158201108a227c43c8957060e11b2047cef10379012e02580b30f2a0c72025c07d011a021c0458089022e023c396884512c2227c70d88790a060c1c7a78f851e3e3e947c78f3b043a086c10f80c500951cb603e80b50e5a15ec2b48582853702d42bd802b04020a6c475472d8ad2026a281c08b01123e1c47c8f508537146c427409b89da177c29792011e01023e04d850305361cb418580b501660084055801900f6010c2408911238617dc46688ff0bbe04b45f5808e8e5b02ac043808b10960c1c39687dd0ada0984133881503ae0abc18091d50f621c143ab8147125d1cb618389670116086c14291268537206428180ab010e022c14d82610fca075c15782950546475435785df10fe475c97d886c853715a414d4503822e221a14dc0ab003200ac03d848103ce35ea04dc1170136227a08bc0870116062c2b682fd04cd026e4228879060e0c9c01080b3016a02ac021809b12ae0bbc236409ba3f23d0a03ec07d112a20d44a5853712ae16f442280b501660084055808d0112010c296856f12d625842eb856309d20c943ca889f1c3621e43a78b07213a0a6c09687750136)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c03882ef05860b2411781f91c12188c773806501b6057c12782570cde3ad473f926b010606fc13b8223008e18c41a1857f23063c342a98f0283f30a2c2e182ef059216742cc86170ad6202c2bf81490a52383c3c4869f081217a20a4c621003e199a095c5c5045101c600b822f00e235cc0958e9f1d1e04b40938dcf1be6202c5b5844f1b5a1ff474b412b82663a3a038c01700e20524036812b1af901b6036828b002e1d3c08e80150cfa36420a4c0710242049c6eb80710516048409481d5024e052476b41d580da18542718407034a00520a4c6150c2e08bc33c8e6d0d2e09340c68db31d5605b45ab88110cae1a5429b81f880e308bc0a481d500e20a6c0998dfb16d604bc0998dd6853704cc6d9407183aa0524145822f00e20a6a08ac193089e045214dc5990b421e7c311812d05c101c62c581d50afe1664038806b0b4219f400a80b305360b941c5837d0cea202a14dc5990b3a14bc3dd8547104d07560388149002e16642d0828b045e1d3c6b18d891ab60b840c98b6b1abe04c46c8844f022a19dc37b857f0b16382c6cc40718292005c30a85990b42185c2e185c7051608bc0ea82ef05ca0e746b18d5b16d6357c14d80710aaa36521cec5990b3a0a342bf83f1078614ac03d801f0739188e6df8e0916d6378a0eac0170b321684146828b045e0b843a78db31bf62dac6eb804f0c4505260a48257002e08243fe8d6e829315fc2cc859d0a5e168412b824f03aa005c3c9869f0dfe0f340a44793841235ba37fc087001a18542ce86170b3e0a34035804d0d3e04b48fc8035080a0d7400a9235261249fa372c65d0cde49ac38e4017842a005a24cc44f10150dfe02a810c82c717142e388550a821262012c0590b8a171c01240178516005c06380c11c661a5c6d2409f80be0dfa04ac05d021900961a6837e802f018c2ce8599051615fc2c5809f002e38cc7248e5d0d2e093401f87931c7609e40128e55012a0f048c185291c1e1bfa012c57f1cba09e46d2858b08ae009404ad1831ca2154c62740258afe39742e285c7045e10148c186e5002a39440c783eb0129005e04f858b0afe16742cc828b045e005c289852b0a5201bc1f88015004a0f040b18e750d2e070c5a28db700b61c440b68ddc82c7063c031803f02c6093c12b8e651d0a09e41fb8e7b178601d20b1c07302c6070c9008b4500b64c3a0b1c06f045e36a438881691c2a058c740402587e217148d58033003e07b473a822d1d0a399413c83f70f4e39ea00bc58b0afe018c2e285c3002e01bc70781ff1c3e3a1401981bb1cca00941cf8e770a2e1ed2012c57f1d0a09e4041822f080a460c00a8e7b031e154c1f59296802f162c2bf828b0f2a1a5c12687930f921e8c012801716891f261cf87bb8b8a170c2a387b59902150463d47a38afe162c04f8795049a0a2c34b8793080a0f7c00a818f0f46083c75247a38f46083c74a8e891d3609e43d3c347265d1e8e03185191b5a3a2474d878304f22f0a04fc57f0b8a16742cc85c706ee0eec294809f03fe40f43cac20f1cc1027e2e285c7003a027a00ac5c50c2e0a342b58de71be2021c725400d8b8a170c146828b0036003400a879501c603943d182ef01fe0aac3d38def1c2a38cc32e80c7234e193c2c58783246a36a23d1c79501c600543da80230052379c03987a302791ed63ca80e30b8a00347368015005e1ed40d38ed88f6b16642d082df03fa081c7474795802a01cc2e2800d01b2170c1458795031e046409a82ef05561e9c6e58def1c6600ec08880c7234e193c2c580748f4f085400a47958f2a008c0148de70f47170c2e38405080e120a3cac795002a171400682151cfd1e7e2e18e5a8f2b115c00a8073004600a4146867d017a046409b467d8b86171c202840718a919e6290880a8bd314846f7844f1ced14862e185c70a4217a422c8461159117a629085c30bd221ea290c5c50b86148443d845d03be34a2290c5c50b86171c22c8461113105262e28e6d1dba3b5c6fd8ed11d1e113c2908ad303be343200ac28d0292005233ac44f1c190df67018ef90fea202a0a4c01b00f617140068023005200bc2ce85990b8e15fc1e18149081210141e68529017a07fc08c837d1cea082474a437d8b32167429485c5001a0df46f78e7f1cee151c2278c9e86fb16742cc85290a020df42a3c5470a32146c77f45479d4a145c74b437d8b8a170c2e3867d04123a7a00ac28b0036171400680d9006200bc2e38d6f0e9e0aac08d8d630afe162c6b58193022219d433c801508120dfc6c2850106fa07fc1048d7286fb17142ce85990b8e144c2948547078236448bb9161108d005606c828b00361d3c08d8d630556162c6b581930222469c2bf80650b8a00346b780310b3a16642e185c706fa36142808aa318fa22d40ec853b002a31ec6c6859b0a511d3e2e182ef1af917a622e8ae28b170a2c3ca85e90e9e0e942ce85990b42185c2b5857f0a52162c77783ad07623bcc6c281330d3e04a43c482e08b170e942c547899c3e383c134474f8b860bbc7688ecf076247e46be45e98e9e1e541d2878904ae17a473a82151b091e263a78795074a1e2441d8d848f130fc41d291ab0f2609343ca83a50b8a171c1bb87888f2b0edc3ca479987e204748d5802d0e111e562e1828b07521e541778ed10e9e35f23cac3b307520e942ce85990b42) (ReplayFast.packedGroup 6 0x3f1c0df82b31f9e0aac0038324837f3f2c0df821f1f8e0d0c0118029000e0f9c05e80d504e907060e0821f1f8e08940758fbf043e3f1c1a98fcd05663f3c1c7800714410d4e16283531fa50e3e1628fd307da03ac7df81970102058c06c82ab0c7607060118029000e070210fc02f043e07fa1a9c3ed068703ac7df8081032e03640b1863a843f03ac1628141043e148c018801b004600a401780071b3e36747ec8401099e109499b81fc843f300c10f85290b6203ca16cca211f950b161f8803123560f0c789843d0052001c3844225841a3f2a075c0eb1f9e08947e3820d1f960b147e640eb81d60b642008fd885b308947e38029000e08341078fcb05b23c4a13ac20b1e2503ae0118029000e03ac0e0c0bf017a0fcc7ec4151845a3f22075cfdb01d63f040cc82251f8e019c017822d1f92070417981510e3a3f3411781271e26081c5e08fc482a302040b180d90d3a49ac33f8d4502a20fb41f584851fa646c47ea4225844a09d216fc0d701aa126213ac02f03f9058e13a802f03fa09d416f8fdb04fe058a16fc3f504ea008c014802f000e02f41168fc904ee3f3c1a182de856b148c29242759f8e09d48658fc884e7064c7e1421d853a2b6492a41cb818e01d208ac3f301aa001c010867b1f8e08241068fc50aa23f2a003c0071f8e02bc10e8f131f8608247e68fc502660abc0938fd7078609cc7df8fd30de6469c0038fc7022a0e740e54273843a3c4c0038fc7074a0f341e183c91fae3f4c7e8851b0722113c7ec81a51f7d08a60638fc2843b001c0eac20f1f8d072e1598fce82c707547e74113817602bc1e288f300f5001e0898fbf02c6001a089c1130396001a089c1fd003a02bc003807b078607f40e18fc50226084c1a941139fa607f400e80af000e01ec1d282030a26063c7ed83ed1f9a04cc7eb844f07261bcc8d38113084e37fa0e5c1cb03f6043c15a8fcb04263f1402881ed09da08720e5cfc3015e383c0ff82031f8a0aac1098fcd1f9604cc17382911fae072c7e9844f022a19dc37b82290afe0fb47ed40079e2608547e28fcd24020b247df80071f8502de1e0859a800f3c4c063818f016e02cc6cf8d9d04e63f6c10a8fc51f9a070c9008e0f07b20b2c15f82ab0a26148c7e985b707623f640d08fc11bfe197470b8677234e3f4437b864f049a01d42128007071e0fa470044999e2610f610b8fca84e73c4c06382731f82109e0d08fd887b3149c70743538afe3f2a139c2731e260d4c7e983ed07b2109a1a9cf1306a60f660e183d886a7037c1398f13084e0fac7ea83d906a6063c05d8f1324020aac70b8fd1077646aa213c0df0102063c39542739e2609e41398fc91f962ebc1ecc2151f890e760d38fd884d3069c134438b8346047a15acfbf01a607fc1c5807b056a034c03d83a51f860aac0998fd723f2199c2bf8fd11fa63f6c1a28115235237d21c5cfcd0586014c7e881331fae0ecc7e780510a1a245c173807717da31fc1858b8c86fb01bc16985b706a203bc20f842686930d1c1ec41f1878607c48c84343842a035478942df9f9a2d347e242d980d6034c05e429b832a09c436f426987ea3c2a12bca790c4109361a88df88397072c0e18261003a199a114ceb123f23f42112c2c91f99088e913807a83f309e434c41d585863f320dfc0cb1f85058e0938fcc82bf315c6f29278815302a474e4149887a2f741838b6e82572da461a830717ad04a60948b1706262e0a094c30d06162c0206dc43d061a0c2c5814071963a1a4a036cb1d00da0c2c1ed830d261501b65bd8467002f2c541898b80802b12e499a400d802e00346b5800d0b860a2c00a82ef1c810056035800d0b3216840368133024e39546f581f91016113c1728e4d1cb2069c00a406d801a390200ac3fd0029009673f8def093239da006c017051a0a2c00682ab0e9e0094027812100f604bc3cf85c305de37ec2e2859d0b3215fc1e18edd1da214a411240258516005c00682ab0e9e170c17786150c2e08bc6eb8025031a36cc5ab865724ae15fc8fc858b1dba3b3c0b183c31da2011e1a28df4804b0a2c2e1800d05560bbc00b874f04ae1a7c73684090cf20f343cf400d801a01c400b859d0b320a2c2bf8025008e14a41018129059235f2023c3c102921e643a740258b160034038806f002e16642d0828d051600941f883c1002a02cc023806d0cce1d3c16f81311abe058c4158d94808f005c145804700db0f0439640478cce1d3c1618d7c804b15fc006807100de005c2ce85990b42185c146856b0a52383c3c48e1f03fe080c043801d0376009416f855500da102403d8d94804b04cc0988d631b121e5c6b78d771abe011c04180db02be19bc3188345069236140128d8c80db0b0c40083cd1af90036038806f001a16742cc85a10b8e06fc036857f03aa04e4027810d0256199c3d8852904060b7c2aa8ed883ab15fc037859d0b320754111889d080a0f0c00a8529023a080a111c57f00de00342ce828b0f3e047401080150e12101416c8dec80db01b409e41bf80e2005c00685c50b860a2c17782c90586088c6b181371b021dfc6b782290b8e08bc127837f1aee05dc0df86e51acd08a630b856b17e209a2111c0710b3a166430b856b044615fc1148789029214a2114c12d23f237746f185c30b8a095c34f8dcb0812148428087f922ee343a111c12d0b86)) (q (ReplayFast.packedGroup 6 0x5b423748a7a236146c8b548a5830e18b40c1489f8602098a44ec85920fd226690c819689f713ec71748978812229244ac8951a6e150c64048958a7a14dc63e488b8b6616a42d785b51d5214ba152c58f054a16442ca9046910f12fc22648838b4a169c23a8d5090ff15a423c8d7a90f713c40e1850a8e970a5c8f2865b0e96075c272862e8d4b1a9452b845d14a102ae441888a8087010c055487992da43da021c04302da059c7ef487585a610941be486d80fe02147f646f183861bc40ff47938b9e1e4a434c08300fe0214808485fa282113c89f485b889e451a42cd169089e45c242ac10908910bce1798b88909f10646044367885e01241b344258c0616dc211c425084600d2378d1f9038601440f684ed0de11f462d887d09097233c47340e981d237dc0f640959e0a025428742fb85d6178417d484780ae07b2422c387011d1f762e084b301f23cc23ddc08b233d18fe3ee87bb1365043e20c863f08aa050408781a8908343c410491089077325c25989d8906f2b5c22e8aca9057113c1c448278306063425c8a4e9033163c15246fb8f061bec1c447ed8ada1fb436a8830902b16a42d9852a886310c453285651a7520462b382e2900f0c044ec4805853e06d23e4c5d30d65109e213832c87ab1f2471f83d48fff10dc5ca47fd84262f2a3fcc54114051de617781388d871cb4130458d8e3e1b0c36687790b191fd63f981368fdb1fb428447f38062007c086416f828e03e40b747ed9a6a079428847e58daa4aca3e9c7d30d191f8654489b301f22eca3eec7bb13151f4e92581968f771eec3e989c08fb346cc04a47d38626264a3e8c0f31a7d16362c693468f9f2e7425889a88f930c1c17b47bb86160c1c4d24633835618ca3dac5b3053e4aca3d4c1ab11650e1665c89db070a32620b7cd2502dd09ee8168c2a809703e4025427784f609dc87c47a782ce18ca153ce63054d04ae1778f8c809706ac0254129825204aa3d1ca81175a2f244d5838517a91e7e076838a8f3316a42d785b51c2208b23cbc39309451e5620c84528df30c4c37c47938ba2172c5a846f7a5d217745ba41098202042401a419b8322066a2f9c4b70be50e360c8838c848b1594122402f805e1bda372c5b10dc91e262598c368f070fa4771466788ee199a1a1c59d06850936175824c8447034c111446389ba118a3bfc0c10f050616145818485730b9c15c42518ad609423a7c4b71a3d1c8e03f87228e5b03445c8472b8b56168c29483c30c06102426282268c533bb431442378b7e08da38ec56b0f8116262e085888b1f16fc2c746ff8966464a37bc01b248d1b962119338884312f421042498ace0922128c2fd04a11236255848c870b12cc4e8425f8776097a0e3c05b038d066e061819a832f065c1c2454f8466153a34ec19f1be1011e1d48046868716942d985ab0685042e08581031a7d1a662a08cee8d2b0f64135454d83561532349c4791dee384a33fc56b0fb10ade35f82b68cfb176c3d4467ba40219e616b852c8cef15ac14583d904a119d617f92d48cdf06ac19b4667821219761b884488caf090408f463b85fe377c485463188e6216a311c0f525a517ce6d0928f1a3d17a62e2893c8b1712ec51c45478b8e36d2112c2fd0449149e07c8fb282df03e4259816e8a4b47e409b450d982203e44e044c789ea08b2130c22d04c112665e08f04887b0c7c8a84427a3b20ada1fdce8d1a990fb608d82e482a3054429543e7834a13321f2c30b0c4d0f8e8de811487b307a40f6856b1b910f160c981b0873b16cc14f829d1062376a1c9c15b02c2068424e439194f246aa1c7c4b31fed0d6e183831317e90ac606e82b086a7062402a818683ab0bf40ea415d81ca05721a1ca79073d0ce62a08c7e85bf2bec58842d989860052165c56b1c710b161ad83e28567158c65542758b824632139d0dd041e3db2126c4810bc217ca114c301030d01be046806f07f50896145833881b301bc06c421f84860aec151420b86de11242d88dda839307249374145843605120fcc30d18ad07c625f8447078e1a420eac56b0e6106fe2a08d2a82c7069c26641518b66169416e411585fe0cf2075d205003e460a000c2df000103660e1824c80d711842338c06800f154c0fc40018002144c06c400180d63c4c000806f03a90006010806b1e2600040038d9f1b3a083c10a8fc71f8a3f3433d920103860b2c1f382bf045209347e880eb11123f4a075c3fd1fb103660358f13041e08547e38e0f1f8902fe06a81f080d702fc06a802100d6001c20280bc817f04547ec402381ae19ea000c031058a3f4c0df8fc100020f9c1f480231fb100067e181511fb202fc00080eb1f7e058c06c81931b4d00067ec80bf01d63efc13980eb1f7e00047e382751f9a0aac1128fcf058a3f4c2278fd7000e0b64105821e844b03ac7df80011f8e058c06c82b3044909d60758fbf02c60364112c1510c75008e0118fd483830fe4011c49b1b7500067ec80bf037e3f041628fd301d63efc0b180d9004600a4017800707e63f0c05e819301aa3c4c000844f1fae137c263849b1faa021439540019fb206fc7e082c51fa603ac7df816301b2369c000808507563f547e8849b232d02fe0118029000e02fc1f24151805e020c0a841bf838206fa10fc1331e2507060118029000e389c0e083f51fb506fe0758fbf043e) (ReplayFast.packedGroup 6 0xa7e23b840904f613140d0841d096e128c6d08d750cce040446a410b9222005414f810a86a702ac021854113ed0b2e2a08f2e853f11dc010827b0be60f8408e8005021e3acc0fd85230246107c14f8188824711dc03b8371079d043e1cb803d0fde16d433388cc8217244400a818f015e048c0fd84770bc6008416585290b6213cc223810b0cce215430e863b172207b408742cb922200540c7811d024607ec23b8021072e0f0c48b41238bc6048a0c7c02104f5048e295852d102a05442d882e50246063a14fc36906b907c62d8865d0fa1042e2d8810b03e1063e7ee83bb089106262e3841f11c505462f18150802b244400a80ad8ade02b2087c71d243902b64928409128e1e840df90e52535005648884050029008e5b985290786043a00ac911002a1024262894700420a7c1fb81a1031e02bc011872b03f60aac11680ad09720b2c48a89b9108e0d4c0c443f7899a133c23e840a870b243c40a840912810a7e488890f002a0084204894702c625042668925098a16d42d0829f053a205441c8799034a06842b7857f072e0f0c1e083f70f4200d409b84a3127a0154381427b880a044620680bc802b005448884ff055600842048405081a02f40c780ac821f0f0409e40ad82220e1200ac9110812005408782d5058607ec27f85e305560084202840d017a18940c782cb124a47243ae86d1060a2fc4056893d12aa0c041408846815b18941828021187202b42b784b909ae127c1e08528846f279c6678533159d043e4888409080a008420680bd023a0aac27f810f08a6273449285bb23921d543ad92cd0d9e09ec4908927094206fc41a841509b606ac3f0898f046e280a13dc91109fe10242028021081a02f408e82ab021e114c0c78111939a249422a8111187223dc3d192bd061609ea22ac92523921d7436889cd125224dc2b787a3257a2f2c2b091cc88a705540d4410f831e24948e487550ea630fc38680ad124206fc0878cae815b24942f391c90ea61c343aa92cd24761e8405691c90eba1b44494929b176a1ff45674111a3921d4c3868755259a27342f380ada35e20d420a888f015a114c22a81112352011a27fc409128d131e27f8cc08943150467940159222243c20489250042103400a830512a615bc2be857f017a1894250869902ae16c427a8e3d098e129491d8c39125e211c1808385870a2af234cc7bf124a16ec1e183c1261e03d48e48c390eaa4b6c49090e5259a20d434c865e8943244400a89530c4a15bc3df8305081224942dd894312a223e434c862b0eea35b426b84a107ee055a4a9c5e3122200543df830508122494295852d0b620fdc4a5923b11f247243ae86d112a60a043b889558656249a4a9d207129b15ac2c148f99286254434c88f89297189425248f9a4761c4a00ac911081a243c2f18021002a20e447c4015922210344878409124a00841e183f7129616d42d0829f053a20543cc87bf0ade15f42bf80bd023a25344a98015093a273430e8847240d254e3df923b240e211c1808161035125363df89430d3225444a9849d0c3a211c4a649538b7648ec323c6471dd925464a1892108c233aa4a6c1e90379252e48885e3081a243c01088f991f20b924a3c5e7235e250e2a091769283178c1f382e4927b43944974937924224a461c830b0a822eda497c7bf240d24ae30d8582924b172c49249298a82305a493c541186924962e789218a82344248fca490cca14fe797853f0c61111e27a8446923313340d084a2922f042409b44478b6213cc0848446908f098c4238266922b186c18091da8f47179c2a087a28673151419c40238042184c2c18023001a4872488c5410a8a312a34cd24d0d3113ee27d8c4a9087179c2a285411085071e0e3844a921f15e41cc852c88d711ac29f925087230fc41c8490b834e02f23cac0e502c108de3008297046d1b962e791850e1a3bb428b8794898712d43728796881712d427184c30815127e3128321034e04f424f8077084524262598d54920f196c6f28bca8ffb1ff41fd48fd83f6055a47dc5fb0bfa34f221ac31b01790a9e20a80f9054e10d247cc11d017923de23087a0910f221c4e144f989f2310a479c1d7246d1ffe255841725ae4b2a31dc6190b050d4e1a99204886f3a2c31d8dc086b710dc585843706b62dda21bc7ff060e10dc59648f19c2208aa477c8b1154238c454f48a58a7631ea443c4ad188d21d610d8bd08c63270c2588c48884312fc2108631020e11cc44384e300b203c44524027804e21d23ddc0270f75109601384248847009c21147d1804e1f4242ac02710a9071e01381c68213009c08447ed804e1fb23f2c0270fc91ed601387b48217009c085469d804e1a7231dc0270c750e76013839c91d7009c69f43e3804e0f8a474c0271b55238e013933691b7009c69a409d804e0272216c027085923560138cd4919f009c69048cd804e4c6a465c0271b8920c60138830918f009c6f848c5804e379a460c0271321155601385549177009c8de40bd804e02f2205c027081500d60138034883f009c20f48b7804e46022b3c56703c21f72070c0f901c113ee2b18c4e89f312cc4e1423789f613e427f823689cf077c2738295244640fa45acc5f25ba31f2459c479238522c63008b8a8c87190c26d489781f2403a013c897004d22be6c3927a915712dc6b448a988d2))) (q (q (ReplayFast.packedGroup 6 0x171401085090b6216ac2d281c6899715a45ed85e31e864914276851c893317f4332856505c50fee36a86c30a210da61fd85e7002a00dc1b4833886fb0b9c4b14369802a15a41a786d50b8a00842f18f43248a13b48d987d900be0da446f834b1d7e08b437884990e5a1c0c13387970c220df46fb82bf0269126600a8f43069615fc4e243fb802a4cfc19c410382061a4219fc1a70995046e010883111b61422085cccb24b9009e08d8027002a042c170c36f2515042e085833f03ae046c1708015004e008424c87ed006200bc929823723921d548f29331046e133492983fa899b494c8e48753230a2ae43d08771247a2a541858a8287f747243a983fb17362e643728ba0893308dc929829f0f7e49748ee8ccb07f6234c29d8a28853f126429d829e893314ec659446b8a7634ba085c11b004e00840858674867f0054013811b0ad2144419f83c707920e5a19fc5690042144446188308237009c00a856902360ae61b78477067d046e170811b046f08dc24c8461099908de233845d0a76341208dc027080a046a0dad1c90eba1b443aa92cd23ca10cc4478595046e0a8c4c08ad7151e18cc53f411b802a009c17084d70236075c01087ed036a494c1af89cd09b603d41e483c7263d046e00a802700420e7417084d70fda06d4235835f023600c44e682b90ad2171428585b10b5616941ef81b705ca15a428585b100421fb427f84f301e513fe92991c90eaa4b3407a843b25361332235c1b5004e008400a84d70fda046c00d82e10ad211ac31781d706be0f2c07a9253139a136e8e48755259a10ec2988aac836b009c010801509ae1fb408d803105720b841ce85690b8a14242d885ab0b4a06d41ef84db01e606dc17284f3833e487c8ef894a89b704c4096874289af273417084d706be494c8e48755259a1efc92e91dd2532149c29d89d489af00544e682e1253a1efc0eb9253239249743aa91dd2532479437f865b11a625ba266c53b19c9126629d8cd285730b84013801505ce0ae41b782e712c60054013856905c20ae41b9846b0c5e12641e483c7027d127e29d8cf48867353c219446b804206d408d88da857300841ce85690a121694278810b0571112e5d4846117550e5e07f931e85c3005401383970ad235fc2f1924509460dcc2768021073a171422587e50daa109417084c508d6127a251c3bf0de23afa24fc01509da00842b4931f0fc911f6675846119b101ae0358c1508ba302a235c0e908ab04b411342e18236178c17086f1027603240744453a60204ea225c015004e49142b48d7f06e6178c0f3887b07763afa223cd0908ce4a62205d15d13bd0fde6a692bd0eaa3e0c94c4397804e00542b483c71afd0da62b48ddb10de142a1a9c74704cd0cd6182833523a10cfe5ed80210a1216c42788854836b16cc0da4027804e0ce62a2853b18990b5601085110a160dd446d42b983fe0b720dac5a505c221ec0ff40278bce005401b85691e86491402f84ed0bc600840138bdb24e623340fd8189006a107c08487f10369009e02f84ed0bc61714010929306f20d3c2418c5506963afc37885491bee1c8401382bf02750a7e2578c92843b0da446741f7896a187a0aac54102a904762a081f7023a3cbc7184015802a05462a0815083ef14ec686418f83ee0fe41c241558a7634e20a8c53b1975047629d8d2682270bfc25c8155035d008e2a085451149005601085e3002a0b9c0118409081e101c05e831b023a0ae433a8b73044a15fc294847302261d943f981348047005417385bb00421efc0a880230ade0fd42bf82b9031e0ce44b1833f1196172c18282ff149227348fb4023802a0b9c011831b043a14b416a8021021605442f38483044b04e409e804f21810876010870907e2160c30d88ca80470054173821d053e0b9c2f1802104f60474011421d802a3ddc33a8151080a0ce44218a49139a4af20a8c0150f7e0b9c2dd802102a20c1408583390b9608742b7857f0c560d044b1877505fe247a10ec01502a20c6c1738021043a22ec4958340843b00547bb802102a2042c19c83050b8e178c17380b117be0fc4524852d0a52087416a85b109e6042411284bf07ed089629f871282a30054173822502a215fc19f415185ce054414fc41101ae0cfa0a8c2e702a207ec33a802108ee09ec14f811d035217cc3ca8138844b005417382250cea07a42e385e30f7e16ec01080b101760fbc5ef857907e610141f892130e9e14fc52480a10a52087490f84f302120e5c22b872f06a50fde09a8139089611dc0304397872e487c1fb846b135e27fc63a43f783d221e4811905702d642f21cbc8ab0e1607da0d7ca23035d0e1620e84b7059f1e5c07284a284af008405e41f1815e4a9a091cf9b042a43ba087c2fd0ced042e18d827a8203171c301841d0b6d0056488810b002a00f6204840502c5005648880150216043c2bc8477004210342f9927f145604040fd8523007a0b0c091813d0272107c8fc835d02110406085802112220054087827b033e15e42068a2b08ee095c0918157107223ac08081f084af244400a810b021e15fc1e18f98821f1cac190811d08ee171c2f18021021e0b3c161813d0272095c03b810111d614a2087c477004214ac29685b109ea13cc1dd88548217244400a802102160e142bc83f7034a043c1cb8eb2870b00841c2839783f6) (ReplayFast.packedGroup 6 0xc7c09181b8815b01b40538027015a05220d9c22d108d047600a831f0afa134c2f382ef014e06e461c83c70216452c2e8811c829315ac18080150bce0bbc0d981490afa0c7c89d82171f3506ce00a82630d620e020a4c3c30de214b2013c0a7081a009a08ec4c724b901ae17e856b06a60612013c06d014e04740a4806b014e102411b80150f2647243ae86d1036a009c23581bf035606cc19641bf89622a644e88c10836b00543c991c90ea646143598015036714ec06d406b814e102408e80a700da00540a4924503ae3d0c1af81b3050201ac0da8c9d08f906d621985268367179c1778f430daa07f48fc8f8c80d727340d9806b193a112c4838aac83671e4c6a681b50eb61d7436786d109fe447c9768a8c829300843f6801b0daa15ac17e828b246a29a208ec0a7081204742be89470ee206ca08ec0a700da05242048947023a136c3fc84a1037e274455e4149802a179c17e840905de15f418f81b3128e30e48a8856f12560954091c3cd0245036e06d8148838f168444541b9802a15f421e407d8372121c03e9086822745dc85f406d814e1024053811304160b8414f8ccb21ca1efc0368015066e4c92081c4bf1fd60dbc0e385b10206236a14fc0a708120a7a1f1c8311bb50a7e0368015053e08dc94892bd25363422105c06d02a1055696c8cb0823b179c2c74113814e10241f180a7023a082c22b8112823b04740368154823b0f8c03680a70226115c08e820b9fd60dbc10584f10dfa4a7208ec5fb14920472089c499014e0f8c1b7929d1fd613c400a806d2522127c2538112893f15a40e381e6893301b416580152522044a1f1c3e3002a01b494889cd022714ec08943e380da08da19bc46b08ce127a171c5ab019247e46ed41138932330a048d1f9253901b60538409014e01b40898e1d0122005418f8a490bce07a42be82ef21de02ac230892108c215f4389853f066e24a2048c0a700da0b8c00a802107c6024222ec10708ee04fa089c0a700da3874089845d0a82330222ecde10a7d044e2a08b9e81230bfc25f928b020e2bf40c6406d814e1024089924503ae0b8c04884a7002a179c872923b04ae180c1fb911f052a1a94223806d02be01aa223c5690b8a46ea1fbd2a91565044e0538409128e029c204811284af2ccc2578b2e82270244089857d0ee206fc25784a08227008400a82e307c6024491d8113014e101412b4091814e1024048410b802a14ca048c015014e02447a1856906e649140f3887b0cf215bc0eb87bf02160fdc41b847d08ba16221fbc5bb088e191a085c015012249147a1879303ae0d7c3df83f702150f8e05780b1064a0f8a048ca490f7e251c048458f8a82163a0d9c1b30ff1163e8d784b313a516262338b628afb00542a081288367005449381bf094206ac2338549036614ca2a4c54117ad15164b889728a474aac45b445d9d4e1ae42dd911f088e182a171c0a70a8a38747a1924506be075c171840913990b8e1718523002a1e4c2a48ab909322ab422e8aae8a9316ec14a926f223e1ae48df858908ba15f42a489ea8b134a6467c860a8afb03e422e88190aca3282291c0150afa29c44bc8a7323ba2bbc22e85228afb265c59780f90552163c2b28b388a9317f42b2865e8a8b1514053854108123cba2a2ca490a8a0b8a048d25d0ba202422a2c0a70a8a14fc2dd854111f6197c8df926f08124b3c57045458a7e17442a088fb24b914fe00a85411669024600a85410122162453b45338a822da2269c54111f512662dd91c909321d52053c53b0a8a029c626414586a6098a084c4b301f2399a053c145122213b405386d5004222f420f856d17b604242a284d3002a051448884ed0fae075c590835b1536179c14a8ea7223e1abc8f2870f23ae1b5c97144d38042029c0a289110ada1b542768bdb117a107c0848145122213b42b687d705fa0a2c76f84c389a6461a0a2c5e7122200dc2a280a70a6649140eb8f43002a16ec33d85790e6e2c842618457028a221c298c3851ae9051645887630c164a1c35c8ea71572284c555814514f5130e00a85451222029c7a1924503ae179c01b85310cf615e439b853306ea079c5e081c30986221c95e8b95139628f46438aab18de086c0a381ce8a63179c48880370a8a14cc92281d7002a18c42988b208a6728cc2b28c4e8a6322c42dd860b0d723a9c477451d875a3e8a269c0d104cd029e4888015248a075c26980a70a8a2f9c6308b23153a147414a8529a492083427cc6af23ae46d2053c9111e860d7c2f380370a8a13e462280a718a5149e565911f168d13fe5878b3f18d626621fbc4ff0b2a0fda291ce2f1ab2105407c8a72886710cc25984af13f510ce3c991c90eaa4b34447843316a113fe95e8d4d1dc24772219c433223e105456b44d389fe134a28ecb231d4e2a7227fc9111e86179c01b856905fa0a2c39681d304cd13ce25a879689a74cfc488433789a60cda26dc56b12c60a2c19a833c83f713b40108bdb0a1249cc0fd818889af0c042f444cd80ae016c0c644cb89da3afc1a5927283130db40c443ed83de3afa1b4c56d0fc90b4e2d283ec82770afc169813a831313b41ba818886730fc41fa89c4804f14ec5044015804e102401380150ad200841b484bb17b6071c19c86d505ab107c084c10919d1071e00d8375038e0b5219cc01506d2132c19c41c797b6)) (q (ReplayFast.packedGroup 6 0x16c42d980f28c4715ac44f43198b7a18aa04bc623143500b6016809703be286a016c09714c9003e00f802d006602c40fe864d000a003c90192771182089a058c07b0162480c18c46ff89da177c900927281ef03dc1f246fd8aca2baa34dc56504361a6c96546f7850a076c15dc24505764ca2269c4790bdd0cd636886b90d9a0cd20a3c1472001078e0f281e3006906de2d285b3036e2dca08ec11d09a51b962b486c28d9f467464b465d8cba4512361d0912305083e3618217041e43fa361cf8f041a3dd2352c043134625d44c689ed1392281c0ed838703ea436234ccc81191215c46424697a19a0834862469180be01643e0467b873e09b233bc31f000919d62e08f308ccf078414b85ec8ccb041c393465d90b641e2323c85f20e5000e18f800507a20c542a2800286b30d648c14633a1ea084c8a144cfa232083c7d3441f9dee11220add2bf02b62bcc2524397879614221b4c56d0bc635fc78084ed09460e5c1b442d5897611cc16a841f06da11121cdd21d0736133a153c1db054d10f62b88565087914562f18f43248a132c02f85148c630d0c8ff85088c5716fc2e08ac48b1b1dec313448d861612340a3858c8c47295407c89748c3f17546e887288c37077c0ee8a168c230d842fe46058bf61cba2fec4650ba60e1c17a45f395c63b1c564453f8a7e290a2f4c1a115e510b605d857a843b087421645cba3ca1b142e544ff9e3613fa2ecc5a32049174626281a88b9f00cc81545cba596188c8bf448d828e1232286cc2f1822143490745bb852a0a9a298c5310f8116b627b849e8b2b220c8f540e981ce03a20fdc93903f5163e2e0874487f715b41fd423f8c1208fa035c28b00d50a9e25982a689cf170427345898baa35e214ec29d0f6906de0db82e48afb474c5564563a3f204b4226454f803a080219bc301066d14c602a8272814f11cc05342d1993a0b42286c50d1531029e2988d751b420d34053454985fe48ba0d7c4bd05fe06ba04ad3010129151e07c92d72349151616f835b070e036a219c1a1017909ce1168432842b09cc10a82091efd149627181a50a49150610791028a7f12bc51f40998ad60262299c9d9095a32b2293ca5514b611645304523a16a33c2289c513169e17645b645138bb6177468944ff9a0e339a26dcd171a62116467b43e391b60f8a103c133040d134e4fc89e308b227b2263c5d50ba63432250c40b1169104e2de874087b70d447be401788260f6c00b449fa336332224cd163075a4592243c45b13c511f61d4914a88df11bc7d083b122c511be1db83a91f4511ae1d4916688d311a4189830d16f111a657b830b1619119e31f835b05be211406d4461a2d60ec47d444518a32145c88a435d8b4e16941ae444b8c062072209cbcf185e0c1c5b142df85be104a15bc5d70c560adc3bb42df85be0c4c57d8b7c887b17ec95244339172098a205c40b086633c2215c42b16f60c2c1868af888670d8465f440b86c2325a1ffd18309490fb68b691370aa645ca0fbc60303ed0e0e262915e8633180c52c42db8322064c18c8ebb0705023e76a83af011d010e0218ed484db318c70c8f16840f22a416d407d811e3b541d5826d000201f40b4903080fb410c1d590448087010c103807c87b30f6428c851b22b50f66885851722250e161ff867886a716c42d38522807311a401c846e866f180c25c85e8866b1c543d392ca865b158c59a430f992a12bc65a42e38d3e09aa04cc7b1118a026405e42e18fda00da168cf5b191d0b2e2048036804f009c55f8461158501b6609806c856b077c753418f8182063a011c02311290a7e2e786f6853703042a74237833e487a017c031005d082e040886c837f0b443cf41b98c22183c026804f031906d62e08604836717ec228418f808a0c3a0a8c5450f010526065829a82471804412411d8816119c4ee41198ad6151a053c38507be02ec6d1818e80db213c603402788ce4712003c06d014e009c2b582b9000e0542085c36f2539001e053806d004e001c18084bf021616b48d0410b8ad647a2003c0a7081a009c036856b1272001c17e828b0366007491a810e800f029c013806d0ad624e4289822f002a179c177857d063e042c2bf9155000e441c29683c3041e3e6a003c6b103fa44b401981bb2306453c1f5800682170054036831f004e15ac05389390afa179c17784090596103489d810b02321874495856f023a115c09181ed03860834883412386e2016c22641198e8e15ac0a283d90d6201447c6410b802a01b418f80270ad6029c49c857d0bce0bbc89d821321dd02b60a981190351009e013806d0ad6029c00a8021081a101405687ed0daa042c7bb80ff050615ec192883f033e13b40fe8c0307d9042e053806d015a00542f382ef0216048c05384050af5048e03680ad0daa0054053802700421fb420285e705de042c1008123118a052434b917482934a748fc850282170b8c36a85c50ad600542768f43248a07bc8fc888b116e042c2bf82b51f19042e00a867a815b029c204806d0ad602b44b18283029206140eb8947066a042c2a485d1266647220a4c06d12c60a0c1828f770ade15ac10c8947066a042c2a485d123921d5436287390ed22ae47038ae8815b02b40a84123929a01b2056c5e7002a0bbc0538409015a15fc4a3812324023f740dc41238bce005417780a70afa) (q (ReplayFast.packedGroup 6 0x69484f906b02ce050a02ec30f00b9023648c84c480bb0ff426f863480ab430c02a80b700b90156888910f00aa069405240758182009c82680410119017602e80df1ee50176049910b004e413403a86490c9e1bb4338805d02ca05b480582390936444202ec30f01c6442402391130afe0fdc87e88e9008a0172071c34d0382444203ac0c7004e413401d910b076201d2049c027209a427c06e81670322037c7b9803b018e038c346868b248248b403a814d0126207a071c0df1ee6031c013904d0076427c0c8816708ae0fbc1e8830f0362134420883a500ea0e343248585242a02940cb906b034a444206fc2992221029618788e8812712148cb4055804e165a022c0cb2501009e049910b07e202948d58093221601540928045004e0d546d887f2814b1024013403f807e072a049c125221e015488483a7008a0c3c4d3900b01264434052906b02423dcc0c7877f0c921b4c88887832186069422340a5812644341f4804500aa4424092910f074e113c49186fb0de612148d381970f2a427a049c30f008a269c8058125221e009c268809320d6113c88890c3014a1fa484f40a58fa6066a049c125221e0154884804502423dcc88882c7014901760cf910680ab04948878045004e134416b910b0e5a402c02a910d00ba03fc7b9877f0e2a193c2278671222241ac0d290c30336368c84f405d85ae442c092910f075e030202ac2d72216049488791f91ee60ebc09291f91ee60114396900b05ae442c02e910f0efe192432792150ce219cc02a8429021a038c072906b213e113c0cb4055824a443c022802709a20a1c83580e322221e3c049909e808b3a447478027008a402c1878055115d03068fc8f72808b04bc84f81792186041c7b980452212009c25e8e910182443c22083c701bd030604480c102ca134418782d722160ebc3bf864b0c9e195433881b1032a444488383f30d3a155487c829b21f904be86181071ee6009c268819b0d1a49043bf81250772443a092c02709be444208bc3bf0ed9041e022910901ff0c3c09783c9024211da06fcd8f06ed011602280c3218501160138045221e037c835812f02ca13447b990c3078a1a3c34640df824a011606f906b008a0f84052d09f004e13441da877f0c9e19c4049c19b2185011606f906b02ca024c88583a7008a02341f04093a18602240228165004e134418780930ca619643698671036202940ca9111220e0ff4739869d118244343ea834881bf009c022816509a2024c32c8671078a430a046c77f01821daa013d0c30296402c0a481650e1e442412f83a5029e442c1a28027221e04bc7b9877f0e22192411786ed1bea444c2bf853f21f9009e387910904be05240a5814f08ae0f3c2fb8107024241ac0c9910b089e013c3879109068a01a40a5900b008a01fc0a48117011a097c07f802702ba1d6406f909f1c0a44420aec1bb03b20f8c0f690d6829f402c061804502ca0e941e189d71ee5009e01385f28297053c0a4c107022e1fcc8c141178292045c092c125221d045e08b900b020e05240a581172016053e02a8dfd0ea23a3c748817e8297038c1bf411780420524090870f08ae097c1e78f73221244341a383a5031e030408b8365045e13dc28090d700b607ac86190f902d208cc84f90fd033a1c220a4d06b221a0524887815d009e016c281414984be0f0488583e9025e3dcc03280850e1e44241d2911102920594861814387e600fc885802100ca0c3c0638193028649d4444864907b2053c36f8269220e02f418481a10296427a0a4c25f0782442c1f4812f010a0e9415686490dda1eb41ec8269220e430c0a4870c82bb41ac12f845702ba113c88583c302790576835910d0e1e442412f83a50ca20f0c88583890dde1bcc32a91a7032e427c0ae816502ee430c80580451e41057612f83a50786442c1c486f3234e065c84f825f074a1bec242815d03424442328d06b04be0e940838f730e260ab43249215032e1942156cf730efe3e3428182ad20151c4e3879109007e097c1d28165031e402c0bb90c3213e22640e5470f84be0e941e383c90776443c7b9910b0e4e41ac227928f221a1c3c1c4900b0de61cb48d381770e251c9e888872187e60f9a347d24124e913e614a84f91d31097e187825e8ca33d7484f447780c204f21f0c1211ee5041e187810704bf4414888410784be44241f0910d068e10a418783a508ee443c08389a7201601141b186e30d1e1bb4328877f1ee60f0c090910b105641aa1f0c30f07de1044809825f08ae36841f0425f861e097c39383c908821c842bf8f8c8e4f0c3c12f844108220fd4390c5f70a5a0f6438ec00719891c561d7870e8e27065c84f470f90d61dfa386c57f21f91c2e16b910a8a7f08cc11d90f9262e435a223c169090a057484f43f7832a44441349106861f035c87e80d525e5095e36b90ec82ab14fc0aa870d061e1c2c37b83f682ab001c1fb84a7139a48ec301844702aa22041748257052a1c2c387831321c91c3e187853f03c2086c3b3453f8a7e001c44045cb8b961dd2386d34517f91c2e5ce84af172d14fe29f89cd094e362c301923a872b116c59442db85b60e522c7c41701f2163a311c4bb0e4d08662e086010c161b3409181d704ea1da414082190c450a962df82a4899b12f417f8251099a043a381c5c11c8519361f9890a8c57) (ReplayFast.packedGroup 6 0x13941a7847f00a6008401a8805000e348c289805900ae2aa202cc05718be31b44e4858f1655015e39f807d13b1010e02c803b08fe006c02185690a22016c02b82cb02c213842b484ed081200ec1a185ab08fe014c2e2840700ea289403480a9139214ec4e340758ad213b42bd858280d301f402fc00713b1016601d847f008615a428881e50b560b2c2e283030b01010e01d847f081200dc01d847f00be0164277840908e6351c00d805309c20b142b4834f0726001c27684f103fe010a01dc569007601542d291c30ad200ec02a80110812007c276839f09c6007425d84bd00a601a4003929d0e5a351c09b813f20de01d4177906f0592010e02189d880eb094417381ff0d4901a62b4803b00aa102400f84ed073e014c0f2805f04da001c6628699012501566c1850a807710242b4801109c612ec25e860f081e014c2e28b8f0076142402a85690076142400884e3097610241bc834b23664a4c5c781d7081e12f491a86c300a617bc2fb824103fe0bb43ec85390cae41bc1c5842d045a023c03a863f00d211841f691170a322812047c35b1c4a272c4ca89b5259225ea02ac3792526079c3ec8137027e015417782cd05820d4203ac08f039900ee20480530022138c25e84bb0ad22e3c2d284ef238613b41cf850504da00ea02ace571eee20fc1414053881200442b485c500aa142c94e85ab0b661694029858b14d901562048051081e01ea01dcc4518a22a6c4e18909188500465ac80752576069c0028011050601542048007007501d62e280112576069c0028d870506069405786d500aa23fc2b484090b0610b426f84dd07f63d0c0f282af027a0bbc29282d501d23c1202ac01116b201540d3828280ab004495d856916b202ec0d3800500aa10b4060858280ab15a42e292451e8617bc2ef91f50f8601540f284cb08e20afc536401180ea004426f85ee802300442b4839b16b210b42c14075802200e60038c051576332452586f717490046008840911fe4aec2b485c509ba160c5ac8555034a137c00280b680231c640d08011085a49147a1805f035e0284204857f23f247f428a920100720de201dc4dd0b8a26e42b481a5243a09543eb86d5248a01d42d881b703fe00ea060c5690b8a137426f89b916b235ec12a921c816f289411240a5957215c4578409f96862b1c9378a5281272e4c6428a3b155213ac37e4075873e13241ab850e80d30ee428e4065805a39b2031cc411a6606ac507405d88b216fc302405589da14245dc809a809b017c1bd8475013d011e27f84da808b17040e44041850a0c34766403f985a34c45308bcd0dee2b8a01dc2ef00633314038846c804f02cc0d0862b006900268618055221a444400483e92216009c1889108804f444402e8055221a00241f4910b007e443c013904d00623dcc01d81cb0c9619b4217834706c500c6888805d00aa443400483e9221600fc8878027209a0f0c3b69109085e01040d2876f0eca17d40188ead18be005408f4041804e04e201fd10f074a1db41d9910880130174887800907723dcc01f91f9221100fe02e910f0766002601f911300ea441c0ca805d221e444402a910d010a009c826830f00123dcc01d80c70396018c327827104ee19c487e87bb008a0684805909f049e059c15893232211002601f911300ea441c02e9111004e0c3c0238009008209dc3dd81a50271002602e910f2222009c8268065001201a4835910b022e44242178092808f032c3864041a22200fc889840100ea441c0ca8055221a0214013904d061e1b7c34480452016021c02081670866427a020c19500aa443404286df0d120102022c195004e41340b68041808a1c3201fc075220e065402a910d010a009c826827f007e4424023900b0082030c02680c100c7018c052404d807e442402e910f22220c441d6910a808f00fc8849111061e3a3c748804d074a0fcc99180470e59013603a910704fe065402a910d010a009c826804d1ee6018c01d80c7014b48340e5404d807e4424888830f1d1e3a441f993230e5a0f24023c3010ad64664208403f80ea441c13f819500ba443c02a910d010a009c826842f007e3dcc0238065001241ac334900b009a024e02a910d068e009c826804906c61b8c37486d30bd60f5c07e848502ca059c837909e808f0154886808500ba443c03a9107032a09fc01f8f73004e4134023804d2016030c4308d44809b0e9434f404780aa4434042805d221e01d4883819504fe00fc7b98027209a10bc1af91110126030c065900b21fa013412d80a50dc61bb4023910b0786154423190d70a22113421c40a580aa44341a38027209a0d9c280899b21ad024e02a910d010a065413f8347004e4134217804924b21b9c1b1403f80c60ed4063920d007d01d602e8027027e009c826805d221e01d4884842f22220c3c04991131b8e230480580890cd2037484f4093804e413403a9109009244440d3830f07e6231c87c805d04f2024c2aa8089010e427c0c180a920161df441e4093a1f209e402a910d0aa615bc013904d221e442421783b30126442c1e1863b089a3172049c0470a2e15da03ac0c100ba443c03a83af0e1501d6013904d2222024c805816d00e9024e18780870c990176888805d061e0a4a02ec3c7074a0154886805d22160fa40428027209a0c3c88483f3079a3dcc01080bd0342))))) (q (q (q (ReplayFast.packedGroup 6 0xc042b581ad02f2004c33f819911920204042848f0e3e1b340cd884d163e1f9a0cdc081010a123c38f86cd0106359442b4199810202140418891123a2e7464790951ac902760d3809c832f1b342c6417982fa05e20a1c4bd028605e60bc8d8a8327423491c417980264cec11692428287021403f80830286004c95b91888287043c204847f02861fac00888030bde14d446c414388fe050c350930282870904210819302f22174429886308b617bc0a141938102020c3de87c70f721edc2ee93130fb506463db818f8bae4c4a0bfc84d102e4ab443e414390a6218c040807f11b20e841c3901f02f642ea087c10f0286054623f92628287043c0a8895f1ae21cf4366814310ed0546008894882872c7c406410f821e050c0a888e482ef355c58f41519192498c23c848105da05dc1769263090211e40a8871f0d9a2c7c0bf417782a21c6c37587fb0fd605dc3fb417f82a21c6c375885d10c6214c0bbc3950f8623620a8c081010a2f1c24588ec8287043c040808512762474931890d08322acc23c815509221c7c3668b1f1739043e47281770102021403f8083021e2acc49f8b9d126a1e6c58f86c90d961aac342855f1ae21e2446c8931191e18dc174809a821f0214041810f0f161f8c43e8873096217046ae886705d2205c2eb82ed2572026c4b188d9087a1ee2087c603021e05fc0c784a70962050c0a88784831f0214041818f21d62ae20c7c0810106303a0bfc10f24c6020403f818f10261ebc58f86cb0d0a11e40bf418f831e0ba404080850106303c55c87df06264ae42ab809b11b1063e258879082ff1e24482410f82fe158452482e9031e08b400e810e831f0a2c17e91a3030905fe2b0817f05161b5436183fb045a1cfc434417f8c12498c22b818f0aca05fc55c418f8c12498c22b87b302ff2c7c3628d5282f32c7c14b86c7237e49e20bbc5c305fe1a84225416b8972180c6c5416997a61e120b0cdc904d5057630c8272829f2dc41a0414da5d20a7c68d414b883a2d620a4c39f23fe3ab2058c1b90161050e17e88be827f0bfc4384139894e11140aa412f9a2a2dbc67a8a0919061054259845b2415049650480f919e90486460833c823f00440f441178c16104c35c8592821f0a0c08792032469043618086190de9041e2e082750246182c14081d70d9a44ac13140938022024a020c5d70081041627a88fc820712ac46e40ff8c021d2a07ec131040d03a62f181fa81c704cc2b140998602026206fc4b30a8d037625e851f0cc9032e176847f086d030e258823b047a05d2060c5d5082a0c2c1f2872903661dd427e8f0e816f0c7c054c603001e041204dc5690135028e99e863a802f02a42b680170146026e7a1924501360d2c37f4017973a2acc8ea85a50b92177c317801703ae32cc05b80cb162902de32d86af23ae19f2051c0c101522acc05b82ef074208d40618b5d1a0a30a406e847910fe075c18f8d2f10b2028a06ecb5d1a0a17740548c29173a18042b68ab30b82323c20a874b0dae1dd406e856f213a34ba06ec58305022f2c69740c381522acc05b82ef01822e7429e80c281972d7c5b180c78ae21b02061c6010b822c946228c730bb619f435e91e50e96196c20a81d710fe323a060c0a9002d02de36a82010ada002400380b70bee17c42d2862f0a12075c060831f002e00242368b5d1a5e30a4106924881830ef431840b79a5a2d82054c0a9000e2acc7bb8283060a258c1768d3316c2175c92281d70ade17345ce40a99eee02861fa857a812708b403a40918ad2040c01b404983c213a42b282970436196c0e785ed0d6a1abc024827d0d564a1c12482450ab215743b480c502d609fc1f5819924c9023e2f7807d8ad23d0c04d83bd06961bfc780407585fa0a2c261405b89d2104a02cc6b12402098a02bc3350c15004620480110dca12d42b48053093a016426f840f00ea23446f480570ad2014c02d4075855e024202dc2cf026d016600884b50ad2014c02b840f0d86127427982cf09be006c03d931e80af17142b4801103ee00bc19b8409080e103c01b873700a64bf416c88d109be195c0bc8d7b055e04da029c41d069d00ee07c82a48023001c2e280110b4615a42d2850b007611cc2048509252601540f38d8708fe0d7c0eb8457157627641c78c96808715a42d292b0802310242b4803b08e6010c285850900aa4a4c1bc801100a6258c8fe405380b60b9c0074011807610242b4804300ae0164239834f08fe014c00882270b8a16dc15e82ee80b300ec23984090ad2010c02b88df000a0d3c2e285b709c200ec23f82ef057e15a4285847308121424949805503ce04c42e28d8f04ba09540038207100d015e2b480430a1200ec239840900aa46cc94988df0a1611fc02985c500ae001401b8f05026a41bc0f380591b1e09740548069800e201a02cc4e10075015e2b480430a1200ec23984090a160d3c23f84092366014c2e282cb1e0a032409a81bf0b6d010e01d8473081215a42d584f100862e3c02b84bd09ae079a02bc4ed09e207fc204803b0b56010c029805900ae41bc09a805b0b6611fc17782371265016e2398569171e17140f382fd0b0101660218007007603d4239856908122e3c0eb847f08ae462c97280591fde325a02cc03b08fe2aea02bc03b08e615a42048043171e16ac2e285b314da13b41a184f109de) (ReplayFast.packedGroup 6 0x1abc35b91850d5a040c1af8f430c5106165648a8715be26342468a9681270514116801d246a0582035c37d0ada01ac36a809282a70fbc2bd406b9cae15b43f6840d1eee0fd40ca818500d60a0c41f83250af6054c27681ef038e0d4c6a141958daa08b20bdcc9f14fe19f45394171966e300464f85dd03ae3a9c35791d717421d841068f90825f0c3414a86d10d7219141958ea7040a46d2092c011050205ec0eb812517ee2a4c60c8171163216ec4dd412583ae0044140817b025e06540928d41156506565ae845f169504be0eb8011050204bc5ae854d133d04be0ca8125a49204940974195956615344c441938a7a0d6a05ac569016a063e0c7835b0a7a036a0c7c2030022063c25c8191898a133a0c7c3150ad2135c97f91da82bf0a540af417f800e14f4662417b964e271c5528c5b18e640bc5f74179956634c453082bb1739033e4cd80cf15fa144205ac551016a14420bbc609065e0cac12581950ee502562e28094822346cc94982a08027004c33140ef9992292c10d8ba481b313b46ed836b00420dcc46685e30b8a13b406c8105248a128c0648df70a0e046c0779301079503661cc80210bc6171427683bd248a128c064836b06e623346fb817701b20b7491081a3022105de077845282e7076c96f4171981a1194614416b832e1da20b4d1a501f2419a0a1c47124c5043e2b481d281e3085c2a040e1996e27646518c9701c22e9205cc0f9010b02e4154408387e610ca040c011093d0126009804880ff03d433a4013800e050c04280130f6605ac042801300fe1f2c5e986830e0e239404087b705f61f1480e87c681030214009816b00fe1f2c5e98683237e239475391a5056a075c3e2887f0f9901fe009808511ca00443e6847f0bde14dc46c401382d6020403f8083050a004c0b982470c1205c434286dd1879004e00981db02d606ac559801303b60774008880280270a140bb816b0026020403f808304861a8c35391bf0d0a2f4c0b48789021e0aa4417882301ea20a4078417384fa1b6c61e4169850a01fc041824304fa1b6c0bb87df03f2204a087c29500fe020c14281db043d021608780130102021403f8169125a1ebc0b98905178e1c7c343817a82e705e40b4893f00261ebc087892d095a0204042807f12361064248871f0d0e05cc07a80f082f305ac040808502862f4c3408717091e2324087c10f02d221f2087c1690026043c3d741779b5e2392087c16911ca043c0bc893f1b3603d40bb417982d2020403f890502f21b2c342817b8f12204a0bcc1690335043e0b4810f17a61a04943819a821f043c451416b80261e420b4c10f0102020c0b5816910e6226c6b286c70d9646fc3428bd3126a00444a28edb157105a6087816902f2020404187e31aca1f9a0bcc19902d305ac472808501061b2436586ab0d0a35c42af88d902d205e443385ef1b5e01f20b4c013021e1f9c0b4880300222aca0bcc8e50bbe043c040807f0f1205e444988f517a60ccc49841798102020c2b68f0103ae073a0b5c01301020214041878b0f4a05ac2b586c90d5635c42af879d11b23c040eb81cf0f0905ae009810f0102020c3c58d650f19050e087888481e312ec239862319d21cb48cb84e30bf2082a017c02f05c1004e472810f028603c42f0801302d602140418179060a0bac8978f0905ba07441154179810202140bc82eb216105e6312808505d6453a078c857002605e418f86770102021403f80f110920c1c17b90b720361b240bd817d0d56363c4a78d7112c903c60b5801302f20c7c33b85c3010202140418d6506161b3485b91350ef645bc35980f10b9223c20bcc081109a05fc4514013810206740098179109a05fe40d8701141a1be20bcc013033a020404181790fc6063c3ef417982d6064c0ce801303220c7c0bc8e0502fe020403f808326260c2c0e785d30bae3f9c0eb81e111b2094c78088328323020404181910f71004e0b581af002606e20d7c16b0f7a213404080830375004e0ce80810106004c5ce8d650d8a095a009c19d02d605e478481931c0a004c1fc81af0dae06c462b41af8bc2170c040808501061b1461f8d65091e219424b88f0833b05ac0bc8f0903260fe445187db10fa06bc0ce81b1860a0f9c110419d8102020c0ce82f8835f21f43ed88a30102212418382f7033b1b1436b8c5682f305ac0d8816b0102020c0bc87bd037621320bcc1931c0a0204041819d02f20c7c40b830d214d05e6040808302f1067604080830616477c8534193810606740c9807f202a05f475b816b035e020c0ce81b3109a06fc18f8817061a44e20dfc2eb226506ce0b58083037202040d985d5262606ee99687e6836722340b58083037202046b293130d921b342e986ab036623620dcc08101061ef43dc87db262617543e341b38bf6177c0428083122615942ae81b30ab613940aa856f208247ac2cd41b3810a020c2b2855d0b0e182a0d7c17b035d06c63ed887d0102020c9968812835f020404187db10fa204c0e781e12512253a0cec16b2425064e0b5921302d603ac391417985d642920b5c17900fe02140b5819d204105ae0ce817902d6020c03f901482d705ac0c9819d02f2020403f8ff0833b05ac262417782ee204a0cccb1f10ad05e6180856b035a05e4009867f010202140cc887d125a24145e3871f0d9a066e58f88128333)) (q (ReplayFast.packedGroup 6 0x171c0aa85c30b8a003421882810b721984302827d008e149c22c8245176102162e185c71a362bc467d80b91a6501c62e381550b8616e408e89f90c0a283a032c5c50b86003401681e908120a3c9098e6515da019431e80831d01019607a8d4b0b8e05542e185c5086219d2031c5c300863b2a029c5c50b8607a40324043800e01c201dc04300764bac0294061920e4b8436040538076014c175803b0f86010a029c03b008648945f28c53008600ec458805300c6018455985c100aa134c0aa407d8cee003c5ef8dbc80c72c94030c0530076005c62585bd008617bc22b847902aa1812029c05309f50156097860a8087010c6264053802e00ea021c03b0a6e005c625403b800e314201ac4b3007500a616886ce802f00a4933801725720bb402185f08053005c65e80288063227464f802f88a2229a014cdaf011e15a40508582802f00442b4806b0052005c2d585a509da135c2f882eb23aa4afc18e80b50145005e00880290b5616948e185f1005e005c260856d0e9a009c09986d509da07fc0188255042900c6008806b005216948e185f102661b5427681ff037a1cfc6d78481257e0c74029402f805216944594017805216ac19b80551b1e005c36a856d0a221a440ae40178ada0cdc02a80290b561714398810f236e16948e185f102660a0422b84ed0b62005c03581d70a0a009c01780310112050458d8625006a06dc0ac91d50e120494030854d07aa18fc2378b2080c3064c23787051515015601485ab0b4a16cc2d885c50c3a03b41ac849c80a717c48e18daf01fa18fc107402980a615b4285802904aa36bc2c183f5013615ea029c56d0a1600a412a858307ea1aec8fc861d00d6005c36a80110b2a0f1c2f791c303fe169c2f0831f0dca023404240298ada1aec014805500c2014c8ea87570fda1b942d383c723f2018c01384a480c72c6c072813680a7004402988df2366056a030c05500520044260856d00d600a46d78061016e1d32030d1d5028e176202ac56d00aa176445940558ada1aec21f85ef005216548fc844302921b540ff91c30bc201ac396873100224afc90f846700d60c7c0088190805300446d7856d035a01ac262831f0dca19dc6c7806300c201f402a802904f5021604282df041d021618f820f085611640788fba80ab15b402a86d5023501f605980ad0fd901862f7806080c736bc240807d00c31aec8fc806b063e15b4008818f014500d627786d50ada078c01a86910a21005e0088daf002d00be53e8061005e01ac2b68ba700c6115c2f791c31af617840eb8171010a15c45bc91cf15ed02165c388211609018e00887cf173a01ac5bc89a90356190c6d7846880c3179c025c007005f01ac0088c05174a333455d830b009600bc662806103ae042c0bf806280c30c2c14b80c7196e282c320404b80220382017c061004e1b54008856d0b8a13b47a19245002a178c02a835f03ae00bc0ab852b09960ef42bc8939231e021402580a50b6a0e7404484a4810b00841b4402f8ada1b540138061010a178c2768f430b8a0afc1618095080a24e405780bb101200ba05dc60d0b6e0f6c19880ad04f502be0308015002249140eb8f4306be15b427680550bc61b542e280a500960b5c4e24095810a0b2492286f109da178c0088037044e03a42418095026d029621281011096039a042c4ed00aa178c9228f430022036426580370de2032406c85e309da171401080e90906315404a813b084a0e0a030c06b05de001c013831f00e2454a018c3ff21221292013c6d5020608b40d381a5034202bc05980ed00c201ac008856d098a180c0189289035a1cc425384950926009c0a281d703ca0a04052842d02de1fb407980f51b5e475424080170b4a172435d835f0176044415486af0d6e47948c286ad0dae04d4215808505bd04d619586b30a19044609a86bd0e4a1364088845905be05ea09ad1e5026a2fdc9868ed314e104d69668bd9155d04465fb81ab12fd02ee26a872523ca4b34154843b157210ac1f640a58b8a13b42ef84248063001c00884c5020602cc017806b0c061b5411681a7034a02ec07680610b8a04440ff8cc500620b9477585a50d764a3c04684b7199a038405240318bca0bbc960803082231b542b685c509da3d0c02a84250e5a0b5c2f1826703fa3d5a081c01115e5009e0d280af0daa15b43eb85110f8213bc3488b910302009a076c0110ada187408187d70a2216c41f980ec820715b412a858307e6040c276857a82070fcc30e80110d764a3c046810303ca1b5400884230989040e008890280c301842d983f30b6a004430e86bb01db4a3c04640e7901e24041c787aa80c300444818011098a07c42b685b30d7616a42d7810301ce01843908011027a04d42208095035a120a073c5b30ada1fb407380ed072d040e2d4806b020647541ce82ee820716cc35d85a900c2040c17591c308f20442081c56d0b6601540358011005e0bbc16088cd17b6040a0b7c0110469051e0088595098102962e98ab3131a2a5c54380a50f51040e24187f4818f174c063406397e631dc4e48c89188a06ac39a404b802a01ac008804b195e33ec5f18a0f15e2018c0b7404b80d615bc0eb8185009626fc4d8830b0cb64be4357404b80d600440818cdf178a34740258c228207075c035810317ee051c5d8410380d615bc0eb80f90552) (ReplayFast.packedGroup 6 0xfa04bc007012d00b6003802c824b001c2994121800e16b208ec0072541046e003883a8227001c9464111800e493a087c00712d5042e0038bba8207001c56a4101800e325a07ec007167503ce0038a4a81e3001c55d40ed800e328a074c0071809039e0038cb681cb001c47040e1800e27e206ec00712e903660038ac881af001c52a40d3800e2982066c0071461032e0038a6e8193001c66640c7800e2f8a061c0071a3502ee0038d328173001c67d40b7800e2e9205ac007145902ce0038bb08163001c57840af800e26c2056c007141d02960038a5a8147001c50d40a1800e263204ec00713d9026e00389e2812b001c24f4091800e3322047cdb90019022e4f480f919a102267498090810b19ec01d40799a7a299c5eb8c350dee2ba2038c0710cfd01ce1b6838480e301ac17f86030c1e0a2c2a4833d06824a0c95a833f08aa061a037c47b24c501ae06580dd081201ac039806b081203741bb8065099a1a7c201406d80da06d40ba406d8c1208fc82986830d0a46fc36e82a901860cba000c001072101960008d8680c700047544053800226e2024caf1052e2f8a01ec0490d3500965e58231260d008e23985250c4500560088022801b003401e8bfa801b005400680cb00c6055400a8025007632946468017194e0d846578c9b05da17f40294063802a47b400640538f8632a2012c025002a4ae40318053007a2a4401e8b13195e17ec00a800d090247542f785a71842384c03684e680c7093400a4053807a005495c8c1e807b2ac40318053007a32bc30d92c880c70194253806280cb32bc0298065056600f2032c5fb0b820152031c015195e014c18682ab064e0034180856b1b16176418f91d501620c52029c0151b5e2cc2028c30b020d00f66538025802e005200cc543081200ea006c007001a00f46118025001a00640038c2308fe17bc29b8c20807b005400b801908fe00f456d85ef0a6e2b7201ec01908fe00f42f78ca8807b32bc028803d0a6e27c2028c537177d00f600c82411662174c185829707aa07d427c8167084d00ae1b0803a804b005c60f40198056006453a8caf004a2acc33789828033006400b802b15b632bc4c28ab30bc20bec96891d515822b745668611007500ae00c802b002e329a015c0191b5e00ac3579185195e00946128b3080570ad45984019803200960068bfa803332945cd800713ea32bc0d580f71a0100360068015800e32b2006c2e9000e32b4931847f257200ec00680170a862b6a006c017001a005400c8cff16aa225c4f84019a4ce005c66d4015a4ce0bb495c803b002a1f0c29a8cdc802b0034657926702aa0bb495c803b24c6115c1b0801503be0e3a00ac9e50bfa1f0c4f9400da4ce055495c803b156627bc5a98c8f02d233f2000c095002a006401285c50002166400681330c2a138c37880070b3a170c2e383c30a5e00ac662853700c9003600a80190c26185c01285c503d201445a2812d001a058409380cd1c8e1bc400085990b422304172803c804b000400a83cd001a009476182131cfd009640580530002006400a8127004a1024290405380020f0c00a402b9d3e16742cc85c31df214bc0154001802a003430b861300a60b8c0004053838a0052000c0150d3e005400c812d026600ec00386150c2e170c2e3818d00a600040318e331b5239fc0b684871015018e00385c50b8600b2000c00d1b96375411d800080a700ec2e185c714aa025c6f1845b14b500f600a80790032049c099800d0c2e170c3bc88a10241006600a8019007a0f34045403d8032170c01d85c7007a3b441d68052807b00642e1803b0b8e00f476783b300a7120c76b403d802a17142e3873a803317142e185c7081200ec1bb8ecf000e102a00ac5a10c2e00f40298409011e0054006859915e6069419e82e50032018c6c0403d811e00f4029401580a610340068613010a00540378582802b01c4006808f0c2e069c6c0833d002a0062042c0530812023c1f986150b3e0232038c01500c7014c204808f07e60e94006861715e613140b181a1090a0cf400c8e451c4602241c68ee71bb204c403140198b86010a00acbf10c2a023c1f980530812103404e800d0b8a185c2e186130032098c0108015010600b40a78e331c2a39a47328e7106520bca029c05300e20212029c0531b22023c26f880080a7023c04d805307fa18542cf859b09be023204dc03b0b8a171c1bb8ec1011e170c26f848280a717142e3837700760ee4029408f9b2a00340474095801a184c2c140898b8e0222047c2171d89022e2e38ed70113170c01440858b8e170c2e283771b0a01ce00384a0803300342e286170c26070c00c4071877200ea023c00711cd00ae28d8cc48033211c0f4400d8afe00ac2e285c30046006401585c50b8648cc0238007001a07a40168d6e808f034c1084019808e0064015859d0b321d941d083f1006600342bf852b03fa32f40038084808f00ac01d85c50b8e0ddc039804680a70edc7794047808e1d246c4404787520ec46c2402b808e00660438019011600ac714934303160b9c00c808b0056021c714800700a501960898522808f035c0448007050217142e1800d08120194218802d00e2011c0bc4089801a0a42042c61705ce014c14484350675011e2e2800d03d2170c0168d4b0b8e02140238d0f15aa335c2b38a5a808f))) (q (q (ReplayFast.packedGroup 6 0x2f2c028823101e5014e0038121094e008e07880b7010e048a010c0f101260a8a00dc0291509005605880f90159001600d806f002a040400d800500de03e40784005800a006c037805e803705440088072800b12f407a82ff030e01ac584920501d6006c010805324360012010c4bd01ea101c20782ff030e3a2c08a819f0179005607a858b19d2008c0a54003802a134c001401586be0054010805a811b16f408b405b810e00a4003811d0122025402d4087800e077c07840218006021c1e38371077647e4010821d020a0234177845c811b004c17f932310a1021e00a807380b2001a00ac0110006387495f924523f2005404680730a5a15fc043408d800600840e1920106720624190860c810f13b40ab812a802b000c70e8011257e49141ba91f90026079c0e1867915e615fc7cc400380061c7401880030e3a0dbc0684003802a021c00183c7011a027c05380bf0cde1a4c29b8821131102fe93185371801029e29b8cb2813f023429b8cc6811b000c1e391eb0b92498c00b8087002a1a4c04682ab186a34e45748d2b140607d414a81ab0252109a046c08d184e2084559408d825e19bc769898704264b22001c087002a002400b82ab0062016469c8d2724ce000c618866f255a27f433f8a62810f0bec04380170a6e2cd2043c2fb166d0056204801502860ccc2f080870022022e018805916c9021e008803100b230c457288211a71020e25480e680f71b5c61e403b875600ea03bc3870075003625c800c80bb180c00640238976008a027c5db238d010622c80c0805f12bc02e4029823604940538110803b03740d580cc801301dc6d791f9005e15fc101804f193e01ec8e185f70b4e04b4224800902aa0072004c0171b5e00a403b8009005e15bc0278409148e01646188b65008234e203dc0d500f5013e03b8daf005e080c2bf80d5009e01ee1e68133055e0e02027c02f009e00245fc856f005236bc00b8a4100f614dc688407b808214dc5a4404f9b5e03542fb812700ee00bc101804f00f60e1c01d84090106240c460851b20da113c88b40838a3620b203dc0d51b5e01dc05f802f040617dc093804f0afe008403d88c10c8e083488a404f802e36bc004804e80f719741069120806314f401d402f80ee36bc017807b010600a437091c30b4e47e420485f7025a11240048077017e36bc00b808703d2049c18f8537025200c4579921d040611443194031806222740f98bf91a222d24568808b09f1021e2fb812d001201dc05f8daf002e049c0c18141063e14dc09480870bd22272043cbf9176e0f545a440839b5e01dc017807b0bee04b48fc8009017e470c2d38449002e04ea03dc0bf01aa0f34099807b0a9e0f6203bc5ef02661f0a017c0bf001236bc8fc8017005e102401d847f063e051402c8c3116ca0c3469c40598a8600ea017cc9f003a129c0aa847901c617da00ec009005236bc8fc8017005e00ec1e691d52462169c0968449063200744088cc70bf6182c35c809f00b22acc52f91f316b9016622c8604805f00240148daf0a86007600b8c3116ca34e41868118801336bc8fc80d524c60f34099803b00f60abc3e1801d017e0804004884104120ea48794029803e258c0999262803f007c1e685f723f2470c6d785ef04060f0c18f8017024e00a41ae802f02a60164018402f803e0f0c8fc83cd238600a41ae85f7025a169c22480170632102409c85c90b4617bc6d7831f15e613140d084951b16099402c8e2513b61ca48ca8997157220844de4029803e0f342fb8127238601dc20485a71b5e15ac2f782030786101418f8017005e160c041802900b21874180808702a60232043d1c30b9222745fc80870d2e06ac4e7408797f2005c5598d03173a342c0ef8060810715ac00f83cd0bee049c03b80d52386168c6d7840508120c7c04382650c5a362c0d6817d098a06a405e402f803e0f342fb81272386035409685a3078610142048daf063e15ac140857f005e021c1328259049e266c13d8d8b035a04342e8402fa386169c2f78203063e005c02c8031120600c41ef802f0c3a023202cc0db009f14dc094402f8ad600c404181831c4a00bc02c401f9b5e47e400b80d500f60abc34f801d003e013c31082610afe088c09e841f028d04f6296831f026604f41ec80da828f088c296813b863e04ec01d814589320ecc235413d807604cc23e914c827700ec16f85450856235c094413781e2005c55a412f81d2005c5ff411996ca298c618815f15c901664d68989137601643af40ab95662e7405581228097005c02540d18a6e001a042c7430109024e07881e101e501d63c380b080cf14dc38e40598d8a479432d88f30ed100a62b58694802715ac17e807500d60a2c2078092801f0df40ea82fd00ea046404880290506003c00682fd05160c9c2b5822f24564a0c02c869f1b760f741d1848904de019c1e9927d05b6004a03ac029051615ac03a91871dbe0344128407181f2017a014c28b026e102409d8071022a0c140aa812f01ce00a46bc80c8827715ac206828b05fa024a09bc56b081a395c20280bd05160bf418d8115012504d607880c900e20c0407680e9097e02dc18585cb07c902260258301011103fe2e987c901fe1dd2036c1ab00d9001e0038cbe8093001c0244131800e149a040c007010103be00380ee825f001c0a6403f800e) (ReplayFast.packedGroup 6 0xac5b2802f96ce00745ad800f003e2d245a0832d005d00ae00a8b37004700dc01d8058802b006400a8571000e14dc5b34015802a15c455c40158a6e15c441080070069001601c800480270fd41f880130a59003601992c912f9002e4be81df13a500260158cc0800b006400a800b004600140048007040601140f485cf1f1a002c003803f051a0e7c882800c808b00241018502802300440974043802201e2020c01100f900166e98004807f0134002403d802204a201dd1d5000900e69518004806f177c0024035802230ca019c011136d00c60088c00805b00445ff40298022309a012c3230009008e2408004802f005c4f0402180222fe200fc4790009006e23f8004802f322c00c801b002e323c0088bf70cde06ac07b8af8802f00140088bf70036323c0d58019168e2b2c14a80171922077c21586408037004400c801b159610ac0028b47003e013c9758cf4803f001435e91e5056a005c648401b80362ab200ed2eb0009006e00d801110422fda00dcb2f003336bc0024011800a0bb40028017000a054495c801500360064008801d05d200c40458c9f13fa33b444b8d26803b001495c8058803700140a8801b05d204fc95f832480374ae40024019800a4ae4002801700222ab400282ed0f86006c008815102aa498c22b80590031006e008857d156900665688ae515d2131c02d40158f860012009c0050406018c2d890408023499c002400da2ae3e7c01d9158800700148e185a70022000c0064011800a470c2f09263002e07a42ef8203001232f40de400980120012007c5ef0009003622284491d5e0014003861d0c32498c00f80050bde02142e780330a61002e2fb8004800f005c002c00b000e0224002400b801600e2003c00d000e04d40024007816e032407880070016152c0744007801603c400380cd016a0294065829707ca1dd48f28020801b002c074805f01e202dc064833506161dec31380ec8017002c0088019000d002e006800b003600a4011400b800a003c006802d000e0244274811d02ca31a400d801501e2032407280ed016e03bc011803d0baa4ca414b82bb02e601ac0b580830aea15cc35a86af0c72031418b86ab0836002c43a400d801a00140078e1d0a2a00dc014811d0026006e002800f02250056002800f01e5004e01280f0801b003438e80050ad20ae4018400d80ce001a002c01d000a047400a81550036004c00682e7004b03cc02280fc803700d401280f10036075c02b4035804a03c400d81d7002a004c00682ff03d22f042b4811d06760d04067807f104d009600d80150026047c0aa401b80360076058800515660364006802f0205006e002801b03b6005400980d301960554802800d0262181200dc01d1cde00140aa800d003619d200ec00502aa401400a800d05fe048c063861f0215006e0aa800d0246014a002c10101e202440088087002a001415486af000e13a406480ed00360a5c05b401b8bf616fc20a85d50c71005607880e90036007401a8015200a00340aa86010ec64a1c38186d7052e048c01f80b9004a035a01fc155001a048c80286010cd61ab43b192870e061b5c14b803f111e11640988025017500fe06180250149007600d800d003a02ca01ac01b001a040401a801d818e00745ce4035801a03a400d8155023a15ac14b8035060200fc0878075020e075c1828043010e1b5401b862f248a0a740ff82d30fd900fe1858218806b040402080e8803704040788015200a003400d86b9016e004400386010c1600a4255805d00ca03cc3338090803700440038edb01d200440038015001a031c00d803f016a078401a82a30e66364a01fc0110bf6001c032809100ba13a425581df082500d635486d1002205942fd800709a207848f1808d01f60a140bb401b802a003401a80ae802b03a408080f1002a003400d856b060200fc0aa811d0192014405b403f8022001c204802a8037003400d803f000e00ac204800d02aa02aa01fc011007d006e08e84af06be006c3c3812300920076017810a8037075c94e802c802b0d7c802800d0052006c0808061008e01a400e80150096076c33a404b8bf6164402580ad08b20a9a00ac00d002a17ec036401d812e007475e80a480db00a4036809d005e02b2034c0b10142028c2fd88ad035601ea030c01b01e20044016802900af0184006811d0ce9012e2fd80c2808f2acc05d85fb01c2034c00685670fba001c0eb929c803700a4802800d01e2047400d80b90166015c04d401b823a40140788029001a006c32f87070082014c5ec810a8083003401480f1150a0474078856b00520034023401b823a4014078856b00520034020801b008f005407c830b00d2041a020c11d005200340298b9d0cbe00448df800703be0aa2013c1f5056d0036089800d012a011c013804b011e0b82006c013016e0324080800d0102039a006c0f10c12181c14b800d000e03a402080ec801b003418580e8801b105c30380ff0e3a49147a1804b03ae0d7c00687050ffe050407a822880db03e4036406ba652076c178406180e2040200ac0150171016e03b82f480a702bc07c80b2801b016c07480c901e2014c30c80b70616003425f8101082e181c07f871d1e02075c03085d501d9016e253800d0bfe12fc802860b0da21d8c94380f1016e03a406484a702460a5c30e8619260e)) (q (ReplayFast.packedGroup 3 0x427200fc01116ca00bc5b4400d8022007414a80df0212105422b800f193d002e00c899d1406002c0064015802a00440128030802b0164016400580320012008c0150a6e0042002c005015100560038019003a14dc0108015003e2cd2010c5371981007e14a830d004d007609b80230a6e2ada001c01f0005000601a80370076016401a801d001e007c0aa831908ae00dc01d8041005615bc0008021007a16240144001801e115c1868001156616245684001861a00dc2fd829500aa15842c1828106561b6435f91b503e614b440a8000806b00d400a8cba806b0054018802b002a2adc019c295056a077c294402b802a) (q (ReplayFast.packedGroup 2 0x7400f8295002a000400540038012003c00d80150006002402c801d0032001400f92bf001a02640eb92c91981003601b8012801300446638019003a00540008009003e0a54005d271239e08147d640098032007400a803300222cda001c0590006005c00a801d0032002c00f91a5001a1abc00491850002) (ReplayFast.packedGroup 1 0x80250022331c0088007002a000400e8019000600cc01d8037166d000e00c8003000e007a001c007002a208400e4001800e016400180190086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31898 : (runProg 6 (evenMask 217) (s31898,get4 s31898 0) p31898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h47 h52 h64 h76 h80 h84 h87 h90 h93 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s31898 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4286 u90 90),(R Z6940 u80 80),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),Z5045,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2023 71),(R (R Z5603 u38 38) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6204,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4422,(R Z7275 u47 47),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R Z5334 u90 90) u93 93),Z1182,Z1182⟩,⟨(R u76 Z2288 76),Z5700,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3451,(R Z6390 u47 47),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z470 76),Z4584,Z7581,(R u76 Z470 76)⟩,⟨(R u126 Z1546 126),(R Z5425 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u52 Z2576 52),(R Z5794 u107 107),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3670,Z6652,Z3670,Z3670⟩⟩,⟨⟨Z696,(R (R Z4943 u90 90) u107 107),Z696,Z696⟩,⟨(R Z1764 u102 102),(R Z5514 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z5994,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z4055,Z6817,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4330,(R Z7024 u47 47),(R u65 Z24 65)⟩,⟨Z1044,Z5217,Z1044,Z1044⟩,⟨(R u121 Z2119 121),Z5627,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3229,(R Z6256 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R Z297 u102 102),(R Z4466 u127 127),Z7325,(R Z297 u102 102)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5356 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2345,(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),Z2345,Z2345⟩,⟨Z3527,Z6436,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z574 76),Z4628,(R Z7615 u47 47),(R u76 Z574 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5443 u38 38) u102 102),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2632,(R Z5831 u127 127),Z2632,Z2632⟩,⟨Z3756,Z6724,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z746 71),(R Z4962 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1816 u107 107),(R (R (R Z5537 u38 38) u93 93) u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2953 121),Z6036,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4102,Z6848,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4356 u117 117),(R Z7073 u80 80),(R u1 Z40 1)⟩,⟨Z1095,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1095,Z1095⟩,⟨Z2177,(R Z5652 u127 127),Z2177,Z2177⟩,⟨Z3333,(R (R Z6310 u28 28) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z335 7),(R Z4512 u127 127),(R Z7412 u80 80),(R u7 Z335 7)⟩,⟨Z1370,(R Z5374 u90 90),Z1370,Z1370⟩,⟨(R Z2396 u102 102),(R (R (R Z5742 u38 38) u102 102) u127 127),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3579,Z6512,Z3579,Z3579⟩⟩,⟨⟨Z599,(R Z4672 u127 127),Z7701,Z599⟩,⟨(R (R Z1658 u80 80) u128 128),Z5467,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z5868 u127 127),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,⟨Z3823,(R Z6761 u47 47),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z823 1),(R Z4990 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1849 104),(R Z5561 u93 93),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6092 u47 47),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4211 u38 38) u102 102),Z6885,(R (R Z4211 u38 38) u102 102),(R (R Z4211 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4386 u93 93) u107 107),Z7181,Z88⟩,⟨Z1123,Z5296,Z1123,Z1123⟩,⟨Z2248,(R Z5671 u127 127),Z2248,Z2248⟩,⟨Z3386,Z6350,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4545 u38 38) u102 102),(R Z7502 u28 28),(R u1 Z402 1)⟩,⟨Z1391,(R Z5397 u90 90),Z1391,Z1391⟩,⟨(R u104 Z2491 104),(R Z5767 u127 127),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3620,Z6572,Z3620,Z3620⟩⟩,⟨⟨(R Z650 u93 93),(R Z4716 u117 117),(R (R Z7767 u28 28) u47 47),(R Z650 u93 93)⟩,⟨Z1726,Z5492,Z1726,Z1726⟩,⟨Z2772,Z5960,Z2772,Z2772⟩,⟨Z3868,Z6793,Z3868,Z3868⟩⟩,⟨⟨Z882,Z5015,Z882,Z882⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z3048 121),Z6148,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4258 u90 90) u93 93),Z6919,(R (R Z4258 u90 90) u93 93),(R (R Z4258 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4300 u90 90) u117 117),Z6960,(R u1 Z9 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z5050 u127 127),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5609,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 Z3191 62),Z6218,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4430,(R Z7295 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1222,Z1222⟩,⟨Z2313,(R Z5707 u127 127),Z2313,Z2313⟩,⟨Z3469,Z6402,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z481 76),(R Z4592 u107 107),(R Z7589 u28 28),(R u76 Z481 76)⟩,⟨Z1555,(R (R Z5430 u93 93) u127 127),Z1555,Z1555⟩,⟨(R Z2607 u116 116),(R Z5800 u107 107),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3713,Z6672,Z3713,Z3713⟩⟩,⟨⟨(R Z702 u80 80),(R Z4947 u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1779,(R Z5519 u93 93),Z1779,Z1779⟩,⟨(R u57 Z2938 57),Z6002,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4064,Z6825,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4336 u107 107),Z7055,(R u65 Z28 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5230 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨(R (R Z3235 u47 47) u64 64),Z6268,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4476,Z7346,(R u7 Z317 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5361 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),(R (R Z5727 u38 38) u102 102),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3534,Z6452,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z581 76),Z4642,Z7636,(R u76 Z581 76)⟩,⟨Z1614,(R Z5450 u117 117),Z1614,Z1614⟩,⟨(R Z2660 u116 116),Z5841,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3762,(R Z6733 u80 80),Z3762,Z3762⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4968 u38 38) u93 93) u102 102),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u52 Z1821 52),(R (R Z5542 u93 93) u107 107),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2957 121),Z6046,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4114,Z6855,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4367 u127 127),(R Z7078 u80 80),(R u1 Z44 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5264 u38 38) u102 102) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2186,(R (R Z5656 u38 38) u102 102),Z2186,Z2186⟩,⟨Z3351,(R Z6318 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4523 u38 38) u102 102),(R (R Z7420 u47 47) u80 80),(R u7 Z340 7)⟩,⟨Z1375,(R Z5380 u90 90),Z1375,Z1375⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R (R Z5748 u38 38) u102 102) u117 117),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3594,Z6532,Z3594,Z3594⟩⟩,⟨⟨Z615,Z4687,(R Z7727 u47 47),Z615⟩,⟨(R u1 Z1672 1),(R Z5475 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2722,(R Z5894 u80 80),Z2722,Z2722⟩,⟨Z3833,Z6767,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z847 65),Z5000,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1857 104),(R Z5566 u93 93),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3018,(R Z6112 u80 80),Z3018,Z3018⟩,⟨(R Z4220 u107 107),Z6889,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4400 u93 93),Z7204,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1127,Z5305,Z1127,Z1127⟩,⟨Z2256,(R (R Z5676 u107 107) u117 117),Z2256,Z2256⟩,⟨Z3415,Z6358,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4552 u38 38) u102 102) u127 127),Z7513,(R u65 Z422 65)⟩,⟨Z1427,(R (R Z5407 u90 90) u127 127),Z1427,Z1427⟩,⟨(R u57 Z2512 57),Z5772,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3637,Z6588,Z3637,Z3637⟩⟩,⟨⟨Z654,(R Z4730 u127 127),(R Z7779 u47 47),Z654⟩,⟨Z1740,(R Z5498 u127 127),Z1740,Z1740⟩,⟨(R u126 (R u120 Z2809 120) 126),Z5968,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3876,Z6797,Z3876,Z3876⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5023 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z5589 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u52 Z3079 52),Z6172,(R u52 Z3079 52),(R u52 Z3079 52)⟩,⟨(R Z4266 u90 90),Z6924,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4310 u90 90) u127 127),Z6976,(R u1 Z16 1)⟩,⟨(R u20 Z982 20),(R Z5193 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5616 u127 127),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u126 Z3199 126),Z6232,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z268,Z4443,(R Z7300 u80 80),Z268⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5344 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2320,(R (R Z5711 u38 38) u102 102),Z2320,Z2320⟩,⟨Z3473,(R Z6412 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R Z514 u12 12),(R Z4602 u107 107),(R (R Z7594 u28 28) u47 47),(R Z514 u12 12)⟩,⟨Z1563,(R Z5434 u107 107),Z1563,Z1563⟩,⟨(R Z2612 u116 116),(R (R Z5806 u107 107) u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3722,(R Z6708 u47 47),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z707 7),(R Z4952 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1789,(R (R Z5528 u93 93) u117 117),Z1789,Z1789⟩,⟨(R u57 Z2944 57),Z6014,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z4079 u38 38) u102 102),Z6831,(R (R Z4079 u38 38) u102 102),(R (R Z4079 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4344,Z7060,(R u65 Z32 65)⟩,⟨Z1077,Z5245,Z1077,Z1077⟩,⟨Z2154,Z5638,Z2154,Z2154⟩,⟨Z3319,Z6292,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z322 71),Z4486,(R Z7356 u28 28),(R u71 Z322 71)⟩,⟨Z1355,(R (R (R Z5365 u38 38) u90 90) u102 102),Z1355,Z1355⟩,⟨(R u62 Z2364 62),(R (R Z5732 u38 38) u102 102),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3564,Z6468,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z588 76),Z4651,(R Z7648 u28 28),(R u76 Z588 76)⟩,⟨Z1633,(R (R Z5456 u38 38) u102 102),Z1633,Z1633⟩,⟨(R Z2664 u116 116),(R Z5848 u117 117),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3780,(R Z6745 u47 47),Z3780,Z3780⟩⟩,⟨⟨(R Z780 u12 12),(R Z4977 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u52 Z1828 52),(R Z5549 u93 93),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2961 121),Z6056,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4120 u127 127),Z6863,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4374 u93 93),(R Z7133 u28 28),(R u65 Z64 65)⟩,⟨Z1108,Z5270,Z1108,Z1108⟩,⟨Z2204,(R (R Z5661 u38 38) u102 102),Z2204,Z2204⟩,⟨Z3359,(R Z6326 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4530 u38 38) u102 102),(R (R Z7483 u47 47) u80 80),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1379,(R (R Z5384 u90 90) u107 107),Z1379,Z1379⟩,⟨Z2454,(R Z5755 u107 107),Z2454,Z2454⟩,⟨Z3610,(R Z6542 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z625,(R Z4692 u127 127),(R Z7737 u28 28),Z625⟩,⟨(R u65 Z1695 65),(R (R Z5480 u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2732,Z5910,Z2732,Z2732⟩,⟨Z3854,Z6772,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5005 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5572 u93 93),Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z6120,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4234,Z6893,Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4406 u93 93) u117 117),(R Z7224 u47 47),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5317 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2280,Z5687,Z2280,Z2280⟩,⟨Z3425,Z6366,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),Z4560,(R Z7523 u28 28),(R u65 Z431 65)⟩,⟨Z1459,(R (R Z5417 u90 90) u127 127),Z1459,Z1459⟩,⟨(R u121 Z2542 121),Z5777,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z6608,Z3645,Z3645⟩⟩,⟨⟨(R Z676 u30 30),Z4931,(R Z7791 u47 47),(R Z676 u30 30)⟩,⟨Z1753,(R Z5504 u117 117),Z1753,Z1753⟩,⟨Z2836,Z5976,Z2836,Z2836⟩,⟨Z3880,Z6807,Z3880,Z3880⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5030,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5594 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6180,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,⟨(R (R (R Z4271 u38 38) u90 90) u102 102),(R Z6929 u47 47),(R (R (R Z4271 u38 38) u90 90) u102 102),(R (R (R Z4271 u38 38) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4316 u93 93),(R Z6997 u28 28),(R u65 Z20 65)⟩,⟨Z1023,(R Z5201 u90 90),Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R Z5620 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3207 126),Z6244,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z287,(R Z4453 u117 117),Z7309,Z287⟩,⟨(R u57 Z1244 57),(R (R Z5351 u90 90) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2334,(R (R (R Z5716 u38 38) u102 102) u127 127),Z2334,Z2334⟩,⟨Z3519,Z6424,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4618 u107 107) u127 127),(R Z7602 u47 47),(R u76 Z520 76)⟩,⟨Z1574,Z5438,Z1574,Z1574⟩,⟨(R u52 Z2620 52),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3735,Z6718,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z719 7),Z4956,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1797,(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),Z1797,Z1797⟩,⟨(R u121 Z2949 121),Z6026,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4092,(R Z6836 u47 47),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4352,(R Z7068 u80 80),(R u1 Z36 1)⟩,⟨Z1086,Z5253,Z1086,Z1086⟩,⟨Z2161,Z5645,Z2161,Z2161⟩,⟨Z3323,(R Z6300 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z329 71),Z4494,Z7366,(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2384 126),(R (R (R Z5737 u38 38) u102 102) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3570,Z6492,Z3570,Z3570⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4666,(R Z7657 u47 47),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1654 u128 128),(R (R (R Z5460 u38 38) u102 102) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u52 Z2674 52),(R Z5856 u127 127),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3803,Z6753,Z3803,Z3803⟩⟩,⟨⟨(R Z784 u12 12),Z4983,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u52 Z1838 52),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2965,Z6074,Z2965,Z2965⟩,⟨(R Z4199 u93 93),(R Z6871 u47 47),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7173 u80 80),(R u65 Z68 65)⟩,⟨Z1116,(R Z5280 u107 107),Z1116,Z1116⟩,⟨Z2243,Z5666,Z2243,Z2243⟩,⟨Z3376,(R (R Z6338 u47 47) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z387,(R (R Z4535 u38 38) u102 102),Z7494,Z387⟩,⟨Z1387,(R Z5390 u90 90),Z1387,Z1387⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R Z5760 u107 107) u127 127),(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,⟨Z3616,(R (R Z6558 u28 28) u47 47),Z3616,Z3616⟩⟩,⟨⟨Z638,(R Z4706 u127 127),(R (R Z7751 u28 28) u47 47),Z638⟩,⟨(R u65 Z1703 65),(R Z5487 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2741,Z5950,Z2741,Z2741⟩,⟨Z3861,(R Z6782 u80 80),Z3861,Z3861⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z5010 u38 38) u102 102),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1894 u38 38),(R (R Z5577 u93 93) u117 117),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3032 57),Z6134,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4250 u127 127),(R Z6898 u47 47),(R Z4250 u127 127),(R Z4250 u127 127)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4416 u93 93),(R Z7245 u47 47),(R u76 Z185 76)⟩,⟨(R u7 Z1145 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2284 76),(R Z5692 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3441,Z6376,Z3441,Z3441⟩⟩,⟨⟨Z459,Z4570,(R Z7568 u28 28),Z459⟩,⟨(R Z1471 u30 30),(R Z5421 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u52 Z2561 52),(R (R Z5785 u117 117) u127 127),(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3661,Z6638,Z3661,Z3661⟩⟩,⟨⟨Z684,(R Z4937 u90 90),Z7822,Z684⟩,⟨(R Z1760 u102 102),(R (R (R Z5510 u38 38) u93 93) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 Z2857 120),Z5984,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3885,Z6811,Z3885,Z3885⟩⟩,⟨⟨Z943,Z5040,Z943,Z943⟩,⟨(R u71 Z2018 71),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3124,Z6192,Z3124,Z3124⟩,⟨(R (R Z4278 u90 90) u107 107),(R (R Z6936 u28 28) u80 80),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4291 u90 90),(R Z6942 u80 80),(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5046 u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u104 Z2061 104),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6206,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4426 u38 38) u102 102),(R Z7287 u47 47),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1187 20),(R (R Z5335 u90 90) u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2289 u107 107),(R Z5701 u127 127),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3454,(R Z6392 u47 47),Z3454,Z3454⟩⟩,⟨⟨Z473,(R Z4586 u127 127),Z7584,Z473⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5426 u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2585,(R Z5796 u107 107),Z2585,Z2585⟩,⟨Z3707,Z6658,Z3707,Z3707⟩⟩,⟨⟨(R Z699 u80 80),(R Z4944 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1765,(R Z5515 u93 93),Z1765,Z1765⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z5996,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z4058 u90 90),Z6818,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4331,(R Z7031 u47 47),(R u65 Z25 65)⟩,⟨Z1046,(R Z5218 u117 117),Z1046,Z1046⟩,⟨(R u121 Z2126 121),Z5630,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6258,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4467 u127 127),(R Z7329 u47 47),(R u7 Z303 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5357 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2346,(R (R (R Z5723 u38 38) u102 102) u107 107),Z2346,Z2346⟩,⟨Z3530,(R Z6440 u47 47),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z575 76),Z4630,Z7622,(R u76 Z575 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5444,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2652,(R Z5833 u117 117),Z2652,Z2652⟩,⟨Z3758,Z6727,Z3758,Z3758⟩⟩,⟨⟨(R u71 Z748 71),Z4964,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2954 121),Z6040,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4104,Z6849,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4362,(R Z7074 u80 80),(R u1 Z41 1)⟩,⟨(R Z1097 u30 30),(R (R Z5261 u38 38) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2180,(R (R Z5653 u38 38) u102 102),Z2180,Z2180⟩,⟨Z3337,(R (R Z6312 u28 28) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4514 u38 38) u102 102),(R (R Z7413 u28 28) u80 80),(R u7 Z336 7)⟩,⟨Z1372,(R Z5375 u90 90),Z1372,Z1372⟩,⟨Z2431,(R (R (R Z5743 u38 38) u102 102) u117 117),Z2431,Z2431⟩,⟨Z3589,Z6518,Z3589,Z3589⟩⟩,⟨⟨Z605,Z4676,Z7704,Z605⟩,⟨Z1659,Z5468,Z1659,Z1659⟩,⟨(R u52 (R u20 Z2682 20) 52),(R (R Z5871 u117 117) u127 127),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,⟨Z3824,(R Z6764 u80 80),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4991 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1851 104),(R (R Z5562 u93 93) u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6100,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4212 u38 38) u102 102),(R Z6886 u80 80),(R (R Z4212 u38 38) u102 102),(R (R Z4212 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4387 u93 93) u107 107),Z7184,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1124,Z5298,Z1124,Z1124⟩,⟨Z2250,(R Z5673 u107 107),Z2250,Z2250⟩,⟨Z3388,Z6352,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4546 u38 38) u102 102),Z7503,(R u65 Z415 65)⟩,⟨Z1392,(R Z5401 u90 90),Z1392,Z1392⟩,⟨(R (R Z2503 u80 80) u128 128),Z5768,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3632,Z6576,Z3632,Z3632⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4718 u117 117) u127 127),Z7769,(R Z651 u93 93)⟩,⟨(R Z1734 u38 38),(R Z5493 u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u62 Z2777 62),Z5962,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3873,Z6794,Z3873,Z3873⟩⟩,⟨⟨Z897,Z5019,Z897,Z897⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5586 u93 93) u127 127),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z3059 121),Z6154,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4259 u90 90) u93 93),Z6920,(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4306 u90 90),(R Z6961 u28 28),(R u1 Z11 1)⟩,⟨(R u20 Z976 20),(R Z5052 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 Z2074 104),Z5610,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6220,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4434 u107 107),(R (R Z7297 u28 28) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1223 120),(R Z5340 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2316 u47 47),(R (R (R Z5708 u38 38) u102 102) u107 107),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3470,Z6404,Z3470,Z3470⟩⟩,⟨⟨Z484,(R Z4594 u107 107),(R Z7590 u28 28),Z484⟩,⟨Z1557,Z5431,Z1557,Z1557⟩,⟨(R Z2608 u116 116),(R (R Z5801 u107 107) u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3715,(R Z6692 u47 47),Z3715,Z3715⟩⟩,⟨⟨Z703,(R (R Z4948 u90 90) u117 117),Z703,Z703⟩,⟨Z1782,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1782,Z1782⟩,⟨(R u57 Z2940 57),Z6004,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4067 u93 93),(R Z6826 u47 47),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4340,Z7056,(R u65 Z29 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2147,(R Z5634 u117 117),Z2147,Z2147⟩,⟨(R Z3237 u47 47),Z6272,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4478 u107 107),Z7349,(R u71 Z318 71)⟩,⟨Z1341,(R (R Z5362 u90 90) u127 127),Z1341,Z1341⟩,⟨(R u62 Z2354 62),(R (R (R Z5728 u38 38) u102 102) u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3545,(R Z6454 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z582 76),(R Z4646 u127 127),Z7639,(R u76 Z582 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5452,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),(R Z5842 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3763,Z6735,Z3763,Z3763⟩⟩,⟨⟨Z774,(R Z4973 u93 93),Z774,Z774⟩,⟨Z1822,(R Z5544 u93 93),Z1822,Z1822⟩,⟨(R u121 Z2958 121),Z6048,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4116,Z6856,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4368 u127 127),Z7096,(R u1 Z45 1)⟩,⟨(R Z1102 u30 30),(R (R Z5266 u38 38) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2187,(R (R Z5657 u38 38) u102 102),Z2187,Z2187⟩,⟨Z3352,(R Z6320 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4524 u38 38) u102 102),(R (R Z7424 u28 28) u80 80),(R u7 Z342 7)⟩,⟨Z1376,(R (R Z5381 u90 90) u127 127),Z1376,Z1376⟩,⟨(R Z2451 u127 127),(R (R (R (R Z5749 u38 38) u102 102) u117 117) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3595,(R Z6534 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z620,Z4688,(R Z7733 u28 28),Z620⟩,⟨(R u65 Z1689 65),(R Z5476 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2723,Z5899,Z2723,Z2723⟩,⟨Z3835,Z6768,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z849 65),(R Z5001 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1859,(R (R Z5568 u93 93) u117 117),Z1859,Z1859⟩,⟨(R u57 Z3019 57),Z6114,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4227,Z6890,Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4402 u93 93),(R Z7217 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1128,(R Z5308 u117 117),Z1128,Z1128⟩,⟨Z2259,(R Z5678 u107 107),Z2259,Z2259⟩,⟨Z3417,Z6360,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z424 65),(R Z4554 u107 107),Z7515,(R u65 Z424 65)⟩,⟨(R u76 Z1430 76),(R (R Z5411 u90 90) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2518 57),(R Z5773 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,(R Z6592 u47 47),Z3641,Z3641⟩⟩,⟨⟨Z657,(R Z4732 u127 127),Z7781,Z657⟩,⟨Z1741,(R Z5499 u117 117),Z1741,Z1741⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z5970 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3877,Z6799,Z3877,Z3877⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5025 u107 107) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),Z5591,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6174 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R Z4267 u90 90),Z6925,(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4311 u90 90) u127 127),Z6978,(R u1 Z17 1)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z5196 u90 90),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z2083,(R Z5617 u107 107),Z2083,Z2083⟩,⟨(R u126 Z3204 126),(R Z6236 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z269 u38 38),Z4447,(R Z7301 u80 80),(R Z269 u38 38)⟩,⟨Z1235,(R Z5347 u90 90),Z1235,Z1235⟩,⟨Z2322,(R (R Z5712 u38 38) u102 102),Z2322,Z2322⟩,⟨Z3500,Z6416,Z3500,Z3500⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4607 u107 107) u117 117),(R Z7596 u28 28),(R Z515 u12 12)⟩,⟨Z1566,Z5435,Z1566,Z1566⟩,⟨Z2613,(R Z5809 u107 107),Z2613,Z2613⟩,⟨Z3727,Z6713,Z3727,Z3727⟩⟩,⟨⟨(R u7 Z710 7),Z4953,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,(R Z5530 u93 93),Z1790,Z1790⟩,⟨(R u57 Z2946 57),Z6016,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4080 u38 38) u102 102),Z6832,(R (R Z4080 u38 38) u102 102),(R (R Z4080 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4347,Z7061,(R u65 Z33 65)⟩,⟨Z1079,(R (R Z5247 u38 38) u102 102),Z1079,Z1079⟩,⟨Z2157,(R Z5639 u117 117),Z2157,Z2157⟩,⟨Z3320,(R Z6294 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z324 71),Z4490,(R Z7358 u28 28),(R u71 Z324 71)⟩,⟨Z1358,(R (R (R Z5366 u38 38) u90 90) u102 102),Z1358,Z1358⟩,⟨(R u62 Z2367 62),(R (R Z5733 u38 38) u102 102),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3566,Z6472,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z592 76),Z4654,(R (R Z7649 u28 28) u47 47),(R u76 Z592 76)⟩,⟨Z1634,(R (R Z5457 u38 38) u102 102),Z1634,Z1634⟩,⟨Z2665,(R Z5852 u127 127),Z2665,Z2665⟩,⟨Z3783,Z6748,Z3783,Z3783⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z4978 u93 93) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u52 Z1832 52),(R (R Z5550 u93 93) u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u121 Z2962 121),(R Z6062 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4191 u90 90),Z6865,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4375 u93 93),Z7154,(R u65 Z65 65)⟩,⟨Z1112,Z5272,Z1112,Z1112⟩,⟨(R Z2210 u47 47),(R (R (R Z5662 u38 38) u102 102) u127 127),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3372,(R Z6328 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4531 u38 38) u102 102),Z7489,(R u71 Z366 71)⟩,⟨Z1381,(R (R Z5385 u90 90) u107 107),Z1381,Z1381⟩,⟨Z2467,(R Z5756 u107 107),Z2467,Z2467⟩,⟨Z3613,(R Z6544 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z626,(R Z4696 u117 117),(R (R Z7738 u28 28) u47 47),Z626⟩,⟨(R u65 Z1698 65),Z5481,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z5918,Z2735,Z2735⟩,⟨Z3858,Z6775,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5006 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,(R (R Z5573 u93 93) u117 117),Z1885,Z1885⟩,⟨(R u57 Z3029 57),Z6124,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4236,Z6894,Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4407 u93 93) u117 117),Z7239,Z141⟩,⟨(R u7 Z1139 7),(R (R Z5318 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2281 76),Z5688,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3427,Z6368,Z3427,Z3427⟩⟩,⟨⟨Z436,Z4562,(R Z7524 u28 28),Z436⟩,⟨Z1461,(R Z5418 u93 93),Z1461,Z1461⟩,⟨(R u121 Z2547 121),(R Z5778 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z6614,Z3647,Z3647⟩⟩,⟨⟨(R Z677 u30 30),(R Z4933 u117 117),Z7793,(R Z677 u30 30)⟩,⟨Z1754,(R (R Z5505 u117 117) u127 127),Z1754,Z1754⟩,⟨Z2839,Z5978,Z2839,Z2839⟩,⟨Z3881,(R Z6808 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z917,Z5031,Z917,Z917⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5596,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z3120 u128 128),Z6182,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R (R (R Z4272 u38 38) u90 90) u102 102),(R Z6932 u80 80),(R (R (R Z4272 u38 38) u90 90) u102 102),(R (R (R Z4272 u38 38) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4319,Z7003,(R u65 Z21 65)⟩,⟨Z1032,(R Z5206 u90 90),Z1032,Z1032⟩,⟨(R u57 Z2099 57),(R Z5623 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3208 126),Z6245,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z294,(R Z4455 u117 117),Z7313,Z294⟩,⟨(R u57 Z1248 57),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2336,Z2336⟩,⟨Z3521,Z6426,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4619 u107 107) u127 127),Z7604,(R u76 Z522 76)⟩,⟨Z1585,(R Z5439 u117 117),Z1585,Z1585⟩,⟨(R u52 Z2623 52),(R (R Z5816 u107 107) u127 127),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3737,Z6719,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z722 7),Z4958,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1813 u107 107),(R (R (R Z5534 u38 38) u93 93) u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2950 121),Z6028,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4095,(R Z6839 u28 28),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4353 u117 117),(R Z7069 u80 80),(R u1 Z37 1)⟩,⟨Z1088,Z5256,Z1088,Z1088⟩,⟨Z2162,(R Z5646 u127 127),Z2162,Z2162⟩,⟨Z3324,(R Z6302 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z331 71),(R Z4500 u117 117),Z7379,(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5371 u38 38) u90 90) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),(R (R Z5738 u38 38) u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3572,(R Z6496 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z596 76),Z4667,(R Z7688 u28 28),(R u76 Z596 76)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5462 u38 38) u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z5858 u117 117),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,⟨Z3806,Z6755,Z3806,Z3806⟩⟩,⟨⟨Z811,Z4986,Z811,Z811⟩,⟨(R u104 Z1845 104),(R (R Z5557 u93 93) u107 107),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6076,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4200 u93 93),(R Z6878 u47 47),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4382 u93 93),Z7177,(R u65 Z69 65)⟩,⟨Z1118,(R Z5283 u107 107),Z1118,Z1118⟩,⟨Z2244,Z5667,Z2244,Z2244⟩,⟨Z3382,(R (R Z6340 u47 47) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4536 u38 38) u102 102),Z7497,(R u1 Z389 1)⟩,⟨Z1388,(R Z5391 u90 90),Z1388,Z1388⟩,⟨(R (R Z2480 u40 40) u64 64),Z5762,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3617,(R (R Z6560 u28 28) u47 47),Z3617,Z3617⟩⟩,⟨⟨(R Z646 u93 93),(R Z4708 u127 127),(R Z7753 u28 28),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),Z5488,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2743,Z5954,Z2743,Z2743⟩,⟨Z3863,(R Z6786 u80 80),Z3863,Z3863⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5011 u38 38) u102 102) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1897,(R Z5579 u93 93),Z1897,Z1897⟩,⟨(R u57 Z3033 57),Z6136,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4251 u127 127),Z6900,(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4418 u93 93) u127 127),(R Z7251 u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5328 u90 90) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2285,Z5693,Z2285,Z2285⟩,⟨Z3443,Z6378,Z3443,Z3443⟩⟩,⟨⟨Z460,Z4572,(R Z7575 u47 47),Z460⟩,⟨(R Z1472 u30 30),(R (R Z5422 u93 93) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u52 Z2563 52),(R Z5788 u127 127),(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3663,(R Z6642 u47 47),Z3663,Z3663⟩⟩,⟨⟨Z686,(R Z4940 u90 90),(R Z7827 u47 47),Z686⟩,⟨(R Z1761 u102 102),(R Z5511 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z5988,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3886,Z6812,Z3886,Z3886⟩⟩,⟨⟨Z958,(R Z5041 u127 127),Z958,Z958⟩,⟨(R u71 Z2019 71),(R (R Z5600 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6194 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R (R Z4279 u90 90) u107 107),(R Z6937 u80 80),(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4292 u90 90),Z6947,(R u1 Z6 1)⟩,⟨(R u20 Z971 20),(R Z5047 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5606 u38 38) u102 102),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u62 Z3181 62),Z6208,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4427 u38 38) u102 102),(R Z7293 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1193 20),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2295,(R Z5703 u117 117),Z2295,Z2295⟩,⟨Z3456,Z6398,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z477 76),(R Z4587 u127 127),(R Z7585 u47 47),(R u76 Z477 76)⟩,⟨Z1553,(R (R Z5427 u93 93) u117 117),Z1553,Z1553⟩,⟨Z2596,(R Z5797 u107 107),Z2596,Z2596⟩,⟨Z3708,Z6660,Z3708,Z3708⟩⟩,⟨⟨(R Z700 u80 80),(R Z4945 u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1770,(R Z5516 u93 93),Z1770,Z1770⟩,⟨(R u57 Z2933 57),Z5998,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z4059 u90 90),Z6820,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4332,Z7037,(R u65 Z26 65)⟩,⟨Z1047,(R Z5222 u93 93),Z1047,Z1047⟩,⟨(R u121 Z2128 121),(R Z5631 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3233 u64 64),Z6260,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4470 u38 38) u102 102),(R Z7333 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5358 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2347,(R (R Z5725 u38 38) u102 102),Z2347,Z2347⟩,⟨Z3531,Z6446,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z576 76),Z4632,(R Z7627 u47 47),(R u76 Z576 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5447,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2657,(R (R Z5834 u117 117) u127 127),Z2657,Z2657⟩,⟨Z3759,(R Z6728 u47 47),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z749 71),(R Z4965 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1818,Z1818⟩,⟨(R u121 Z2955 121),(R Z6042 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4107 u117 117),Z6850,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4364,(R Z7075 u80 80),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R (R Z5262 u38 38) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2183,(R (R (R Z5654 u38 38) u102 102) u107 107),Z2183,Z2183⟩,⟨Z3339,(R Z6314 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4516 u38 38) u102 102),(R Z7414 u80 80),(R u7 Z337 7)⟩,⟨Z1373,(R Z5376 u90 90),Z1373,Z1373⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z5745 u38 38) u102 102),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3591,(R Z6522 u47 47),Z3591,Z3591⟩⟩,⟨⟨Z606,(R Z4679 u117 117),Z7714,Z606⟩,⟨(R u1 Z1663 1),(R Z5469 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z5886,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,⟨Z3825,Z6765,Z3825,Z3825⟩⟩,⟨⟨(R u65 Z843 65),Z4996,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1853,(R Z5564 u93 93),Z1853,Z1853⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6104,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4215,Z6887,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4391 u93 93),(R (R Z7199 u47 47) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1125,Z5301,Z1125,Z1125⟩,⟨Z2253,(R Z5674 u107 107),Z2253,Z2253⟩,⟨Z3390,Z6354,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4547 u38 38) u102 102),Z7508,(R u65 Z418 65)⟩,⟨Z1393,(R Z5403 u90 90),Z1393,Z1393⟩,⟨Z2507,Z5769,Z2507,Z2507⟩,⟨Z3633,Z6580,Z3633,Z3633⟩⟩,⟨⟨Z652,(R (R Z4719 u117 117) u127 127),Z7772,Z652⟩,⟨(R Z1735 u38 38),Z5494,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u62 Z2781 62),Z5964,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3874,Z6795,Z3874,Z3874⟩⟩,⟨⟨Z909,(R Z5021 u107 107),Z909,Z909⟩,⟨(R Z1923 u117 117),(R (R Z5587 u38 38) u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6160 u47 47),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z6922 u28 28),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4307 u90 90),Z6964,(R u1 Z14 1)⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R Z5053 u117 117) u127 127),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5612,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 Z3197 126),(R Z6222 u47 47),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4435 u107 107),(R Z7298 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5342 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2318 u47 47),(R (R Z5709 u38 38) u102 102),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3471,Z6408,Z3471,Z3471⟩⟩,⟨⟨(R Z491 u90 90),(R Z4595 u107 107),(R Z7591 u28 28),(R Z491 u90 90)⟩,⟨Z1560,(R (R Z5432 u38 38) u102 102),Z1560,Z1560⟩,⟨(R Z2610 u116 116),(R Z5802 u107 107),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3716,Z6698,Z3716,Z3716⟩⟩,⟨⟨(R Z704 u80 80),(R Z4950 u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1787,(R Z5526 u93 93),Z1787,Z1787⟩,⟨(R u57 Z2941 57),Z6006,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4071,(R Z6829 u28 28),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4342,(R Z7058 u28 28),(R u65 Z30 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5233 u93 93),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2149,Z5636,Z2149,Z2149⟩,⟨Z3317,Z6280,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z319 71),Z4482,(R Z7353 u28 28),(R u71 Z319 71)⟩,⟨Z1352,(R (R (R Z5363 u38 38) u90 90) u102 102),Z1352,Z1352⟩,⟨(R u62 Z2358 62),(R (R Z5730 u38 38) u102 102),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3550,(R Z6456 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z586 76),(R Z4647 u127 127),(R Z7643 u28 28),(R u76 Z586 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5453 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),Z5845,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3776,Z6737,Z3776,Z3776⟩⟩,⟨⟨Z778,(R Z4974 u93 93),Z778,Z778⟩,⟨(R u52 Z1826 52),(R Z5545 u93 93),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u121 Z2959 121),Z6050,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4118 u127 127),Z6859,(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4371 u93 93),(R Z7097 u28 28),(R u65 Z62 65)⟩,⟨Z1103,(R (R (R Z5267 u38 38) u102 102) u127 127),Z1103,Z1103⟩,⟨Z2188,(R (R Z5658 u38 38) u102 102),Z2188,Z2188⟩,⟨Z3353,(R Z6322 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4526 u38 38) u102 102),(R Z7435 u80 80),(R u71 Z361 71)⟩,⟨Z1377,(R (R Z5382 u90 90) u107 107),Z1377,Z1377⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z5752 u38 38) u102 102) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3596,(R Z6536 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z621,(R Z4690 u127 127),(R Z7734 u28 28),Z621⟩,⟨(R u65 Z1692 65),(R (R Z5477 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2729,Z5902,Z2729,Z2729⟩,⟨Z3837,(R Z6769 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5002 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1862 104),(R Z5570 u93 93),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z3020 57),Z6116,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4231,(R Z6891 u28 28),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4404 u93 93),Z7218,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2264 u12 12),Z5685,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3422,(R Z6362 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z427 65),(R Z4555 u107 107),Z7518,(R u65 Z427 65)⟩,⟨(R u76 Z1439 76),(R (R Z5413 u90 90) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2535 121),Z5774,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,Z6600,Z3642,Z3642⟩⟩,⟨⟨Z663,(R Z4921 u90 90),Z7783,Z663⟩,⟨Z1746,Z5501,Z1746,Z1746⟩,⟨(R u126 Z2816 126),(R Z5972 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3878,(R Z6803 u47 47),Z3878,Z3878⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5027 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z5592,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3107,(R Z6176 u80 80),Z3107,Z3107⟩,⟨(R Z4268 u90 90),Z6926,(R Z4268 u90 90),(R Z4268 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4312 u90 90) u127 127),(R Z6979 u47 47),(R u1 Z18 1)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R (R Z5197 u38 38) u90 90) u102 102),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u57 Z2086 57),(R Z5618 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),Z6238,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z270 u38 38),Z4448,(R Z7303 u80 80),(R Z270 u38 38)⟩,⟨(R u57 Z1239 57),(R (R Z5348 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2323,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2323,Z2323⟩,⟨Z3501,Z6418,Z3501,Z3501⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4608 u107 107) u117 117),Z7598,(R Z518 u12 12)⟩,⟨Z1568,Z5436,Z1568,Z1568⟩,⟨(R u52 Z2614 52),(R (R Z5810 u107 107) u127 127),(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3729,Z6715,Z3729,Z3729⟩⟩,⟨⟨(R u7 Z713 7),Z4954,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,(R (R Z5531 u93 93) u127 127),Z1791,Z1791⟩,⟨(R u57 Z2947 57),(R Z6018 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4084,Z6833,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4348,Z7062,(R u65 Z34 65)⟩,⟨Z1082,Z5248,Z1082,Z1082⟩,⟨Z2159,(R Z5642 u127 127),Z2159,Z2159⟩,⟨Z3321,(R Z6296 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z326 71),Z4491,(R (R Z7359 u28 28) u47 47),(R u71 Z326 71)⟩,⟨Z1360,(R (R (R Z5367 u38 38) u90 90) u102 102),Z1360,Z1360⟩,⟨(R u126 Z2377 126),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3568,Z6478,Z3568,Z3568⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4659 u117 117),Z7654,(R (R u76 Z593 76) u80 80)⟩,⟨Z1637,(R (R Z5458 u38 38) u102 102),Z1637,Z1637⟩,⟨(R u52 Z2669 52),(R Z5853 u117 117),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3799,Z6750,Z3799,Z3799⟩⟩,⟨⟨Z782,Z4979,Z782,Z782⟩,⟨Z1833,(R (R Z5552 u93 93) u107 107),Z1833,Z1833⟩,⟨(R u121 Z2963 121),Z6068,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4192 u90 90),(R Z6866 u47 47),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4378 u38 38) u93 93) u102 102),(R Z7155 u47 47),(R u65 Z66 65)⟩,⟨Z1113,Z5275,Z1113,Z1113⟩,⟨(R Z2212 u47 47),(R Z5663 u107 107),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3373,(R Z6334 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4532 u38 38) u102 102),Z7490,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1384,(R (R Z5388 u90 90) u107 107),Z1384,Z1384⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R Z5757 u107 107) u117 117),(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨Z3614,(R Z6548 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z629,Z4702,(R Z7740 u28 28),Z629⟩,⟨(R u65 Z1700 65),Z5482,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2738,Z5930,Z2738,Z2738⟩,⟨Z3859,(R Z6780 u80 80),Z3859,Z3859⟩⟩,⟨⟨Z859,(R (R Z5007 u38 38) u102 102),Z859,Z859⟩,⟨Z1888,(R Z5575 u93 93),Z1888,Z1888⟩,⟨(R u57 Z3030 57),Z6126,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4240 u117 117),Z6895,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4408 u93 93) u117 117),Z7241,(R Z163 u12 12)⟩,⟨(R u7 Z1141 7),(R Z5319 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2282,(R Z5689 u117 117),Z2282,Z2282⟩,⟨Z3428,Z6370,Z3428,Z3428⟩⟩,⟨⟨Z440,Z4567,Z7538,Z440⟩,⟨(R Z1469 u30 30),(R Z5419 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2548 121),(R Z5782 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z6620 u47 47),Z3649,Z3649⟩⟩,⟨⟨(R Z678 u30 30),Z4935,(R Z7795 u47 47),(R Z678 u30 30)⟩,⟨Z1758,(R Z5508 u127 127),Z1758,Z1758⟩,⟨Z2840,Z5980,Z2840,Z2840⟩,⟨Z3882,Z6809,Z3882,Z3882⟩⟩,⟨⟨(R u20 Z926 20),Z5034,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5597 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z3121 u116 116),Z6184,(R Z3121 u116 116),(R Z3121 u116 116)⟩,⟨(R Z4274 u90 90),(R Z6933 u80 80),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4322,Z7009,(R u65 Z22 65)⟩,⟨Z1038,(R (R Z5211 u38 38) u102 102),Z1038,Z1038⟩,⟨(R u121 Z2115 121),(R (R Z5624 u107 107) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3209 126),Z6248,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4462,Z7320,(R Z295 u102 102)⟩,⟨(R u121 Z1276 121),(R Z5353 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2342,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2342,Z2342⟩,⟨Z3522,Z6428,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z525 76),Z4623,Z7612,(R u76 Z525 76)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5441,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2625,Z5821,Z2625,Z2625⟩,⟨Z3739,Z6720,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z742 71),Z4960,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1814,Z1814⟩,⟨(R u121 Z2951 121),Z6030,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4099,(R Z6844 u28 28),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4354 u117 117),(R Z7070 u80 80),(R u1 Z38 1)⟩,⟨Z1089,(R Z5257 u127 127),Z1089,Z1089⟩,⟨Z2171,(R Z5648 u117 117),Z2171,Z2171⟩,⟨Z3326,(R Z6304 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4506,(R Z7392 u47 47),(R (R u71 Z333 71) u87 87)⟩,⟨Z1368,(R (R (R (R Z5372 u38 38) u90 90) u102 102) u127 127),Z1368,Z1368⟩,⟨(R u126 Z2390 126),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3574,Z6500,Z3574,Z3574⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4670 u127 127),(R Z7693 u28 28),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R (R Z5463 u38 38) u102 102) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u52 (R u20 Z2676 20) 52),(R (R Z5859 u117 117) u127 127),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,⟨Z3809,Z6757,Z3809,Z3809⟩⟩,⟨⟨(R u1 Z814 1),(R Z4987 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1846,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1846,Z1846⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6080,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4203,(R Z6882 u47 47),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4383 u93 93),(R Z7178 u28 28),(R u65 Z70 65)⟩,⟨Z1119,Z5292,Z1119,Z1119⟩,⟨Z2245,(R Z5668 u117 117),Z2245,Z2245⟩,⟨Z3384,(R Z6346 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4539 u38 38) u102 102) u117 117),(R Z7498 u47 47),(R u1 Z392 1)⟩,⟨Z1389,(R Z5392 u90 90),Z1389,Z1389⟩,⟨(R u104 Z2482 104),Z5763,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3618,(R Z6566 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z647,(R Z4714 u117 117),(R (R Z7756 u28 28) u47 47),Z647⟩,⟨Z1706,Z5489,Z1706,Z1706⟩,⟨Z2744,Z5956,Z2744,Z2744⟩,⟨Z3864,(R Z6789 u80 80),Z3864,Z3864⟩⟩,⟨⟨(R u20 Z877 20),(R Z5012 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1919 u102 102),(R (R Z5580 u93 93) u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3034 57),Z6138,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4252 u127 127),Z6901,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4419 u93 93) u127 127),(R (R Z7254 u28 28) u47 47),Z194⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2286 76),Z5696,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3445,Z6380,Z3445,Z3445⟩⟩,⟨⟨(R Z462 u12 12),(R Z4576 u117 117),(R Z7578 u28 28),(R Z462 u12 12)⟩,⟨(R u126 Z1541 126),(R Z5423 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2566,(R Z5789 u107 107),Z2566,Z2566⟩,⟨Z3666,(R Z6644 u47 47),Z3666,Z3666⟩⟩,⟨⟨Z687,(R (R (R Z4941 u38 38) u90 90) u102 102),(R Z7837 u47 47),Z687⟩,⟨Z1762,(R (R Z5512 u93 93) u107 107),Z1762,Z1762⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z5990 u28 28),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z3898,Z6814,Z3898,Z3898⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5042,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),(R (R Z5601 u38 38) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6196 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4282 u90 90),(R Z6938 u80 80),(R Z4282 u90 90),(R Z4282 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4296 u90 90),Z6955,(R u1 Z7 1)⟩,⟨(R u20 Z973 20),Z5049,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5608 u107 107),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u62 Z3188 62),Z6212,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4428 u38 38) u102 102),(R Z7294 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z5338 u90 90) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2304,(R (R Z5704 u117 117) u127 127),Z2304,Z2304⟩,⟨Z3458,Z6400,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z479 76),(R Z4590 u107 107),(R Z7588 u28 28),(R u76 Z479 76)⟩,⟨Z1554,(R Z5429 u93 93),Z1554,Z1554⟩,⟨Z2605,(R (R Z5798 u107 107) u117 117),Z2605,Z2605⟩,⟨Z3710,(R Z6664 u47 47),Z3710,Z3710⟩⟩,⟨⟨(R Z701 u80 80),(R Z4946 u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1773,(R (R Z5517 u93 93) u117 117),Z1773,Z1773⟩,⟨(R u57 Z2935 57),Z6000,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4060 u90 90),Z6822,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4334 u107 107),Z7054,(R u65 Z27 65)⟩,⟨Z1049,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1049,Z1049⟩,⟨(R Z2131 u107 107),Z5632,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6264,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4474,Z7334,(R u7 Z316 7)⟩,⟨(R Z1312 u28 28),(R (R Z5359 u90 90) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2348,(R (R Z5726 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3533,Z6448,Z3533,Z3533⟩⟩,⟨⟨(R u76 Z580 76),(R Z4636 u117 117),Z7634,(R u76 Z580 76)⟩,⟨Z1606,Z5449,Z1606,Z1606⟩,⟨Z2658,Z5838,Z2658,Z2658⟩,⟨Z3760,Z6732,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z751 71),(R Z4966 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),Z1820,Z1820⟩,⟨(R u121 Z2956 121),(R Z6044 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4108 u117 117),(R Z6853 u47 47),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4366 u127 127),(R Z7076 u80 80),(R u1 Z43 1)⟩,⟨(R Z1100 u30 30),(R (R Z5263 u38 38) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2185,(R (R Z5655 u38 38) u102 102),Z2185,Z2185⟩,⟨Z3341,(R Z6316 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4518 u38 38) u102 102) u107 107),(R Z7416 u80 80),(R u7 Z339 7)⟩,⟨Z1374,(R Z5377 u90 90),Z1374,Z1374⟩,⟨(R Z2449 u107 107),(R (R (R Z5746 u38 38) u102 102) u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3593,(R Z6524 u47 47),Z3593,Z3593⟩⟩,⟨⟨Z609,(R Z4680 u117 117),(R Z7715 u47 47),Z609⟩,⟨(R u1 Z1666 1),(R Z5472 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u52 Z2687 52) u56 56),Z5890,(R (R u52 Z2687 52) u56 56),(R (R u52 Z2687 52) u56 56)⟩,⟨Z3830,Z6766,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z845 65),Z4997,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1855 104),(R (R Z5565 u93 93) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6108,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4219 u107 107),Z6888,(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4399 u93 93),Z7203,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1126,(R Z5302 u127 127),Z1126,Z1126⟩,⟨Z2254,(R Z5675 u107 107),Z2254,Z2254⟩,⟨Z3413,Z6356,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4548 u38 38) u102 102),(R Z7512 u28 28),(R u65 Z421 65)⟩,⟨(R u76 Z1426 76),(R Z5406 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2509 57),(R Z5770 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,Z6586,Z3635,Z3635⟩⟩,⟨⟨Z653,(R (R Z4720 u117 117) u127 127),Z7778,Z653⟩,⟨Z1736,(R Z5495 u117 117),Z1736,Z1736⟩,⟨(R u62 Z2790 62),Z5966,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3875,(R Z6796 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5022 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,Z5588,Z1977,Z1977⟩,⟨Z3071,Z6168,Z3071,Z3071⟩,⟨(R Z4263 u90 90),Z6923,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4308 u90 90),(R Z6972 u28 28),(R u1 Z15 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z5056 u127 127),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5613 u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 Z3198 126),(R Z6224 u47 47),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z247,Z4442,(R Z7299 u80 80),Z247⟩,⟨(R u120 Z1228 120),(R (R Z5343 u90 90) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2319 u47 47),(R (R Z5710 u38 38) u102 102),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3472,(R Z6410 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z493,(R Z4600 u107 107),(R Z7593 u28 28),Z493⟩,⟨Z1562,Z5433,Z1562,Z1562⟩,⟨Z2611,(R Z5805 u107 107),Z2611,Z2611⟩,⟨Z3719,Z6700,Z3719,Z3719⟩⟩,⟨⟨Z705,(R (R Z4951 u90 90) u127 127),Z705,Z705⟩,⟨Z1788,(R Z5527 u93 93),Z1788,Z1788⟩,⟨(R u57 Z2943 57),Z6008,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4078 u38 38) u102 102),Z6830,(R (R Z4078 u38 38) u102 102),(R (R Z4078 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4343,Z7059,(R u65 Z31 65)⟩,⟨Z1076,(R (R Z5236 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2151,(R Z5637 u127 127),Z2151,Z2151⟩,⟨Z3318,(R Z6284 u47 47),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z320 71),Z4484,(R Z7355 u28 28),(R u71 Z320 71)⟩,⟨Z1353,(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),Z1353,Z1353⟩,⟨(R u62 Z2360 62),(R (R (R Z5731 u38 38) u102 102) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3563,Z6460,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z587 76),(R Z4648 u127 127),(R Z7646 u28 28),(R u76 Z587 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5454 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),(R Z5846 u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3778,Z6741,Z3778,Z3778⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4975 u93 93) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1827,(R (R Z5547 u93 93) u117 117),Z1827,Z1827⟩,⟨(R u121 Z2960 121),Z6052,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4119 u127 127),(R Z6860 u47 47),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4372 u93 93),(R Z7104 u47 47),(R u65 Z63 65)⟩,⟨Z1105,(R Z5268 u107 107),Z1105,Z1105⟩,⟨Z2198,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2198,Z2198⟩,⟨Z3355,(R Z6324 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4528 u38 38) u102 102),(R (R Z7471 u47 47) u80 80),(R u71 Z363 71)⟩,⟨Z1378,(R (R Z5383 u90 90) u107 107),Z1378,Z1378⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5754 u107 107),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3609,(R Z6538 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z623,(R Z4691 u127 127),(R Z7735 u28 28),Z623⟩,⟨(R u65 Z1694 65),(R Z5479 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2731,Z5906,Z2731,Z2731⟩,⟨Z3840,Z6770,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1868 u116 116),(R (R Z5571 u93 93) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3021 57),Z6118,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4232,Z6892,Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4405 u93 93) u117 117),Z7220,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5312 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2279,(R Z5686 u127 127),Z2279,Z2279⟩,⟨Z3424,(R Z6363 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z428 65),(R Z4556 u107 107),(R Z7522 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2541 121),(R Z5775 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,Z6602,Z3644,Z3644⟩⟩,⟨⟨(R Z675 u30 30),(R Z4923 u93 93),(R Z7784 u47 47),(R Z675 u30 30)⟩,⟨Z1752,(R Z5502 u127 127),Z1752,Z1752⟩,⟨Z2825,Z5974,Z2825,Z2825⟩,⟨Z3879,Z6806,Z3879,Z3879⟩⟩,⟨⟨(R Z915 u90 90),Z5029,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5593,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6178,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,⟨(R (R (R Z4270 u38 38) u90 90) u102 102),Z6928,(R (R (R Z4270 u38 38) u90 90) u102 102),(R (R (R Z4270 u38 38) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4315 u93 93),Z6988,(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z5200 u90 90),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u57 Z2089 57),(R Z5619 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),Z6240,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z271 u38 38),Z4452,Z7308,(R Z271 u38 38)⟩,⟨(R u57 Z1242 57),(R Z5350 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,(R (R Z5715 u38 38) u102 102),Z2332,Z2332⟩,⟨Z3517,Z6422,Z3517,Z3517⟩⟩,⟨⟨Z519,(R Z4614 u107 107),Z7601,Z519⟩,⟨Z1569,Z5437,Z1569,Z1569⟩,⟨(R u52 Z2619 52),(R (R Z5812 u107 107) u117 117),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3733,(R Z6716 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4955 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1794,(R (R (R Z5532 u38 38) u93 93) u102 102),Z1794,Z1794⟩,⟨(R u57 Z2948 57),(R Z6020 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4086 u107 107),Z6835,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨Z35,Z4350,Z7064,Z35⟩,⟨Z1083,(R Z5249 u107 107),Z1083,Z1083⟩,⟨Z2160,(R Z5643 u117 117),Z2160,Z2160⟩,⟨Z3322,(R Z6298 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z327 71),Z4492,Z7364,(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5368 u38 38) u90 90) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2380 126),(R (R Z5736 u38 38) u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3569,(R Z6484 u47 47),Z3569,Z3569⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4660 u117 117),Z7656,(R (R u76 Z594 76) u80 80)⟩,⟨Z1643,(R (R Z5459 u38 38) u102 102),Z1643,Z1643⟩,⟨(R u52 (R u20 Z2670 20) 52),Z5855,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3801,Z6752,Z3801,Z3801⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4980 u38 38) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u52 Z1834 52),(R (R Z5553 u93 93) u107 107),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2964 121),Z6070,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4195,Z6868,Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7167 u47 47),(R u65 Z67 65)⟩,⟨Z1114,(R Z5278 u107 107),Z1114,Z1114⟩,⟨Z2242,Z5665,Z2242,Z2242⟩,⟨Z3375,(R Z6336 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4534 u38 38) u102 102),(R Z7491 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1386,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1386,Z1386⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z5759 u107 107),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3615,(R Z6554 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z632,Z4704,(R (R Z7745 u28 28) u47 47),Z632⟩,⟨(R u65 Z1701 65),Z5483,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2740,(R Z5942 u47 47),Z2740,Z2740⟩,⟨Z3860,(R Z6781 u80 80),Z3860,Z3860⟩⟩,⟨⟨Z864,(R (R (R Z5008 u38 38) u102 102) u117 117),Z864,Z864⟩,⟨(R Z1893 u38 38),(R (R Z5576 u93 93) u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3031 57),(R Z6130 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4248,Z6897,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4415 u93 93),Z7244,(R u76 Z182 76)⟩,⟨(R u7 Z1143 7),(R Z5321 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2283 76),Z5691,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3430,Z6374,Z3430,Z3430⟩⟩,⟨⟨Z450,Z4568,(R Z7561 u47 47),Z450⟩,⟨(R Z1470 u30 30),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2560,(R Z5784 u117 117),Z2560,Z2560⟩,⟨Z3651,Z6632,Z3651,Z3651⟩⟩,⟨⟨Z683,(R Z4936 u127 127),Z7799,Z683⟩,⟨(R Z1759 u102 102),(R Z5509 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2848 u56 56),Z5982,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3883,Z6810,Z3883,Z3883⟩⟩,⟨⟨Z935,Z5036,Z935,Z935⟩,⟨(R u71 Z2016 71),(R (R Z5598 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6188,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,⟨(R Z4275 u90 90),(R Z6934 u80 80),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4328 u38 38) u102 102),Z7018,(R u65 Z23 65)⟩,⟨Z1041,Z5216,Z1041,Z1041⟩,⟨(R u121 Z2117 121),Z5626,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6252,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z296 u102 102),Z4464,(R Z7322 u28 28),(R Z296 u102 102)⟩,⟨(R u121 Z1277 121),(R (R Z5354 u90 90) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2344,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2344,Z2344⟩,⟨Z3525,Z6434,Z3525,Z3525⟩⟩,⟨⟨(R Z545 u107 107),Z4624,Z7614,(R Z545 u107 107)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5442 u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2629,(R Z5828 u117 117),Z2629,Z2629⟩,⟨Z3741,Z6722,Z3741,Z3741⟩⟩,⟨⟨(R u71 Z745 71),Z4961,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1815 u107 107),(R (R (R Z5536 u38 38) u93 93) u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2952 121),Z6032,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4100,(R (R Z6845 u28 28) u47 47),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4355 u117 117),(R (R Z7072 u28 28) u80 80),(R u1 Z39 1)⟩,⟨Z1092,(R (R Z5258 u38 38) u102 102),Z1092,Z1092⟩,⟨Z2173,(R (R Z5649 u117 117) u127 127),Z2173,Z2173⟩,⟨Z3331,(R Z6308 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z334,(R Z4510 u127 127),(R Z7399 u80 80),Z334⟩,⟨Z1369,(R (R Z5373 u90 90) u107 107),Z1369,Z1369⟩,⟨(R u126 Z2393 126),(R (R Z5741 u38 38) u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3575,Z6508,Z3575,Z3575⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4671 u127 127),Z7698,(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5466,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u52 Z2680 52),(R (R Z5865 u117 117) u127 127),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3820,Z6758,Z3820,Z3820⟩⟩,⟨⟨(R u1 Z817 1),Z4989,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,(R Z5560 u93 93),Z1848,Z1848⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6086,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4206,Z6884,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4384 u93 93),Z7179,(R u65 Z71 65)⟩,⟨Z1121,Z5293,Z1121,Z1121⟩,⟨Z2247,Z5670,Z2247,Z2247⟩,⟨Z3385,(R Z6348 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4540 u38 38) u102 102) u117 117),Z7501,(R u1 Z398 1)⟩,⟨Z1390,(R Z5395 u90 90),Z1390,Z1390⟩,⟨(R u104 Z2485 104),Z5766,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3619,(R Z6568 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z649 u93 93),(R Z4715 u117 117),(R (R Z7763 u28 28) u47 47),(R Z649 u93 93)⟩,⟨Z1712,(R Z5490 u117 117),Z1712,Z1712⟩,⟨Z2745,Z5958,Z2745,Z2745⟩,⟨Z3866,(R (R Z6790 u47 47) u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u20 Z879 20),Z5014,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5582 u93 93) u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z3046 121),Z6144,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4255 u90 90),Z6918,(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4420 u93 93) u127 127),(R Z7262 u47 47),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2287 76),(R Z5697 u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3446,Z6386,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z467 76),Z4582,Z7579,(R u76 Z467 76)⟩,⟨(R u126 Z1542 126),(R Z5424 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u52 Z2572 52),(R Z5790 u107 107),(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3668,Z6650,Z3668,Z3668⟩⟩,⟨⟨Z695,(R Z4942 u90 90),Z695,Z695⟩,⟨(R Z1763 u102 102),(R Z5513 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z5992 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3967,(R Z6815 u47 47),Z3967,Z3967⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5043 u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2022 71),(R (R Z5602 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6200,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R Z4284 u90 90),(R Z6939 u80 80),(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31898 ok31898)
