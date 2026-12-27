import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35005 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109960491499560) (lf 738671709728833556) (lf 90117)) (node (lf 15235063971) (lf 900825483422728232) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 1117002666804592712) (lf 13490512069) (lf 13490512069)) (node (lf 958549) (lf 16846143672) (lf 958549) (lf 958549))) (node (node (lf 13490004101) (lf 864791188308672523) (lf 7453340374375221149722) (lf 13490004101)) (node (lf 11068532857727317475340) (lf 8043681230626878980140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308436063486509076) (lf 1130511267736879112) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195149) (lf 828743704423596040) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 116555346771979) (lf 122056797388836) (lf 14161207443)) (node (lf 105015642841239) (lf 14630469718) (lf 105015642841239) (lf 105015642841239)) (node (lf 15034212558) (lf 1103466581167652886) (lf 15034212558) (lf 15034212558)) (node (lf 3350935) (lf 882806691161735176) (lf 3350935) (lf 3350935))) (node (node (lf 981870491076804746) (lf 7379517370382741323804) (lf 909831590682116158) (lf 981870491076804746)) (node (lf 106115288670369) (lf 8265006138411358617658) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738633) (lf 137999447556128) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506547) (lf 7305631306099873546252) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1138823) (lf 819749699241558060) (lf 972858890352525332) (lf 1138823)) (node (lf 1026915284114751620) (lf 116554004594728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416439491) (lf 1026940568519524438) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712130743) (lf 1130514570298343492) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293049477) (lf 900822184887795723) (lf 7010555469509138186272) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 9150611975841031946284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348821) (lf 1130488178260787212) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293463) (lf 7305604282303086018568) (lf 3293463) (lf 3293463))) (node (node (lf 954848892909928580) (lf 1026940571136852058) (lf 972878685722574886) (lf 954848892909928580)) (node (lf 1531963) (lf 15301689444) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 1130512368188047382) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 7453376393276635529224) (lf 3457357) (lf 3457357))) (node (node (lf 103914386186389) (lf 8412670146501176623132) (lf 122060287705176) (lf 103914386186389)) (node (lf 15235342531) (lf 9150593969139103825978) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164155175485482) (lf 1103512761596231716) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506557) (lf 7010528436916257636364) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1409392645) (lf 12482723851) (lf 909828289865531414) (lf 1409392645)) (node (lf 22542605918217) (lf 123152416636968) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695943) (lf 8486529217773582450784) (lf 1695943) (lf 1695943)) (node (lf 2056429) (lf 134703731245130) (lf 2056429) (lf 2056429))) (node (node (lf 1187975) (lf 1116994971229945914) (lf 1071944679627227168) (lf 1187975)) (node (lf 11215841098488869093392) (lf 109963645616186) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885013) (lf 1130512367516958732) (lf 16711885013) (lf 16711885013)) (node (lf 3227941) (lf 6493992579054663139336) (lf 3227941) (lf 3227941))) (node (node (lf 12416376969) (lf 125351439925259) (lf 8781559997477323096102) (lf 12416376969)) (node (lf 12685107373) (lf 864791189785149494) (lf 12685107373) (lf 12685107373)) (node (lf 130307497435301) (lf 138001058578458) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490139) (lf 6124985642184786214924) (lf 3490139) (lf 3490139))) (node (node (lf 2214846487) (lf 94563771711528) (lf 972881980096708670) (lf 2214846487)) (node (lf 125908377182341) (lf 981890277923536960) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040902862) (lf 1130534359494672422) (lf 16040902862) (lf 16040902862)) (node (lf 10469212171) (lf 7453340366678639755276) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1105927) (lf 15033524320) (lf 7231844337501482516506) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 126455380754476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159128375440) (lf 1103466580228128776) (lf 123159128375440) (lf 123159128375440)) (node (lf 3195139) (lf 5903588682303826657288) (lf 3195139) (lf 3195139))) (node (node (lf 10805715081) (lf 1008916276754251848) (lf 7305703376888051138596) (lf 10805715081)) (node (lf 34638307680295) (lf 136352327729216) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029675210) (lf 1103472078591655956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178801) (lf 747672311913824264) (lf 3178801) (lf 3178801))) (node (node (lf 972878684649324680) (lf 94568469331996) (lf 891806191687614506) (lf 972878684649324680)) (node (lf 12886466742) (lf 1026920777310191670) (lf 12886466742) (lf 12886466742)) (node (lf 131407143526567) (lf 1103473178908606496) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424615) (lf 6125012663782550487052) (lf 3424615) (lf 3424615))) (node (node (lf 106113677893777) (lf 16643981352) (lf 972886378143219782) (lf 106113677893777)) (node (lf 8486430125394151096454) (lf 9150539933640156676168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007267) (lf 1130507971886301232) (lf 2007267) (lf 2007267)) (node (lf 85769020735499) (lf 828747003763834900) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 155659) (lf 119856096297000) (lf 999890386673778708) (lf 155659)) (node (lf 12013887651) (lf 1026926274868150312) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 1035944469373567060) (lf 13490512009) (lf 13490512009)) (node (lf 2023543) (lf 138004682702958) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 100064618528822) (lf 972862188887408666) (lf 221195)) (node (lf 103915460059301) (lf 954857684774584364) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311307415701) (lf 1130514566271811592) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 666607518621007880) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 119852807929867) (lf 999892586905026598) (lf 1220629)) (node (lf 135801968320663) (lf 868438) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556769312) (lf 1103472078725873686) (lf 193520556769312) (lf 193520556769312)) (node (lf 3473729) (lf 7231979435594699227144) (lf 3473729) (lf 3473729))) (node (node (lf 1286173) (lf 7084387479601361141788) (lf 891820490707484740) (lf 1286173)) (node (lf 869299194036617376) (lf 9150449853951027707962) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13282196222757368004680) (lf 1130496975964553252) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424633) (lf 6272631652368769122316) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1204363) (lf 864785690750451723) (lf 999883789738131478) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1117009263874179112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119860392116362) (lf 123152416637014) (lf 119860392116362) (lf 119860392116362)) (node (lf 13872496543863466164312) (lf 134703328591940) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 774704907479523466) (lf 102263910219834) (lf 101165808025632) (lf 774704907479523466)) (node (lf 4228259887) (lf 102266795671606) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 1103472078054785036) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 6051252706886319079432) (lf 3277083) (lf 3277083))) (node (node (lf 10256777044238822162438) (lf 119856096428122) (lf 7231979452087373643814) (lf 10256777044238822162438)) (node (lf 1414164371814629402) (lf 16643981418) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 134700241584150) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 8781541966586139164680) (lf 3424597) (lf 3424597))) (node (node (lf 88521223348365) (lf 1116978477548617756) (lf 130854232637544) (lf 88521223348365)) (node (lf 1613893) (lf 1116994970223198266) (lf 1613893) (lf 1613893)) (node (lf 7315742765) (lf 134702523793446) (lf 7315742765) (lf 7315742765)) (node (lf 3408255) (lf 765688909446594572) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630683653) (lf 12886040640) (lf 855766399552307222) (lf 4630683653)) (node (lf 57727112241161) (lf 1117018059967332392) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 1035953265735155812) (lf 14966972619) (lf 14966972619)) (node (lf 2007261) (lf 138003609223256) (lf 2007261) (lf 2007261))) (node (node (lf 113259362467974) (lf 954868683447631936) (lf 7010510435711887654948) (lf 113259362467974)) (node (lf 12953460909) (lf 123157785346106) (lf 12953460909) (lf 12953460909)) (node (lf 1117015867454554312) (lf 122055186882572) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260711) (lf 7969732104954111623176) (lf 3260711) (lf 3260711))) (node (node (lf 12416458901) (lf 126452897759334) (lf 1071978768245833766) (lf 12416458901)) (node (lf 12684992669) (lf 8486367065097252634678) (lf 12684992669) (lf 12684992669)) (node (lf 1099008066820014244) (lf 1130511268944838682) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408225) (lf 7010429357724455305228) (lf 3408225) (lf 3408225))) (node (node (lf 4228112407) (lf 94565113888808) (lf 7969885260326791331908) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 9150566950839874437184) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974965) (lf 1130507971483648042) (lf 974965) (lf 974965)) (node (lf 837755301926486044) (lf 891789699013197836) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 581639) (lf 15435874315) (lf 6272631660065350516762) (lf 581639)) (node (lf 94569476931722) (lf 8412535047308448284716) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 1103472077786349576) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 6493884492663606050824) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 1117002667811340360) (lf 891813892295540772) (lf 1319057)) (node (lf 11437512784544503578646) (lf 123158724870216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956382669815962) (lf 1103475377126588436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309873) (lf 7305676339897124077576) (lf 3309873) (lf 3309873))) (node (node (lf 50029725442067) (lf 105563585773596) (lf 972878686393663536) (lf 50029725442067)) (node (lf 175926223028272) (lf 9150566945342316298294) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720846534) (lf 1130500274231050272) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359083) (lf 7010456379322219577356) (lf 3359083) (lf 3359083))) (node (node (lf 1008911880453062800) (lf 1008906378532012072) (lf 1071965570348154950) (lf 1008911880453062800)) (node (lf 1646665) (lf 109958277021768) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 138003608895536) (lf 2023651) (lf 2023651)) (node (lf 94560953106439) (lf 7453178241490100633620) (lf 94560953106439) (lf 94560953106439))))) (node (node (node (node (lf 548883) (lf 125353654517800) (lf 792714905257377812) (lf 548883)) (node (lf 55528357437477) (lf 954873077803057192) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270217) (lf 9150566961834990714964) (lf 14564270217) (lf 14564270217)) (node (lf 8121147447) (lf 1130514569895690302) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269899) (lf 1008906381418037302) (lf 738678306798600224) (lf 1269899)) (node (lf 103915728511117) (lf 1035922479141011500) (lf 103915728511117) (lf 103915728511117)) (node (lf 9002984002601856041108) (lf 138003608567816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293455) (lf 6493929528659879837704) (lf 3293455) (lf 3293455))) (node (node (lf 10182981046450943836164) (lf 126452897726550) (lf 7305703377987562766374) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 126458467762266) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321433) (lf 1103475377260806166) (lf 15101321433) (lf 15101321433)) (node (lf 3162439) (lf 999903580008202248) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 8043645193033766928412) (lf 107764488405060) (lf 18143888187405)) (node (lf 5033730115) (lf 8412616119798322495546) (lf 5033730115) (lf 5033730115)) (node (lf 59930564976683) (lf 1130507971080994852) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539321) (lf 738667311682322444) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597587) (lf 1035922481355735084) (lf 6272631657866327261206) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 126450683002920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 182526178574348) (lf 1117018059967332438) (lf 182526178574348) (lf 182526178574348)) (node (lf 136905775325369) (lf 134703462809670) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 385041) (lf 1008908580441292858) (lf 7453367399271520305184) (lf 385041)) (node (lf 7449468971) (lf 12214517814) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865737) (lf 1103475376589717516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3473693) (lf 7010483398720960593928) (lf 3473693) (lf 3473693))) (node (node (lf 100065692762246) (lf 1035951068658057312) (lf 855775195645329446) (lf 100065692762246)) (node (lf 105015911276699) (lf 8043618185729653817398) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 1103472078994309146) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 999917873659576328) (lf 3424599) (lf 3424599))) (node (node (lf 121506572181645) (lf 8486529180390187106332) (lf 882809987549134910) (lf 121506572181645)) (node (lf 55531042054213) (lf 8412616123096857378880) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941733) (lf 1130512369261789222) (lf 1941733) (lf 1941733)) (node (lf 3539327) (lf 7969786150348663422988) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074084997) (lf 14227767307) (lf 999917874599100438) (lf 11074084997)) (node (lf 57727649128457) (lf 102266124582956) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 137999716098084) (lf 16040845519) (lf 16040845519)) (node (lf 1810621) (lf 14899126376) (lf 1810621) (lf 1810621))) (node (node (lf 3288473613) (lf 1026926277485690944) (lf 747687705076613156) (lf 3288473613)) (node (lf 1466419) (lf 109964048269376) (lf 1466419) (lf 1466419)) (node (lf 190221619183642) (lf 1103512759985618956) (lf 190221619183642) (lf 190221619183642)) (node (lf 3162411) (lf 6494001586253917896712) (lf 3162411) (lf 3162411))) (node (node (lf 14564139157) (lf 10469310492) (lf 792726999885283370) (lf 14564139157)) (node (lf 4362592315) (lf 900819986804178998) (lf 4362592315) (lf 4362592315)) (node (lf 57731273252903) (lf 1130522264061280282) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375461) (lf 7969660049559096819724) (lf 3375461) (lf 3375461))) (node (node (lf 53330676293649) (lf 13422362664) (lf 999917877686108228) (lf 53330676293649)) (node (lf 47834058006599) (lf 8486529200181396406336) (lf 47834058006599) (lf 47834058006599)) (node (lf 974931) (lf 1130514568553513002) (lf 974931) (lf 974931)) (node (lf 85770967367708) (lf 972854492306014220) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1630343) (lf 1138794) (lf 999890387076431898) (lf 1630343)) (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1103475376321282056) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 7969624018563054534664) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 116557561380948) (lf 7305766427282834440228) (lf 1812111379)) (node (lf 101717107957911) (lf 136352864600136) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 134702523645972) (lf 15101305045) (lf 15101305045)) (node (lf 3391803) (lf 828759097586614280) (lf 3391803) (lf 3391803))) (node (node (lf 85231410240267290920763402) (lf 119857237147676) (lf 855780693203468336) (lf 85231410240267290920763402)) (node (lf 106115691421881) (lf 8486529194683838267446) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108016365720617126) (lf 1130507970812559392) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506539) (lf 7969687071156861091852) (lf 3506539) (lf 3506539))) (node (node (lf 2886000675) (lf 864793387331960872) (lf 1071967769371410506) (lf 2886000675)) (node (lf 57730333745223) (lf 8412724213885960978504) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056403) (lf 134702926594110) (lf 2056403) (lf 2056403)) (node (lf 327691) (lf 6272613642368306118676) (lf 327691) (lf 327691))))) (node (node (node (node (lf 1138821) (lf 136348502523944) (lf 7969885233938512265236) (lf 1138821)) (node (lf 125905692565637) (lf 1026930672914726952) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107521091) (lf 9150611997831264501844) (lf 6107521091) (lf 6107521091)) (node (lf 7986798679) (lf 134702925938750) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946263557) (lf 100064887128118) (lf 7305658338692754096160) (lf 1946263557)) (node (lf 6936768500368374268044) (lf 981879283881033772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 47834326425623) (lf 1130534357481406472) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 999881589775319048) (lf 3162391) (lf 3162391))) (node (node (lf 10537312389) (lf 136348770959446) (lf 855785095410728998) (lf 10537312389)) (node (lf 136902151184567) (lf 126458870415456) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304993) (lf 138001058545686) (lf 15101304993) (lf 15101304993)) (node (lf 3293511) (lf 7453367386077380771848) (lf 3293511) (lf 3293511))) (node (node (lf 88521223397525) (lf 8412616103305648078876) (lf 1071965575314260038) (lf 88521223397525)) (node (lf 14161584323) (lf 1116994970223034426) (lf 14161584323) (lf 14161584323)) (node (lf 13355938164705535475786) (lf 1103500666968145956) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3391869) (lf 7305658327697637818380) (lf 3391869) (lf 3391869)))) (node (node (node (lf 872488965) (lf 12214919222) (lf 7305658333195195957270) (lf 872488965)) (node (lf 1035927981061849222) (lf 119853881704488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 9150612001129799385178) (lf 5302214727) (lf 5302214727)) (node (lf 136905573990584) (lf 1103500669518282826) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 647199) (lf 102261695397895) (lf 891800694129475616) (lf 647199)) (node (lf 1450033) (lf 126456051843126) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 138001058463756) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211553) (lf 999887087333539848) (lf 3211553) (lf 3211553))) (node (node (lf 14563860629) (lf 1117015861950873696) (lf 999907980068044838) (lf 14563860629)) (node (lf 9224227824150619963546) (lf 837769593363054646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076773038304280612) (lf 1103475377529241626) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359067) (lf 5534689831825006821388) (lf 3359067) (lf 3359067))) (node (node (lf 8117414157133615939724) (lf 819749693805658152) (lf 8781541996272953114686) (lf 8117414157133615939724)) (node (lf 125908377182403) (lf 954868679890862144) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449960551) (lf 138003608813606) (lf 7449960551) (lf 7449960551)) (node (lf 85770966990876) (lf 972878683977744396) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 13221601413) (lf 14630838362) (lf 6125039693076896153626) (lf 13221601413)) (node (lf 32438613270563) (lf 11543429164) (lf 32438613270563) (lf 32438613270563)) (node (lf 1843401) (lf 1103463281693196296) (lf 1843401) (lf 1843401)) (node (lf 210014640652350) (lf 134706147213416) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 9731940489) (lf 1116998270033264704) (lf 7969759141945038684196) (lf 9731940489)) (node (lf 12282388627) (lf 123158187999296) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350171) (lf 1103466581033435156) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309867) (lf 7305658325498614562824) (lf 3309867) (lf 3309867))) (node (node (lf 14564139145) (lf 1008892084880736284) (lf 101166479114282) (lf 14564139145)) (node (lf 106115691405495) (lf 9150485880549023481910) (lf 106115691405495) (lf 106115691405495)) (node (lf 108203214782563847118798886) (lf 137999044902938) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506533) (lf 5682272791614206427148) (lf 3506533) (lf 3506533))) (node (node (lf 10625756967207516225552) (lf 15033172008) (lf 999910181238816838) (lf 10625756967207516225552)) (node (lf 98531217821735768226848774) (lf 8265096218100487585864) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 138000118644778) (lf 679987) (lf 679987)) (node (lf 1026906483658555403) (lf 999881590580625428) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 9740205138888510980100) (lf 837769595309211702) (lf 7453250302382673575962) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 8486367059599694495788) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 138001058430984) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 5682263782215928414216) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 1026937272333533268) (lf 891802893152731172) (lf 12013707411)) (node (lf 101717107859607) (lf 125358553464916) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 1130514567077117972) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 7969786148149640167432) (lf 3522875) (lf 3522875))) (node (node (lf 120407060603027) (lf 10469851164) (lf 999917876343930928) (lf 120407060603027)) (node (lf 106115691323553) (lf 7379562422871689527354) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273498665) (lf 1103500666699710496) (lf 57731273498665) (lf 57731273498665)) (node (lf 3482023) (lf 6272613637970259607564) (lf 3482023) (lf 3482023))) (node (node (lf 6644129827) (lf 1026922976333217832) (lf 6644129827) (lf 6644129827)) (node (lf 48933166948361) (lf 8486529204579442917448) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728691) (lf 138001998348358) (lf 1728691) (lf 1728691)) (node (lf 100064886702120) (lf 7305631310497920057364) (lf 100064886702120) (lf 100064886702120)))))) (node (node (node (node (node (lf 155653) (lf 116557292929064) (lf 6494001592850987663380) (lf 155653)) (node (lf 11476983971) (lf 105558888153128) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125765) (lf 981901273039814740) (lf 119310502125765) (lf 119310502125765)) (node (lf 2040053) (lf 16443179112) (lf 2040053) (lf 2040053))) (node (node (lf 900799099506311300) (lf 900819990092513334) (lf 999903581216161818) (lf 900799099506311300)) (node (lf 11068532859376786243596) (lf 8486403088396713525292) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530437) (lf 1103490769484300296) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244301) (lf 7305577260705321746440) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 116557561544788) (lf 828755801064947750) (lf 12013756563)) (node (lf 100617327796375) (lf 15033172054) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967062734) (lf 1130488178931875862) (lf 14967062734) (lf 14967062734)) (node (lf 3375425) (lf 972878683709308936) (lf 3375425) (lf 3375425))) (node (node (lf 981886983818403978) (lf 7822239228152575868956) (lf 122058542874686) (lf 981886983818403978)) (node (lf 869299194305118384) (lf 8412580091001303466042) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500738601) (lf 1130534359092019232) (lf 66527500738601) (lf 66527500738601)) (node (lf 3252619) (lf 7453205258689818394636) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 819749699509993516) (lf 122055723646996) (lf 1204359)) (node (lf 125355869642884) (lf 1008922871206674472) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982089117834) (lf 119853881704534) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781943) (lf 1103500669115629636) (lf 16577781943) (lf 16577781943))) (node (node (lf 6346382602072256233604) (lf 900822189384204346) (lf 7305703374689027883040) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 1035922479409578028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106603593) (lf 720652914045222924) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326231) (lf 7969687068957837836296) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 1035947770123173978) (lf 122058140074022) (lf 1237015)) (node (lf 34638576115739) (lf 136354743648356) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181475939) (lf 1130514567211335702) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 7969885227341442498568) (lf 3490125) (lf 3490125))) (node (node (lf 121506572230805) (lf 8486457122796149047324) (lf 118759604682840) (lf 121506572230805)) (node (lf 14161633475) (lf 8486529196882861523002) (lf 14161633475) (lf 14161633475)) (node (lf 1941613) (lf 1130534359360454692) (lf 1941613) (lf 1941613)) (node (lf 3539325) (lf 7453250294686092181516) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483134469) (lf 12483387450) (lf 122058139942934) (lf 2483134469)) (node (lf 57727112241189) (lf 1117015860944044072) (lf 57727112241189) (lf 57727112241189)) (node (lf 1827023) (lf 9150612004428334268512) (lf 1827023) (lf 1827023)) (node (lf 2056413) (lf 138002266128458) (lf 2056413) (lf 2056413))) (node (node (lf 1695889) (lf 1116994971498381370) (lf 6272640672762163413028) (lf 1695889)) (node (lf 11215908654132681342992) (lf 116560715481146) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930377) (lf 1103492968776024076) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162407) (lf 828752500516749320) (lf 3162407) (lf 3162407))) (node (node (lf 14563860617) (lf 125353654567012) (lf 999917875672842278) (lf 14563860617)) (node (lf 12685107357) (lf 8043645207327418089526) (lf 12685107357) (lf 12685107357)) (node (lf 1099008066820260036) (lf 1103486372645683226) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3539291) (lf 6272559594774731063308) (lf 3539291) (lf 3539291))) (node (node (lf 4228128799) (lf 981879282806915112) (lf 122058542219326) (lf 4228128799)) (node (lf 1026937276696404162) (lf 1008911876090413120) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1958065) (lf 1130500274902138922) (lf 1958065) (lf 1958065)) (node (lf 10470121500) (lf 855760901994168332) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 73735) (lf 15301640203) (lf 7305631313796454940698) (lf 73735)) (node (lf 90068884532267570048622602) (lf 11543593004) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 1130488177992351752) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 6051162634893771505672) (lf 3252619) (lf 3252619))) (node (node (lf 11879456905) (lf 1026930675263766600) (lf 7969786163542802956324) (lf 11879456905)) (node (lf 34638307581975) (lf 116561655005256) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 1130493676355878932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211569) (lf 8781397851398063046664) (lf 3211569) (lf 3211569))) (node (node (lf 972878685320429704) (lf 7822194192156302082076) (lf 972870984980430890) (lf 972878685320429704)) (node (lf 12819316918) (lf 1116992771199778870) (lf 12819316918) (lf 12819316918)) (node (lf 135805726941383) (lf 1130494776672829472) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457383) (lf 6272586616372495335436) (lf 3457383) (lf 3457383))) (node (node (lf 123708011454621) (lf 837769590141796392) (lf 8781623065464292442182) (lf 123708011454621)) (node (lf 1035937878814244998) (lf 1008916274136924232) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007251) (lf 1130512369932877872) (lf 2007251) (lf 2007251)) (node (lf 85771235967004) (lf 7010456383720266088468) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 286731) (lf 123154362794024) (lf 747678908983590932) (lf 286731)) (node (lf 15235113123) (lf 1035933474257109032) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 116555346788436) (lf 14564270277) (lf 14564270277)) (node (lf 991351) (lf 1130511271360757822) (lf 991351) (lf 991351))) (node (node (lf 352267) (lf 100064886964278) (lf 6125057710773940551712) (lf 352267)) (node (lf 95119232770189) (lf 8412670155297269645356) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 1103500665089097736) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211535) (lf 6051207670890045292552) (lf 3211535) (lf 3211535))) (node (node (lf 46731190509587) (lf 123154362794070) (lf 765703203097755686) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 16643981398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 23623114784) (lf 1130493676490096662) (lf 23623114784) (lf 23623114784)) (node (lf 3506497) (lf 7305766411889671651336) (lf 3506497) (lf 3506497))) (node (node (lf 18143888236565) (lf 8043618171436002656284) (lf 909834889216999492) (lf 18143888236565)) (node (lf 869298094524989600) (lf 7822320309438543102010) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13282128667113555558440) (lf 1130500274499485732) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3449251) (lf 828752500785184780) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 94567060389932) (lf 7305631311597431685142) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 119852807929896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 1117015860944044118) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1693419988264583272) (lf 1130514570432561222) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 774704907278172292) (lf 981886982408585274) (lf 7305766425083811184672) (lf 774704907278172292)) (node (lf 7449485359) (lf 105565330604086) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 1130493675819008012) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293467) (lf 6125039683181291503624) (lf 3293467) (lf 3293467))) (node (node (lf 10256777044239291965446) (lf 1117012563415990362) (lf 7305766428382346068006) (lf 10256777044239291965446)) (node (lf 1414164371814563866) (lf 7379535399074901999670) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789603) (lf 1130534358420930582) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 7969903241739952013320) (lf 3473749) (lf 3473749))) (node (node (lf 121506840682645) (lf 8486484144393913319452) (lf 7305793463174249873470) (lf 121506840682645)) (node (lf 4899512387) (lf 7822320312737077985344) (lf 4899512387) (lf 4899512387)) (node (lf 893029) (lf 138001058676774) (lf 893029) (lf 893029)) (node (lf 3441023) (lf 828759097855049740) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630814725) (lf 13422878792) (lf 7969885235038023893014) (lf 4630814725)) (node (lf 26940786647049) (lf 126450951569448) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 9150621013826612281444) (lf 16040714443) (lf 16040714443)) (node (lf 2007229) (lf 134704670769240) (lf 2007229) (lf 2007229))) (node (node (lf 1187857) (lf 105558888153099) (lf 7305658340891777351716) (lf 1187857)) (node (lf 11879686289) (lf 125356808634426) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 138003608600588) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 999889286356828168) (lf 3309863) (lf 3309863))) (node (node (lf 14563942549) (lf 126453166194790) (lf 828759099868315690) (lf 14563942549)) (node (lf 864795044787617948) (lf 864791191127326774) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892455) (lf 1130512368456482842) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 7231790286609372577804) (lf 3440993) (lf 3440993))) (node (node (lf 1318945) (lf 1116987273641295912) (lf 999907982081310788) (lf 1318945)) (node (lf 1026937276495052932) (lf 8412724209487914467392) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 958563) (lf 1103489672254357546) (lf 958563) (lf 958563)) (node (lf 900805696709787676) (lf 999910177346502668) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 1122439) (lf 15436177510) (lf 6493992588950267789338) (lf 1122439)) (node (lf 102266125508746) (lf 8486322023603420708908) (lf 102266125508746) (lf 102266125508746)) (node (lf 14698586323) (lf 1130493675550572552) (lf 14698586323) (lf 14698586323)) (node (lf 3449251) (lf 7010393326728413020168) (lf 3449251) (lf 3449251))) (node (node (lf 1450129) (lf 1117002668079775816) (lf 972878685588357156) (lf 1450129)) (node (lf 11437512784544503480342) (lf 125357748158536) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305051) (lf 1130496974890811412) (lf 15101305051) (lf 15101305051)) (node (lf 3424567) (lf 7969759126551875895304) (lf 3424567) (lf 3424567))) (node (node (lf 50031738724379) (lf 109961632350236) (lf 122058140155952) (lf 50031738724379)) (node (lf 175926223028256) (lf 8412724203990356328502) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720846502) (lf 134702523744288) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391851) (lf 7231817308207136849932) (lf 3391851) (lf 3391851))) (node (node (lf 1335331) (lf 1026920777309929512) (lf 999917878088761418) (lf 1335331)) (node (lf 48933166964805) (lf 8412697192288196706376) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023635) (lf 138000521297968) (lf 2023635) (lf 2023635)) (node (lf 94560953106443) (lf 7969687075554907602964) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 548899) (lf 126452897726504) (lf 101165002719252) (lf 548899)) (node (lf 10773096719422698307588) (lf 109956934729768) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 972888033719779464) (lf 8412724220483030745172) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974951) (lf 1103500668712976446) (lf 974951) (lf 974951))) (node (node (lf 1400971) (lf 1026920779927552054) (lf 6494001599448057430048) (lf 1400971)) (node (lf 130304007577741) (lf 1116987273641639980) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 134699302060040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326223) (lf 7305586267904576503816) (lf 3326223) (lf 3326223))) (node (node (lf 10537312403) (lf 7114244107) (lf 7969786164642314584102) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 14630600794) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025179297) (lf 1130496975025029142) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211591) (lf 855758702970912776) (lf 3211591) (lf 3211591))) (node (node (lf 1279039888305635348) (lf 864776897476165660) (lf 972886383511928902) (lf 1279039888305635348)) (node (lf 5033746499) (lf 900822187169611834) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801099) (lf 1103489671851704356) (lf 61030076801099) (lf 61030076801099)) (node (lf 3187075) (lf 6272640659568023879692) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 1035922481624170540) (lf 6493992586751244533782) (lf 1597603)) (node (lf 127005875298467) (lf 7114244136) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495254454881517580) (lf 1117019159478976598) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 136905708437720) (lf 138001997692998) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 647185) (lf 1026922976333217803) (lf 882793494874718240) (lf 647185)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 1130496974353940492) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490077) (lf 7231844327605877866504) (lf 3490077) (lf 3490077))) (node (node (lf 10805764245) (lf 123154362876000) (lf 8781505954281794551846) (lf 10805764245)) (node (lf 105015911211163) (lf 8264979114614571089974) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 1130493676758532122) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490135) (lf 972852293282758664) (lf 3490135) (lf 3490135))) (node (node (lf 6936696433977169445004) (lf 1035913683316555804) (lf 7969885257028256448574) (lf 6936696433977169445004)) (node (lf 6778691653) (lf 8486403099391829803072) (lf 6778691653) (lf 6778691653)) (node (lf 1941677) (lf 1130514568285077542) (lf 1941677) (lf 1941677)) (node (lf 100064886702087) (lf 792710507210866700) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 13221568645) (lf 14228217940) (lf 972859989864153110) (lf 13221568645)) (node (lf 10920940892388331929636) (lf 105564659515436) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15101190345) (lf 138000118751274) (lf 15101190345) (lf 15101190345)) (node (lf 1126034063100707004) (lf 16443490408) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 2214731785) (lf 1035933476740448320) (lf 6494019616045590200356) (lf 2214731785)) (node (lf 3959873587) (lf 116561118134336) (lf 3959873587) (lf 3959873587)) (node (lf 190221619118106) (lf 1130534357749841932) (lf 190221619118106) (lf 190221619118106)) (node (lf 3195179) (lf 828753600028393480) (lf 3195179) (lf 3195179))) (node (node (lf 12416458889) (lf 819740897712603164) (lf 855785095679164458) (lf 12416458889)) (node (lf 4362592311) (lf 8265042165009354391606) (lf 4362592311) (lf 4362592311)) (node (lf 61029808365607) (lf 122056126406682) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391845) (lf 999880490532110348) (lf 3391845) (lf 3391845))) (node (node (lf 10625612834976808796176) (lf 14227767336) (lf 972885278631592004) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 1026926275271098432) (lf 56630687899719) (lf 56630687899719)) (node (lf 974899) (lf 1103500667370799146) (lf 974899) (lf 974899)) (node (lf 85767678558219) (lf 122055186776076) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 1122313) (lf 16644104312) (lf 6494019610548032061466) (lf 1122313)) (node (lf 26941055131685) (lf 8486340038001930223660) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 1130496974085505032) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 999876092217098248) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 981901273039798283) (lf 999903581887250468) (lf 1812127763)) (node (lf 105015777091751) (lf 14227783764) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 1103486372243030036) (lf 15101304989) (lf 15101304989)) (node (lf 3440955) (lf 7010555456314998652936) (lf 3440955) (lf 3440955))) (node (node (lf 85232590957989897477251082) (lf 123155772080156) (lf 7969885249331675054128) (lf 85232590957989897477251082)) (node (lf 106115691421857) (lf 1026920777712959542) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870067985174806694) (lf 1103490771094913056) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211631) (lf 999883789067042828) (lf 3211631) (lf 3211631))) (node (node (lf 3422871587) (lf 900822184887795752) (lf 122060287049816) (lf 3422871587)) (node (lf 48933166964745) (lf 8486511190180933402696) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056371) (lf 138001461477438) (lf 2056371) (lf 2056371)) (node (lf 1138728) (lf 828750302298767380) (lf 1138728) (lf 1138728))))) (node (node (node (node (lf 1204357) (lf 136348770959400) (lf 999907978860085268) (lf 1204357)) (node (lf 94569074278532) (lf 1035937872303685672) (lf 94569074278532) (lf 94569074278532)) (node (lf 7181393995) (lf 9150621005030519259220) (lf 7181393995) (lf 7181393995)) (node (lf 7986798647) (lf 138001460822078) (lf 7986798647) (lf 7986798647))) (node (node (lf 3020136461) (lf 1116992772475125814) (lf 999890387479085088) (lf 3020136461)) (node (lf 8707709976289488486564) (lf 9150566939844758159404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104419557713788998) (lf 1103463281961631756) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211543) (lf 675614717875765256) (lf 3211543) (lf 3211543))) (node (node (lf 14295474325) (lf 1008926169741606923) (lf 882806693175001126) (lf 14295474325)) (node (lf 16711622839) (lf 15033253984) (lf 16711622839) (lf 16711622839)) (node (lf 15101272225) (lf 1103486372377247766) (lf 15101272225) (lf 15101272225)) (node (lf 3342663) (lf 7969876220142187741192) (lf 3342663) (lf 3342663))) (node (node (lf 88521223397517) (lf 8486403079600620503068) (lf 972888582535184458) (lf 88521223397517)) (node (lf 15235326147) (lf 8486484160886587736122) (lf 15235326147) (lf 15235326147)) (node (lf 13355938164705535475754) (lf 134705073913892) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3416479) (lf 999890386136907788) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 12214255627) (lf 999890386807996438) (lf 1409359877)) (node (lf 126456052375686) (lf 1117012562409111592) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449731147) (lf 1035947768177016922) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 1130522267282505802) (lf 2056411) (lf 2056411))) (node (node (lf 647215) (lf 102263641948218) (lf 999917875270189088) (lf 647215)) (node (lf 35737416622121) (lf 12214681654) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101272277) (lf 1130507969470382092) (lf 15101272277) (lf 15101272277)) (node (lf 3244321) (lf 720650714149552136) (lf 3244321) (lf 3244321))) (node (node (lf 10805764233) (lf 1117015860944044043) (lf 891803992664358950) (lf 10805764233)) (node (lf 9224218816401005428890) (lf 9150422830154240180278) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076771388835266596) (lf 1130496975293464602) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391835) (lf 5682263784414951669772) (lf 3391835) (lf 3391835))) (node (node (lf 8117414155484147122316) (lf 837764092583575592) (lf 7969903271426765963326) (lf 8117414155484147122316)) (node (lf 125908377215173) (lf 8043735284817523802176) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960527) (lf 134701315325990) (lf 7449960527) (lf 7449960527)) (node (lf 85771235426332) (lf 122058139861004) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 11074183301) (lf 14630469643) (lf 6272613645666841002010) (lf 11074183301)) (node (lf 58827831877675) (lf 119858310889516) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101141137) (lf 1130484879457419272) (lf 15101141137) (lf 15101141137)) (node (lf 25636552766) (lf 138004682096744) (lf 25636552766) (lf 25636552766))) (node (node (lf 10805715085) (lf 954873081225707592) (lf 765702103586127908) (lf 10805715085)) (node (lf 12550824099) (lf 125357211287616) (lf 12550824099) (lf 12550824099)) (node (lf 121510733373595) (lf 1130488178797658132) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391789) (lf 7453232278088559411208) (lf 3391789) (lf 3391789))) (node (node (lf 828750302433935496) (lf 1026906483658653724) (lf 7453340383171314171946) (lf 828750302433935496)) (node (lf 105565935583414) (lf 8043735279319965663286) (lf 105565935583414) (lf 105565935583414)) (node (lf 108203214755541699262988326) (lf 1130534358689366042) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539301) (lf 6272568601973985820684) (lf 3539301) (lf 3539301))) (node (node (lf 10805813393) (lf 15301640232) (lf 909835983359918150) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 8412670170690432434248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13651122103079349665842) (lf 1103512761998884906) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 1026906486276390940) (lf 6051225691885624573972) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 79791760605864921497911300) (lf 837769590141796363) (lf 765696606027989018) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 864785693569187884) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308436063486623812) (lf 1103486371437723656) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293449) (lf 5903624711100845686792) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 1026937269984591883) (lf 999910178957115428) (lf 14161191059)) (node (lf 135802102669479) (lf 126458065109076) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269373646) (lf 1103500665894404116) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244351) (lf 999895883426693128) (lf 3244351) (lf 3244351))) (node (node (lf 120409073885339) (lf 136349911810076) (lf 972874283515314224) (lf 120409073885339)) (node (lf 106115557171377) (lf 7822284280641524072506) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755017) (lf 134705073881120) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359091) (lf 828750301761896460) (lf 3359091) (lf 3359091))) (node (node (lf 11208532131) (lf 1035930175722176552) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 1026930673317609544) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224480056518695862450) (lf 138002266783818) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 102263641554984) (lf 7453205263087864905748) (lf 102263641554984) (lf 102263641554984)))))) (node (node (node (node (node (lf 286725) (lf 116557561364520) (lf 828753600833699860) (lf 286725)) (node (lf 12013854883) (lf 981890277923356712) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 1008922871206690900) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007269) (lf 16845832296) (lf 2007269) (lf 2007269))) (node (node (lf 1138699) (lf 954863185621057590) (lf 891797395594592282) (lf 1138699)) (node (lf 97318390292645) (lf 900814490588217388) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 1130512367248523272) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260685) (lf 7969660047360073564168) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 1117009264881107028) (lf 7010528451209908797478) (lf 14161240211)) (node (lf 105015642742935) (lf 15301640278) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 1103469879702585366) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 122058139828232) (lf 3408193) (lf 3408193))) (node (node (lf 8043618171440365453450) (lf 8486322014807327686684) (lf 104465953521726) (lf 8043618171440365453450)) (node (lf 869299194305118368) (lf 8486367067296275890234) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731139051561) (lf 1103473179177041956) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375481) (lf 7969714092754625363980) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335431) (lf 837764092583575563) (lf 5903651740395191353366) (lf 1335431)) (node (lf 1368103) (lf 1026937269984591912) (lf 1368103) (lf 1368103)) (node (lf 113263322349706) (lf 1117012562409111638) (lf 113263322349706) (lf 113263322349706)) (node (lf 136356019617974) (lf 134705074176068) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 702640716170477700) (lf 954865381221548043) (lf 792721502327144480) (lf 702640716170477700)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 1103469879031496716) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 999883788798607368) (lf 3195163) (lf 3195163))) (node (node (lf 10256632915856606773254) (lf 1035947770391609434) (lf 101166210678822) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 15435907174) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 1103500666028621846) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 999907978054778888) (lf 3375445) (lf 3375445))) (node (node (lf 103914386186381) (lf 9150539909450900865052) (lf 14899675240) (lf 103914386186381)) (node (lf 15235375299) (lf 1026922976736215098) (lf 15235375299) (lf 15235375299)) (node (lf 7315742821) (lf 1130496976098770982) (lf 7315742821) (lf 7315742821)) (node (lf 3359103) (lf 7969759128750899150860) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630618117) (lf 12886007872) (lf 101165136936982) (lf 4630618117)) (node (lf 26940786663433) (lf 1035953265466703912) (lf 26940786663433) (lf 26940786663433)) (node (lf 1958095) (lf 9150621011627589025888) (lf 1958095) (lf 1958095)) (node (lf 2056381) (lf 1130534361910591562) (lf 2056381) (lf 2056381))) (node (node (lf 1695883) (lf 900825487650652224) (lf 6494001601647080685604) (lf 1695883)) (node (lf 11215908654132681310224) (lf 12482953274) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711950553) (lf 1130514566540247052) (lf 16711950553) (lf 16711950553)) (node (lf 3211559) (lf 7010501413119470108680) (lf 3211559) (lf 3211559))) (node (node (lf 14564139159) (lf 1117018060974129252) (lf 972868785957175334) (lf 14564139159)) (node (lf 12953559213) (lf 8265006136212335362102) (lf 12953559213) (lf 12953559213)) (node (lf 1099008066820260004) (lf 1130507970409906202) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3318163) (lf 6493920523659648335884) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 1026915279751708712) (lf 1071961172301643838) (lf 2080595991)) (node (lf 954873085387358340) (lf 8265123235300205346880) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941681) (lf 134702523826218) (lf 1941681) (lf 1941681)) (node (lf 819740903148535836) (lf 7305793435686459179020) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 188423) (lf 15301959780) (lf 7453205266386399789082) (lf 188423)) (node (lf 90068884532267569981440010) (lf 136350985551916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 1103469878763061256) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 6124949611188743929864) (lf 3260675) (lf 3260675))) (node (node (lf 1187977) (lf 1035937874518523976) (lf 792723701350400036) (lf 1187977)) (node (lf 11437260579116744491030) (lf 13422477384) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9224371956933029609626) (lf 1103473178103300116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244337) (lf 6494019600652427411464) (lf 3244337) (lf 3244337))) (node (node (lf 972878685320413320) (lf 774704904928591900) (lf 122057200042026) (lf 972878685320413320)) (node (lf 1581121) (lf 8265123229802647207990) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 1103475377931894816) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309929) (lf 6493947545257412608012) (lf 3309929) (lf 3309929))) (node (node (lf 12953329809) (lf 864791188308672552) (lf 122059079090246) (lf 12953329809)) (node (lf 1035941177416278150) (lf 1026930672914841672) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007219) (lf 1130514568956166192) (lf 2007219) (lf 2007219)) (node (lf 1116978478555529244) (lf 7231817312605183361044) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 548875) (lf 123154631229480) (lf 7010528441314304147476) (lf 548875)) (node (lf 8338730055520019054755) (lf 105560230330408) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495625) (lf 1117009263874195540) (lf 13490495625) (lf 13490495625)) (node (lf 8121147495) (lf 1130512370872401982) (lf 8121147495) (lf 8121147495))) (node (node (lf 614411) (lf 981884783653765174) (lf 6272631663363885400096) (lf 614411)) (node (lf 103915728511141) (lf 9150539918246993887276) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834406084) (lf 1130522262853320712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244303) (lf 6124994647185017716744) (lf 3244303) (lf 3244303))) (node (node (lf 46731190509573) (lf 123154631229526) (lf 828759099599880230) (lf 46731190509573)) (node (lf 9076653869361651925158) (lf 123159932829786) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556769312) (lf 1103473178237517846) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522881) (lf 7453340364479616499720) (lf 3522881) (lf 3522881))) (node (node (lf 18143888236557) (lf 837755299711893532) (lf 972885284000301124) (lf 18143888236557)) (node (lf 1597507) (lf 900822185827434554) (lf 1597507) (lf 1597507)) (node (lf 13282196222757233557544) (lf 134702523777060) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3473785) (lf 7010501415318493364236) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597579) (lf 94563771711499) (lf 999887088273063958) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 123151745466408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5033730061) (lf 1035953265466703958) (lf 5033730061) (lf 5033730061)) (node (lf 1693419988264583256) (lf 1103500669249847366) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 139271) (lf 981886979388424203) (lf 855771897110446112) (lf 139271)) (node (lf 3154468903) (lf 109963377180726) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 1103473177566429196) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375389) (lf 6272613635771236352008) (lf 3375389) (lf 3375389))) (node (node (lf 84023517546408279781031942) (lf 1117012563684425818) (lf 7969849215037097885734) (lf 84023517546408279781031942)) (node (lf 105016045559963) (lf 7822257256844736544822) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504007363) (lf 1103469879971020826) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 999910177078067208) (lf 3490133) (lf 3490133))) (node (node (lf 103914654638221) (lf 9150566931048665137180) (lf 7969876249829001691198) (lf 103914654638221)) (node (lf 5704851525) (lf 900825484362317888) (lf 5704851525) (lf 5704851525)) (node (lf 7315693613) (lf 1130507971215212582) (lf 7315693613) (lf 7315693613)) (node (lf 3473791) (lf 7010555458514021908492) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9463472261) (lf 13422362635) (lf 999907978994302998) (lf 9463472261)) (node (lf 57727649128485) (lf 1117019159478976552) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 1117018059967381604) (lf 14966972615) (lf 14966972615)) (node (lf 1941725) (lf 1103512765085892696) (lf 1941725) (lf 1941725))) (node (node (lf 1140957193) (lf 981890277923356683) (lf 7969741127546529169444) (lf 1140957193)) (node (lf 12953460881) (lf 12483117114) (lf 12953460881) (lf 12953460881)) (node (lf 50033349713947) (lf 134699570495500) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 738665112659066888) (lf 3326247) (lf 3326247))) (node (node (lf 12416360585) (lf 1117019160754192486) (lf 7010555475006696325162) (lf 12416360585)) (node (lf 1564735) (lf 9150449851752004452406) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 1130514567479771162) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490145) (lf 7305577262904345001996) (lf 3490145) (lf 3490145))) (node (node (lf 35736342749213) (lf 12214255656) (lf 891820485338775620) (lf 35736342749213)) (node (lf 1026937276696404100) (lf 8486511185782886891584) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 958547) (lf 1103490771766001706) (lf 958547) (lf 958547)) (node (lf 954848891969896476) (lf 909804097522712588) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1237127) (lf 1106026) (lf 6272640667264605274138) (lf 1237127)) (node (lf 837764100167843978) (lf 9150404810258172526636) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916739) (lf 1103473177297993736) (lf 14295916739) (lf 14295916739)) (node (lf 3514795) (lf 7231754255613330292744) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 116557292945492) (lf 122058140057636) (lf 1204243)) (node (lf 105015777091763) (lf 126457259802696) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853205) (lf 1103478675661520916) (lf 14832853205) (lf 14832853205)) (node (lf 3522871) (lf 999892584891760648) (lf 3522871) (lf 3522871))) (node (node (lf 50031738740763) (lf 116558702215196) (lf 101166881767472) (lf 50031738740763)) (node (lf 1441187619047604256) (lf 8486511180285328752694) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1071983720075411622) (lf 138001058627616) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3441003) (lf 7305604284502109274124) (lf 3441003) (lf 3441003))) (node (node (lf 2617548835) (lf 1035927976698888232) (lf 972888577166475338) (lf 2617548835)) (node (lf 57729259987013) (lf 8486484168583169130568) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023603) (lf 1130534360165761072) (lf 2023603) (lf 2023603)) (node (lf 94567328481320) (lf 6051252713483388846100) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166161960) (lf 7453367392674450538516) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 981894675969933352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 9150593983432754987092) (lf 1663051) (lf 1663051)) (node (lf 974935) (lf 1130522266477199422) (lf 974935) (lf 974935))) (node (node (lf 1663115) (lf 1035927978913873974) (lf 828753601639006240) (lf 1663115)) (node (lf 103915460010125) (lf 8412697176895033917484) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834291348) (lf 137997836943368) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195157) (lf 7453160220494521352200) (lf 3195157) (lf 3195157))) (node (node (lf 14295408787) (lf 9329000534) (lf 999895885439959078) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 136354072559706) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321377) (lf 1130500273559961622) (lf 15101321377) (lf 15101321377)) (node (lf 3227975) (lf 8781505937789120135176) (lf 3227975) (lf 3227975))) (node (node (lf 1279039888305635340) (lf 7822320292945868685340) (lf 122059079745606) (lf 1279039888305635340)) (node (lf 13356277955) (lf 9150485882748046737466) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 1103490771363348516) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 6494001588452941152268) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 94567328989228) (lf 6494001593950499291158) (lf 7158066364012550996100)) (node (lf 100066766635142) (lf 136347495612456) (lf 100066766635142) (lf 100066766635142)) (node (lf 182526178525196) (lf 136347495776342) (lf 182526178525196) (lf 182526178525196)) (node (lf 136905708437688) (lf 1103512763877933126) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 253963) (lf 1026922978950807610) (lf 7969885240535582031904) (lf 253963)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (node (lf 103972048137830297584173128) (lf 1130500272888872972) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3522845) (lf 7305631303900850290696) (lf 3522845) (lf 3522845))) (node (node (lf 10134659209) (lf 123152416636939) (lf 7453376409769309945894) (lf 10134659209)) (node (lf 9224227824150620029098) (lf 8412553067204515938358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 59930162274341) (lf 1103473178505953306) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178841) (lf 122054918340616) (lf 3178841) (lf 3178841))) (node (node (lf 8117288054694580748428) (lf 1116978477548781596) (lf 999907981678657598) (lf 8117288054694580748428)) (node (lf 117111478853827) (lf 900825485704495168) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906676909) (lf 1103500667102363686) (lf 15906676909) (lf 15906676909)) (node (lf 116557292929035) (lf 855785093665898508) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 10000375941) (lf 1106006) (lf 122055857864726) (lf 10000375941)) (node (lf 1400875) (lf 109962706092076) (lf 1400875) (lf 1400875)) (node (lf 1695945) (lf 16846143605) (lf 1695945) (lf 1695945)) (node (lf 7986864191) (lf 16846143592) (lf 7986864191) (lf 7986864191))) (node (node (lf 3288473609) (lf 105560230330375) (lf 828755800930730020) (lf 3288473609)) (node (lf 12550856883) (lf 12885606464) (lf 12550856883) (lf 12550856883)) (node (lf 1558295504352788506) (lf 1103464382010146836) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 7010510420318724866056) (lf 3244331) (lf 3244331))) (node (node (lf 14563942537) (lf 900805692213231644) (lf 909828291207708714) (lf 14563942537)) (node (lf 4228341815) (lf 8412616117599299239990) (lf 4228341815) (lf 4228341815)) (node (lf 65428391780391) (lf 138003608715290) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424613) (lf 666609717644263436) (lf 3424613) (lf 3424613))) (node (node (lf 10625756950164884652048) (lf 704552) (lf 122058944872516) (lf 10625756950164884652048)) (node (lf 98530627489893313900199942) (lf 1035933474525855808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 138003608846378) (lf 811091) (lf 811091)) (node (lf 85771235803164) (lf 1071933684510949388) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 40134926016521) (lf 16643981323) (lf 828755800259641370) (lf 40134926016521)) (node (lf 26941055131661) (lf 837764095804915756) (lf 26941055131661) (lf 26941055131661)) (node (lf 981901281160872082) (lf 1130500272620437512) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211529) (lf 630578721601978376) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 1008922873824018516) (lf 882795693897973796) (lf 10134659219)) (node (lf 105015777091735) (lf 119860995244116) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 1130507970007253012) (lf 14832803997) (lf 14832803997)) (node (lf 3473723) (lf 7231916385199915925512) (lf 3473723) (lf 3473723))) (node (node (lf 85232590957989897410068490) (lf 125354795368476) (lf 891809490222497840) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 9150611981338590085174) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755045) (lf 1130512368859136032) (lf 66527500755045) (lf 66527500755045)) (node (lf 3285391) (lf 6051252709085342334988) (lf 3285391) (lf 3285391))) (node (node (lf 6644097059) (lf 102260353220648) (lf 1071975465952804952) (lf 6644097059)) (node (lf 57729259986953) (lf 1008916274808094792) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859795) (lf 134703329247300) (lf 1859795) (lf 1859795)) (node (lf 100064618266664) (lf 7010483405318030360596) (lf 100064618266664) (lf 100064618266664))))) (node (node (node (node (lf 1335429) (lf 11543085067) (lf 891794097059708948) (lf 1335429)) (node (lf 125355869642914) (lf 109958276907048) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979639883) (lf 1117009263874359380) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986667575) (lf 1130534361105285182) (lf 7986667575) (lf 7986667575))) (node (node (lf 80999653353768227677749252) (lf 864793387331960843) (lf 747685506053357600) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 8486529189186280128556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419557713788950) (lf 1130484879725854732) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227927) (lf 5903651732698609958920) (lf 3227927) (lf 3227927))) (node (node (lf 14295408773) (lf 1008926172627337306) (lf 891813892429758502) (lf 14295408773)) (node (lf 16711688377) (lf 136354475212896) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976714764448) (lf 1130507970141470742) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457353) (lf 999906878543134728) (lf 3457353) (lf 3457353))) (node (node (lf 121506840682651) (lf 9150485866255372320796) (lf 122059348181066) (lf 121506840682651)) (node (lf 13624729795) (lf 981886980462428218) (lf 13624729795) (lf 13624729795)) (node (lf 13355938164705535279146) (lf 138003608797220) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3441021) (lf 747674510937079820) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483101701) (lf 12214951990) (lf 7453250300183650320406) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1026943867054456872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 9150621008329054142554) (lf 7449731143) (lf 7449731143)) (node (lf 2056379) (lf 122059347632202) (lf 2056379) (lf 2056379))) (node (node (lf 81605370723245044590002182) (lf 102261695397899) (lf 972865487422292000) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 136351656640566) (lf 35737416605737) (lf 35737416605737)) (node (lf 136903762026697) (lf 891789699885613068) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277089) (lf 6125057697579801018376) (lf 3277089) (lf 3277089))) (node (node (lf 12416458903) (lf 1117015862219309152) (lf 7969903258232626429990) (lf 12416458903)) (node (lf 9224227823600260169882) (lf 7379562420672666271798) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304034852) (lf 1130500273828397082) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440987) (lf 5903624713299868942348) (lf 3440987) (lf 3440987))) (node (node (lf 8117414157133615890572) (lf 864785690750451752) (lf 909831585313407038) (lf 8117414157133615890572)) (node (lf 117111478853765) (lf 8265096213702441074752) (lf 117111478853765) (lf 117111478853765)) (node (lf 13503516619794991923246) (lf 137999850209318) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 774704907143184412) (lf 101164465848332) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 13221666949) (lf 14630871130) (lf 828750302701420570) (lf 13221666949)) (node (lf 58827831894059) (lf 123156845821996) (lf 58827831894059) (lf 58827831894059)) (node (lf 1646737) (lf 1103464381204840456) (lf 1646737) (lf 1646737)) (node (lf 25636487230) (lf 5460866824533992112136) (lf 25636487230) (lf 25636487230))) (node (node (lf 11879456909) (lf 109960223178824) (lf 828759099465662500) (lf 11879456909)) (node (lf 12550824083) (lf 126456722931776) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 1103469879568367636) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457325) (lf 7969741112153366380552) (lf 3457325) (lf 3457325))) (node (node (lf 972865490509791368) (lf 1035913683047612444) (lf 999903582289903658) (lf 972865490509791368)) (node (lf 105565935583414) (lf 8412670160794827784246) (lf 105565935583414) (lf 105565935583414)) (node (lf 108203214782563297027211302) (lf 1103472079396962336) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359079) (lf 828744804203675660) (lf 3359079) (lf 3359079))) (node (node (lf 12953329821) (lf 15435874344) (lf 8781560015069509140550) (lf 12953329821)) (node (lf 127007486189767) (lf 8486457146985404858440) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023669) (lf 1130534359763107882) (lf 2023669) (lf 2023669)) (node (lf 1035913685262712860) (lf 6125012668180596998164) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 9740205152082650513412) (lf 837769595577647158) (lf 122058139975706) (lf 9740205152082650513412)) (node (lf 11068262641749675245580) (lf 7822320301741961707564) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544308436063486623764) (lf 1130507969201946632) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326217) (lf 6124985639985762959368) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 1026937272601968724) (lf 999917875538624548) (lf 10403111059)) (node (lf 135802102669463) (lf 14227947604) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034212570) (lf 134700107366420) (lf 15034212570) (lf 15034212570)) (node (lf 3277119) (lf 792708308187611144) (lf 3277119) (lf 3277119))) (node (node (lf 120409073868947) (lf 6863008536317934354460) (lf 882809992917844030) (lf 120409073868947)) (node (lf 106115557171361) (lf 864793388808405050) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500754985) (lf 138003608764448) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391859) (lf 7010483400919983849484) (lf 3391859) (lf 3391859))) (node (node (lf 11476967587) (lf 102261695397928) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745161) (lf 9150611991234194735176) (lf 57730333745161) (lf 57730333745161)) (node (lf 991349) (lf 134704671424600) (lf 991349) (lf 991349)) (node (lf 102263909990440) (lf 7969714097152671875092) (lf 102263909990440) (lf 102263909990440)))))) (node (node (node (node (node (lf 548869) (lf 9060401192) (lf 7305658332095684329492) (lf 548869)) (node (lf 15235080355) (lf 1008911876090232872) (lf 15235080355) (lf 15235080355)) (node (lf 14564270279) (lf 1026937269984608340) (lf 14564270279) (lf 14564270279)) (node (lf 2007253) (lf 134706147819630) (lf 2007253) (lf 2007253))) (node (node (lf 106507) (lf 954863185889493046) (lf 999917874867535898) (lf 106507)) (node (lf 97318390292621) (lf 9150485875051465343020) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237829) (lf 1103492968507588616) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293453) (lf 999880490263674888) (lf 3293453) (lf 3293453))) (node (node (lf 7748434236364146507923) (lf 1117009265149542484) (lf 7453250308979743342630) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 15435874390) (lf 135802505322647) (lf 135802505322647)) (node (lf 23623114840) (lf 1130491477466808342) (lf 23623114840) (lf 23623114840)) (node (lf 3440961) (lf 101164197412872) (lf 3440961) (lf 3440961))) (node (node (lf 981886983751221386) (lf 9150404801462079504412) (lf 1071961177267748926) (lf 981886983751221386)) (node (lf 869299194305052832) (lf 864793390150582330) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 66527500509225) (lf 1130494776941264932) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408249) (lf 6125057699778824273932) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597575) (lf 837764098019508268) (lf 6272586621870053474326) (lf 1597575)) (node (lf 56628540153895) (lf 1035944469373550632) (lf 56628540153895) (lf 56628540153895)) (node (lf 119860593516682) (lf 1026943867054456918) (lf 119860593516682) (lf 119860593516682)) (node (lf 2039929) (lf 138003609059396) (lf 2039929) (lf 2039929))) (node (node (lf 774698310208405636) (lf 954865384912748602) (lf 891813892027105312) (lf 774698310208405636)) (node (lf 3288719399) (lf 1116987273641803820) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 1130491476795719692) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244315) (lf 693629116385280008) (lf 3244315) (lf 3244315))) (node (node (lf 10256777031044682629126) (lf 119853881704459) (lf 1071957877524906022) (lf 10256777031044682629126)) (node (lf 1414164371814629418) (lf 136354877866086) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504023779) (lf 138003608682518) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 891787499989942280) (lf 3391829) (lf 3391829))) (node (node (lf 121506572230797) (lf 1026906483659030556) (lf 130856783380590) (lf 121506572230797)) (node (lf 8338874188302428700867) (lf 1035930175990972474) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893035) (lf 1130500274633703462) (lf 893035) (lf 893035)) (node (lf 3383707) (lf 999892585160196108) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 12885426187) (lf 999903580947726358) (lf 2483200005)) (node (lf 57727649128487) (lf 125351439925288) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 1117015860944126048) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 122060287156312) (lf 2007277) (lf 2007277))) (node (node (lf 1695879) (lf 900825487919087680) (lf 828753601907441700) (lf 1695879)) (node (lf 106114751766673) (lf 119859250413626) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885001) (lf 1103500665357533196) (lf 16711885001) (lf 16711885001)) (node (lf 3227943) (lf 7305649318299359805448) (lf 3227943) (lf 3227943))) (node (node (lf 10805747849) (lf 1117018061242564708) (lf 122056931606566) (lf 10805747849)) (node (lf 12953559197) (lf 8412580088802280210486) (lf 12953559197) (lf 12953559197)) (node (lf 9003074083391570215076) (lf 1103489671180615706) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375457) (lf 828743704692031500) (lf 3375457) (lf 3375457))) (node (node (lf 4228112411) (lf 1035922479140667432) (lf 7453376426261984362564) (lf 4228112411)) (node (lf 1026930679425286276) (lf 8412697187890150195264) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15973843120) (lf 138001058709546) (lf 15973843120) (lf 15973843120)) (node (lf 819740903416971292) (lf 7453367388276404027404) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 319495) (lf 15436144742) (lf 7969714100451206758426) (lf 319495)) (node (lf 102815948431523) (lf 7379517379178834346028) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 1130491476527284232) (lf 6107603027) (lf 6107603027)) (node (lf 3285391) (lf 6272523563778688778248) (lf 3285391) (lf 3285391))) (node (node (lf 11879587985) (lf 109960223342664) (lf 882806693040783396) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 119860189937736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224362949183415074970) (lf 1130494775867523092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260721) (lf 7010528434717234380808) (lf 3260721) (lf 3260721))) (node (node (lf 1269787) (lf 100066027552796) (lf 882806693846089776) (lf 1269787)) (node (lf 35738356162593) (lf 8486484158687564480566) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 1130496975696117792) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342697) (lf 828747003226963980) (lf 3342697) (lf 3342697))) (node (node (lf 15101075617) (lf 100061329932328) (lf 1071978770393317446) (lf 15101075617)) (node (lf 1035941177349128326) (lf 1035937872303800392) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056439) (lf 1103500667773452336) (lf 2056439) (lf 2056439)) (node (lf 1116978478823964700) (lf 7305604288900155785236) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 286739) (lf 125353386082344) (lf 7969759133148945661972) (lf 286739)) (node (lf 1351717) (lf 1116998268757737512) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 981901274113589332) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147479) (lf 909831586185822270) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155211) (lf 1008906381149601846) (lf 7305649331493499338784) (lf 1155211)) (node (lf 97318390243469) (lf 1026915279752052780) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 134705073684488) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260687) (lf 6272568599774962565128) (lf 3260687) (lf 3260687))) (node (node (lf 1243008891726479364) (lf 125353386082390) (lf 7010555472807673069606) (lf 1243008891726479364)) (node (lf 9076653869361651925142) (lf 125358956118106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321437) (lf 1130494776001740822) (lf 15101321437) (lf 15101321437)) (node (lf 3547567) (lf 7969849198544423469064) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 9150422815860589019164) (lf 122058945527876) (lf 15944730714125)) (node (lf 4765294659) (lf 8265042167208377647162) (lf 4765294659) (lf 4765294659)) (node (lf 61030211084363) (lf 138001058660388) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506553) (lf 7969732107153134878732) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335443) (lf 1026915282369413164) (lf 6125057705276382412822) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 125351037157416) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 182526178574404) (lf 125351439925334) (lf 182526178574404) (lf 182526178574404)) (node (lf 1693419988130267224) (lf 138003609075782) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 253969) (lf 981886982677020730) (lf 7305793446681575456800) (lf 253969)) (node (lf 4228243499) (lf 116560447045686) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 1130494775330652172) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391773) (lf 6493974564656153624584) (lf 3391773) (lf 3391773))) (node (node (lf 12282159251) (lf 1026943869403299936) (lf 999903582021468198) (lf 12282159251)) (node (lf 105015911276715) (lf 837769592020877366) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007331) (lf 1130491477735243802) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 909801898499457032) (lf 3359063) (lf 3359063))) (node (node (lf 121506840682637) (lf 8412724189696705167388) (lf 999906882167013438) (lf 121506840682637)) (node (lf 6778593349) (lf 8265042170506912530496) (lf 6778593349) (lf 6778593349)) (node (lf 892973) (lf 1103490771497566246) (lf 892973) (lf 892973)) (node (lf 3506559) (lf 7305703363693911605260) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10000343173) (lf 13422911560) (lf 891795196571336726) (lf 10000343173)) (node (lf 57727112224777) (lf 100067101294636) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 137998105485324) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 1130534362850115672) (lf 1941693) (lf 1941693))) (node (node (lf 2214731789) (lf 1008911876090232843) (lf 999890387747520548) (lf 2214731789)) (node (lf 105564995944592) (lf 136351925076026) (lf 105564995944592) (lf 105564995944592)) (node (lf 190221619183690) (lf 137998105378828) (lf 190221619183690) (lf 190221619183690)) (node (lf 3457321) (lf 6272640657369000624136) (lf 3457321) (lf 3457321))) (node (node (lf 14563844233) (lf 136348770959466) (lf 7969786166841337839658) (lf 14563844233)) (node (lf 35738356244535) (lf 7822320307239519846454) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616103) (lf 1103500666297057306) (lf 61029942616103) (lf 61029942616103)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 12885426216) (lf 909834883848290372) (lf 53330676293661)) (node (lf 1630279) (lf 9150593972437638709312) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 1130512369530224682) (lf 974947) (lf 974947)) (node (lf 954848888546885643) (lf 999917873928011788) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 1368199) (lf 868363) (lf 828753601236353050) (lf 1368199)) (node (lf 102266058326154) (lf 7084387488397454164012) (lf 102266058326154) (lf 102266058326154)) (node (lf 14295916691) (lf 1130494775062216712) (lf 14295916691) (lf 14295916691)) (node (lf 3547567) (lf 7305541231908302716936) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 116554004594699) (lf 101166076461092) (lf 1543675923)) (node (lf 101717107957927) (lf 13422641224) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 1130500273425743892) (lf 14832853149) (lf 14832853149)) (node (lf 3359035) (lf 765686710423339016) (lf 3359035) (lf 3359035))) (node (node (lf 50031738707987) (lf 10469687324) (lf 7969849220534656024624) (lf 50031738707987)) (node (lf 175926222913568) (lf 9150593966940080570422) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108012517094375590) (lf 1103486373048336416) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457387) (lf 7453178237092054122508) (lf 3457387) (lf 3457387))) (node (node (lf 2885984291) (lf 100062672109608) (lf 122059347525706) (lf 2885984291)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056419) (lf 104465953628222) (lf 2056419) (lf 2056419)) (node (lf 1105960) (lf 6125039689778361270292) (lf 1105960) (lf 1105960))))) (node (node (node (node (lf 1106053) (lf 9329000488) (lf 882786897804951572) (lf 1106053)) (node (lf 125905692565667) (lf 1008916274136809512) (lf 125905692565667) (lf 125905692565667)) (node (lf 7181295691) (lf 8486529211176512684116) (lf 7181295691) (lf 7181295691)) (node (lf 974903) (lf 138003609010238) (lf 974903) (lf 974903))) (node (node (lf 1155085) (lf 1035927979182309430) (lf 7010510433512864399392) (lf 1155085)) (node (lf 130303739076749) (lf 8486484153190006341676) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106488855) (lf 1103512759717183496) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 7969669054559328321544) (lf 3227925) (lf 3227925))) (node (node (lf 117108525670547) (lf 136348502523990) (lf 792724800862027814) (lf 117108525670547)) (node (lf 12953526455) (lf 125359358771296) (lf 12953526455) (lf 12953526455)) (node (lf 15101305049) (lf 134702523662358) (lf 15101305049) (lf 15101305049)) (node (lf 3260743) (lf 7305793433487435923464) (lf 3260743) (lf 3260743))) (node (node (lf 1279038238836817932) (lf 8265042150715703230492) (lf 108864000032838) (lf 1279038238836817932)) (node (lf 13624713411) (lf 9150539925943575281722) (lf 13624713411) (lf 13624713411)) (node (lf 58830516477995) (lf 1130514568150859812) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375485) (lf 828753600296828940) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1089541) (lf 1116987274916986924) (lf 828753600967917590) (lf 1089541)) (node (lf 126455045701766) (lf 1035947767908483112) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 1121531563521802424) (lf 1130534361642156102) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 385055) (lf 1035930178205564986) (lf 999907979665391648) (lf 385055)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (node (lf 12691900403601495457864) (lf 134702523580428) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3178785) (lf 7969714090555602108424) (lf 3178785) (lf 3178785))) (node (node (lf 12416376981) (lf 123154631311456) (lf 7969885243834116915238) (lf 12416376981)) (node (lf 9224227824150620029082) (lf 8486340043499488362550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280644) (lf 1130494776270176282) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342681) (lf 1071931485487693832) (lf 3342681) (lf 3342681))) (node (node (lf 8117414157133615939732) (lf 11543085096) (lf 891817186803892286) (lf 8117414157133615939732)) (node (lf 125907571876035) (lf 9150485886046581620800) (lf 125907571876035) (lf 125907571876035)) (node (lf 1957999) (lf 122056931713062) (lf 1957999) (lf 1957999)) (node (lf 136348502523915) (lf 882806691430170636) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 11074117765) (lf 704523) (lf 6051252716781923729434) (lf 11074117765)) (node (lf 58827026571307) (lf 116559775957036) (lf 58827026571307) (lf 58827026571307)) (node (lf 1843407) (lf 1103458883646619656) (lf 1843407) (lf 1843407)) (node (lf 25636552814) (lf 138004683014254) (lf 25636552814) (lf 25636552814))) (node (node (lf 3288604689) (lf 1116998269764829248) (lf 7010528450110397169700) (lf 3288604689)) (node (lf 12282388643) (lf 119859653066816) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350219) (lf 1130485979774369812) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260715) (lf 7231871349203642138632) (lf 3260715) (lf 3260715))) (node (node (lf 14564139169) (lf 85767678656540) (lf 122058140106794) (lf 14564139169)) (node (lf 96111964126363120197550110) (lf 900819988146356278) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 134700510019610) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 8781316788803793485836) (lf 3457381) (lf 3457381))) (node (node (lf 87046201075363972919820304) (lf 14630469672) (lf 1071964470836527172) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 954873077937373256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 134701583761450) (lf 811059) (lf 811059)) (node (lf 981870490002604060) (lf 5682272796012252938260) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 9740061023700435124228) (lf 16644137080) (lf 7010528444612839030810) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 134702523547656) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 5534689829625983565832) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 1008922874092453972) (lf 7969885242734605287460) (lf 10403094675)) (node (lf 135802505339063) (lf 123159530176596) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008927827197329564) (lf 1103489670777962516) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3506491) (lf 7305703361494888349704) (lf 3506491) (lf 3506491))) (node (node (lf 102814874558611) (lf 126454307012636) (lf 7969903263730184568880) (lf 102814874558611)) (node (lf 106115691389089) (lf 1035927976967716918) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273498697) (lf 1130514567882424352) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309935) (lf 6125039685380314759180) (lf 3309935) (lf 3309935))) (node (node (lf 3422904355) (lf 981886979388424232) (lf 130856782774376) (lf 3422904355)) (node (lf 57730333745221) (lf 9150593976835685220424) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859763) (lf 134703463465030) (lf 1859763) (lf 1859763)) (node (lf 100059182333963) (lf 7231844334202947633172) (lf 100059182333963) (lf 100059182333963))))) (node (node (node (node (lf 1597573) (lf 11543863340) (lf 999917874464882708) (lf 1597573)) (node (lf 125355399856260) (lf 1117002666804314152) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 1008926169741606998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130791) (lf 1103490773510832196) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293082253) (lf 864793392365174842) (lf 7305676353091263610912) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 1026915280154820652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777753) (lf 1103466580496564236) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 6272586614173472079880) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670533) (lf 1026940568519524363) (lf 909828290939273254) (lf 117108525670533)) (node (lf 136352328261814) (lf 126459138850916) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 1103489670912180246) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 882780300735184904) (lf 3195211) (lf 3195211))) (node (node (lf 86322065875085) (lf 954848888681562140) (lf 111063023288394) (lf 86322065875085)) (node (lf 14161600707) (lf 9150566947541339553850) (lf 14161600707) (lf 14161600707)) (node (lf 13355929156955920744490) (lf 134701181108260) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3473789) (lf 828755799320117260) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630585349) (lf 12483354682) (lf 882806692101259286) (lf 4630585349)) (node (lf 26940786663461) (lf 1035951066443415592) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695947) (lf 1117012562409242714) (lf 1695947) (lf 1695947)) (node (lf 25502318700) (lf 138003609108554) (lf 25502318700) (lf 25502318700))) (node (node (lf 1187979) (lf 102263910383674) (lf 122056528953376) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 105565599039546) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564368585) (lf 1103490769752735756) (lf 14564368585) (lf 14564368585)) (node (lf 3195173) (lf 6272631650169745866760) (lf 3195173) (lf 3195173))) (node (node (lf 14563942551) (lf 1035953267949748324) (lf 909818391173873702) (lf 14563942551)) (node (lf 12953559227) (lf 7822284278442500816950) (lf 12953559227) (lf 12953559227)) (node (lf 125909316706469) (lf 134702523695130) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473755) (lf 6051198665889813790732) (lf 3473755) (lf 3473755))) (node (node (lf 2214846491) (lf 900814488306286632) (lf 999917877283455038) (lf 2214846491)) (node (lf 125907571875973) (lf 9150539929242110165056) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911055) (lf 1103512761730449446) (lf 16040911055) (lf 16040911055)) (node (lf 10470088732) (lf 7305766414088694906892) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 13221798021) (lf 15033491552) (lf 7010483408616565243930) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 125355869110316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843345) (lf 1130485978969063432) (lf 1843345) (lf 1843345)) (node (lf 3187075) (lf 5682227753418909384712) (lf 3187075) (lf 3187075))) (node (node (lf 1187981) (lf 981894675969933323) (lf 7010555471708161441828) (lf 1187981)) (node (lf 1499191) (lf 12885770304) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 1130491477332590612) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522861) (lf 999890385868472328) (lf 3522861) (lf 3522861))) (node (node (lf 972878685320429716) (lf 1116978477548240924) (lf 882798992432857130) (lf 972878685320429716)) (node (lf 12886466746) (lf 9150539923744552026166) (lf 12886466746) (lf 12886466746)) (node (lf 131407143526599) (lf 1130493677161185312) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408231) (lf 6051225687487578062860) (lf 3408231) (lf 3408231))) (node (node (lf 15100813469) (lf 868392) (lf 999917877820325958) (lf 15100813469)) (node (lf 927851487757353094) (lf 954873079279550536) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056437) (lf 138001058758704) (lf 2056437) (lf 2056437)) (node (lf 1035913685531148316) (lf 6272586620770541846548) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 9740205152083120300038) (lf 864791193073483830) (lf 101165405372442) (lf 9740205152083120300038)) (node (lf 11068532859376786292772) (lf 900814489246040108) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308434414017740820) (lf 1103489669972656136) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178765) (lf 6493920521460625080328) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 1035944471588290644) (lf 972867686445547556) (lf 12013723795)) (node (lf 105015642841255) (lf 136353669906516) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269373646) (lf 1130534358286712852) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309887) (lf 855785093397463048) (lf 3309887) (lf 3309887))) (node (node (lf 837755303000948874) (lf 7084369465202851627036) (lf 891817192172601406) (lf 837755303000948874)) (node (lf 106115557105825) (lf 8043645209526441345082) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273269289) (lf 134700912672800) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424627) (lf 7231844329804901122060) (lf 3424627) (lf 3424627))) (node (node (lf 12013838499) (lf 1116994970222805032) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535098123534404) (lf 9150620998433449492552) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 958565) (lf 16443490488) (lf 958565) (lf 958565)) (node (lf 109960223064104) (lf 999889287162134548) (lf 109960223064104) (lf 109960223064104)))))))
set_option maxRecDepth 524288 in
private def p35005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c15692f306c60d7c16f837504521b1c3c192cf0d1a032421b80bca5e71b9c97492c31bda0a1c4e185ef0be6083496e8d83011e4b940698c99009a4bca333c6670d3e0492979c06b0c7a17cc2f885ef0bce0d8c1af80c906ea10fc220922306220e9c0979240a587270c6d18dc103da4ba404786e704e21914320863d05720a6c137802f2546356c04492f32586035c6c187e91c114bce31e92e9011e09bc01292e525db10dc06452c3854e019c31e80bd25661a341b2866306ba1b1c16f8228a533023c0524a8195021b0a4e1d2e90dce0a3c6f692f319324b0c4e18245253237024e1d2e925da360c97a8d5b25860b7c9798c9900c61b9c1478ded0516377415292f70cbe1a6436192b91b820c1469589c325f3071409252f7a5d21b9c1478ded25e6326406a828b1bba0a94138863d0dc20afc1b2835ea5eb066c96952c3a5da360c31e92c306b94bce9768d8302a63822978c2bf249608a2977c7930d854bb60e592e90dce0a3c322863d06c60d7c18b838aa57f18f495f835ea5d71e5435252e98c7a0d7c37392bf25cf1914320863d053e0a8c970c09325c14b9637386450c8218f405f835f058e037c14f92e385464b860fe826e8e231e4c38852df8f2a1a2a96ec63d25b70de41af46e78dce382296cc6450c8618f4047809103721f8c12d87c8a5af18f41af80c906ca10dc96ac1d3017a4a5435b52d38c7a18ec968c09103054b3e2f985e700da01bc18886ec8dcf18f43f486e71bda4b361ba835e8fd318f41bb835e8dcf4aa46ee87e904e6368c13a8cd3011e0a9431e863b1b064af49678c990dce0624376818305be0bd41798d5b1a56370407981f125991b9e152863d06c60d7c17983650dce3702967c057011e191432180d90436028c0a6802f254606da373c24501ae4af40e986bd0cce1b9c16252cd80ce091409282290d931a7c3ba86c8a597049403b92c98d322a063c986728d2b1e5434a47e98cde38241ba8ded0fd22a0431e821d1b4608fc6e092c785e60d8a961c3771c114afe1ba8e08a55318f44e4c09304d5270e07680f3255126ee33486ca8fd318f43f4835e8fd71ea43b5c79b0ed51fa67048365139218f44dd87ed2586377412e87e90fd618ec4e192bf06ee0dd46c18ded01ae4acc21b841d084e3912962c6cb017a19a434852b58c7a18ec95a52c38c7a09aa95fd2bd1b064afc6ad81c51a564b04704421d843a007411152c18c7a0bd41bb835ca57f4af46c180b5015e18f431d80910306061c0cc8189033603b467f8cd30082027434186630d2e043a95ec63d0c7606fc0e08d5b1a564aee04892b4a57307c411452b78a06395a95ac0fd030d4ace15f9297817a1b8494ac7930d112a0654086ec9c9f01bc0fd823495230e2c1af4a87a40618a2540ca870c8218ec2f785df0a8a150c548840b08462a0494a8a849523017c9598e5b0bde179c1fa8e37244e4a642b54a878c8217bc2f385df1c9e2a4494b85450a8618cc72d805f150e0ff4959d22319314ac6038839507c54abe00f92ad8066086a955c05324454aa69518d5aa54f184c952c6590ce31e9433887978f2e18fa94bc6410c7617bc2f385df0a8618cc1db8aa7153620dc214929495234a5c54852a38c7a4a8631d929f8122061a548d2991c9e17bc2f38d2b1cb615ac31d8a91092e4a7672b8e37253711342814a91952215f44e052078c16481a94cc2f31c114a5e17a8e08a52b106c72246ed8c7a0d8a337c63d06bd081e33786ec840b081410385faa527180c18e8634a5231304301831d0c6d4a3e30184bd0c654a36305865aa51703a40f452898c424a1e301831b0c694a1630c83d309354a0e301831b0c6d49de31f850b24ee1e62940c6210c060c6431b466d8e9a19b4385836aa4ff48ec01a527d8c2e196a93dc4c70cd549e6283872724ef1e6c3a452758a12072c939c11b036d49c62fe862ca4df129c1e991e28eff1dfc2ed47298f161ca2936c7410e9e1bda935c7250e731e9c39c466b8c0618ca174c66b0dd60ba2934c49b0e4a1cbe3d3872ea4cf18f419b833905b609a2932c2cd0191498e1a38652a4c3141c92fc7890f161d2a92ec6050a861934246525b8c2e0d4c17352598c02128c232847aa4af006c01883c4a4ab07fc0fe9248a4a74924928c09303fa09a2927c095088e0e74215524d8582492e36187930dc10cee31e83410675492631e833aa48f0d14329524580e20f7a921c7750d3d490606280c7006948fe2ff853d247b18fc3aa878b0f3948ee0ff82010bf548e6038844707bd48de03886330c3e0f9a91ac451019148ce07d84749fb3407c7ec8497203548c60188120a45f03040f446398c0618e2916c06b01c6020a915c5190ca548a62878652884702541cb8422a44f1104912c07108020e541f0522380d603942068082a443145422184fea43f01ac220840907c1108e21f8422a43b110420483dea43718fc1b487990f361c1290cc3490ca5485e20d85a7099e485631f873924271e9c3cb52118bfa18ac29c920f8f0e1d4e3cd8752a41b09fc905c63f0dba1de43cf52098836135211ec5670479116e229845b0191481e31592058cb2480e3c292018f4e1e928ffc5eb0bc60c6c2628636a3fb04140c051fb8bfa184431651f988da11bc01a423d840608f25e1c469099d2ebe5e184a909562eba5e1cbad09662f0a314c5fd0c51) (ReplayFast.packedGroup 6 0x4f5469e86450c8604240db8d41276a0c5c4bc8cdf267634cc06e82df05e60bd469b8d03059e019c0f6935f04e20a1c34f8d3b26061dd415693d78dae09829eac6450c8604240db89791a5e19143218109036e4ed46a0831719be023c9ea8adf06ce351417a815d009a036405253d58212337c69780d7276a350416f89df028a0564681936918c601949af824b048a1a646998d370f26015c17981fb0dc2351410d82a906ce09c4161533b811e0374147933aa7a74b7469e53d183ba06da9e7d3af0e0d4f3669b82451a794f2e28284fca79318ac9e3c63f0f0e1e6c3cc53c58ef21b3a9e1c01b009a4f060de8184a77b1dd434753b595764ef41aa93b4a77f19140a3814d0709497e92f8508a76b4ed49dec63d15994e169c28784a76b4ed455d53bb8c1618aa9dcc0910c7618f40c381830c8a190c017801b01ee086c14781bc9b6336c46d353b78f521cee3cd873aa76b49f43d4879b0de24e1a9d9d3170da94ec62db85c6a75f1e2c3c453ad8d2202f29d5cd451bbe34729d4d2dd25cd4e9e2218502a74b34649d1cddf1a814e6e399874f0f5d1c9e3cd872696970d9431e8b4b27354e8631e8a7506a229ea9cfcd371a8a17cc2f3863d1a060c541718b4b16714e761ba8d4096970d541a88b4aa7370d4c59c5399a5720d4c16253978c2a196a9cace11087638729c9c0910c7a09b49c8c02f25454e3e1fd803f00f54e369af8d02a71709541c092f50cc632d413b8d8aa713024431d863d01ee067c0c2538785a60d5419453858f4e1e9494653839a7616546a6538182da35529bfc63d06be4db432282b9071638049bec63b24414dee22280c8a6f30a941538da4a6ef18f417a8362a6eb092c6c3537381ee4a8a9b8c1fb04354dbe1288d5899bf337c9b78c9d031632829b7c191031a336a66fccdf1a5e063c653536d8c7a0d8c18b835ea6d735dc0e08d22a6d34d2c68181bf1a0d4d9e6b381bf038234ec6ef8d12a49b15cc927924ca6bf049407980ef19b54d6e13092df817a4b7c3694cab8f261b42331d35b195632ca32fc067055602f434686630d8e1a2432f86e10c7a4d7c95c536583e2155c11853638f061b1a9b0c1251a254d7611f824518d54d6e13c82751b114d5635d86778f0619da9a3c63b1912493c64252c180ce09149a34db18dce0aac548863d1b624d6c9b093551bbe0bd49608d3706ba358c1b281bf028204dc6378ce700c6062c96a535595224d849ad863b1a1e4d540e0935d1ac54d8631e80850112022c69b931b1b494d6e06b935b1ac54d565488d0f26aa01943738db1055618f405e86890d1a197c33186b70d3a4d846b1837706ba0b7c0925361a6aa019431e863b024a0b7c1ae836503b2141427e8db8a6bf0b7c1ae8365058936c631d843b087a36cc9278db0a6bb48846dc412d80ca02f498a812ca6b703540a98c6ea6ab03b40799354a6b318ec2818db88ddf1e9c37753578a9e155c7195355a54634da9a9c63b26a30254213534f81ae0354633534d811e029a9a5c1c1038a34ba9a4c6410b8d32ae1398caaa68f00ec03b53458c7a17cc2f387e906220d8a9a1cdb30aae38aa340c7950d014a5e94b82c0a427176c31f92130ef54d06338865aa67f17f4338928ca67b037c99dc05701454ce69988dd4a66f022c03381f126420984362c6c5266b1e543695313a6261b1a999c06726414cc6226931ca49b36cc644932101aa4932997c135036d4cb63228643009a013c0dd531f887e4c7a982c43b087a38aa334c6c30d96197c33486730e324c12995c68d01794ca605e86890d1a197c33186730e2a4c16982807aa64f1e0c38a53258d961d1438c532383d609ba990c1f104554c7e047863b084d4c7631d8502a6374a8c98cc02f04dd4bce97a8d68a58f18ec21d843d256b37949278de29bbf024495a4dc7a49e38ba548d2f325ce4aa49638dc7258e191431e8ddf15214c2e07986669bbf377c37392f3258e4b9c31e835f06c60c149858cb8a62301dc0018124a61734640379311038a0194068827506ca0ac4045931901d2032421b930aa633025441a85951bf54c466a081dd25a5377e9638ddea5fb025421f80c8a58f18f496352f380de4bcc0fd92fd2621199e33380bca62f1e0c34e53158d3a4c4e3c1868c8ccf199c347530da61a31e2988d2e925e607ec047806f019208dc987c5ef0bce11042b4530d84a23812985c0bd0d220b0c374c6690dd14c260e28d26a60b001c1eb53038112022c69d52f3811e270c03786e70c8a190431e829b06be0d8c1b282f3060a4ba41c580c925ea4bcc9828dc71a32377c6a082b1038a4c0a983c5b914c14c0e0448437011e019495980d5260631e2982cddf1b1e09cc6e352f78f261a62979c63d06c60bcc97b804d25e54c0e02680a6a603019401e80d3252b01dc05e92950ce54bfe03792fd85e608d297dc7750d514bde3228641011e270c14d863d06be0d8c17992e90716077405152f39b1e4bc66ef824b18f14ba6322863d01b62a42972c01d257f023c06f80a6938718f497246e78c8a190431e86e725d2023c4e192bd257e0a6c972c20304dd4b0e31e837505e60d7295ec9c31b46370495e82431cb54af64e18da31b8207b403386e704e218f496180af016e4af46c192dd1bda0d8c1af82df06ca4bc2961c9c31b4637040f6806725d2023c97286e70c7a4b0c6f682871bba)) (q (ReplayFast.packedGroup 6 0x50666f28dd1069a1914320863d01d2037c6bb8387282f331414f8a6f84ea29ba9bbc6450c8218f4049826b04de03240fe941682df05ac0b793771a4e18f4a0c8e1706c60d7c16f836519b635f43f48e00a83318f419294191baa0094010826ea83b009c064537780da506470b93771c01506632286410c7a0c946ea809304d609bc0fe84452831506e9a88e10a83303242e1941781be0a8aa0ac63d012609bc019863b089610aaa09c4450bde179c04989c3282315bc2e0540f812a112c213540d8d1a19dc03d540b99723752a04d3c50b86378aa03c51b08c150162038460a7f30c942ca84cd04c6099462a865527f1500e695843b1a4550069dd8dc9056238729ffc18327fb4e0c6ad441f8b2a107a9ddc2af27754fee16f8234a5874b0c70053f983f207dc2d79212a65309441fa806326514c169828e37087239129fbc689017929be1b3832514dd4fd69ea82a91b914fce9f982b5056e36b29f9cdc1056638729f8c43b087a371e6e38e3ea58b4b1411553ef8b2a3722925d24b05894fb616492a88efb1e6c3be85da93c70d444f153eb8f061a743314b2f86a62cba9d9c35327652d0e31d863d16860d545bf53e9848a37ae1248deaa7cf018c120803d00ed4f961648386a7c70c941ab53e18cee1b929efc50508c14f6e0698245054e4b2a6d1cddd0de2368a9eac2af054a37829e2c5670b814e262ca8e3e99cf00e401d8caf2712339a9dec063007e0fec03c53bb856e37729dcc36705894c461228de8a597018c98887450d9608a4007800525954c46031867b0d424c42989d313045d4ece31d863d06a22cc299dc2491c354c3e13882ce8d4f4c5c3534b4b96962e1a36cc7450db1362e31e8d8b25c2370a378c1fd0de14bfe0fe829e8e371c0438d52f1811e18f4143826a9b7b015c1458d8183fa086a6afc68b017932e604989c28f4b4f3c1b747898312063499d8cb88de318f4049828504d91b3e0fd92fe8d33018c066809d00f219dc341466381e60492316c32504bd0aee23484d084a7039c9518023005e377c04885f30bce4b746af8314844b022c12f418380e6277c9da86d10cc61a649c8930f279a0c5c15d82252772060c1248da6844b277c9da86f10da2198c34c9391261e4f5403993cd062e0aec978821f0bbe19042f785430c1617f46ef8091044a01bc12985870d9e18b424f815d01ee00d41db8aee8d9f1e243c5870715be0da431e83511599094e6858253278a1e3215dc251048a36f46c082f31c360d9c56f41838da24ed49c880730cc64c3c9e68ddf0be6179c0c1936d0629060e331869913be4ed436886f127224c3c32280910c7618f40c18643254603dc0de828b01da01cc9e6831727aa342c56f878d0ef21b3c1388ddf05be018c11282f304a60aec3d28d071ace35c404581c906a204949d982628f4b342c3c287a70f4a0d9c94653a1a77a02f2987cddf012219142f985e70c824a8c97a802327520c544e1829f01ce357e0648ce3046d342e2fe93ba99c716fc98746998cc61b44048869925464bd401793d88d331bc462886d11bbe342c3318091276a0b7c4ef806300e619142f985e70c824f549e68d5f0c16034c0e0936d062a08944e182a105364e2415c815d19c6127c01d80ef0c5a04943c686990ef21e4c367867304a6161c03c46638de21b449da89df00e64f6c33193cd062e4db46c893a127be362c15e8adea7bf024432286430c7618f416780dd03064f7695180f70379198e36886f127b64e4c04889df276a18ec31e818325ea363c0ee81db27ba36449d08663059e362a9eed2dd05e6362c1228d86a7b71b44978939104354e2e15e836ea5e3024431d863d0036061a378c6f10bfa277c127824b0da24ed4039863d27761e243c5870725e24f3418b8acd15be0d441b452f193be093c37885fd27761e243c587070496083c3688ddf01224ed403981cb25e24a8c97a802f27b24e4c9ed836f15be4e2c1c08dc2a7b71b44048820f25ea4a8c01793d914c51bc64ef824b0da2377c9da807327aa072c37892f0a7b31914320863d04de0a82378d3b50c7a2ca4566831915be0dbc1a887050e1a1e6c38786f10f620ca49ebc5d30cb54bc62f985e7061e4b7497853d58da24ed403993cd06362ca29e6cddf26e6056a9b7c7a926bf1e6c3784cdb80c6034c0e081d3024a4c5c35d46d78eea1b5a368d35f19b61b449e68c628da3277c368936f1a794f360a68d408da34d7c66d86d100d6013c07180831aaa4e7e31d845389fa114c28146d198c61b449af8cdb02a23502368cd5127aa1b421efc07108820e541ef46d18da23562343c6d90e8a1a1a9a5c0dd051e0b3a368c06326be336c9da82df13be093c1248d411a6634dc02d81fb05f20bcc10d8d031a8a0524138828f050a4d2c6978ca11a764c0c0698039055e01e433987930d321b44092800f04c14d7e9da82df13be04246a08317273e04f40a981571a06318c6a8806500764f346a281c926be1a643c9867326de34f407382cf27aa01e40668ca1051e34cc1278d58a7ab0ff46ac53cd85e64b749e6539f9a824ed4697939f03864da417a8d44a73f4f5469e86450c8604240db8d41276a0c5c4bc8cdf267634cc06e808f05be4f646a2939f05f2340c4e182cf00ca4d7c69d930304e21a7c15781ef0eea4f5a9cfd3b51a820c5c4ef8d37273e09040a08c62a7b3) (q (ReplayFast.packedGroup 6 0x369c6f686450c7617bc2f386410c7a0f3c2ab857318762e6c51b82411b1609542ca825b1bca2a5c98f829ea647107c9a4841f088a4c746f452b58c764ad26d8c2451b61481e38d83d49c6f0624052471fa7e6504c95e4553a6f20ab46d3441f82d218ec15c855300de32e420f84370e3e502471b8e1d01d603242dd89289c6f05a4a1e8df9a6624fc238fc3cf281e170c982441f8aa6107c0e3936925ba4df43c4441f8aa632e403782b902d2059c32286430c7618f420f871f25ba0d7c1b1836505be0c146fc94090dce38dc075940f0192023c49481b90b2a1f5c6bb818d198938de6b38d1301d603cc0648cdb011e06346594df98112018c6d1865f056202f434687830d3a11046fc471f883e154c65c806f057205a438f940928863874075940f2646032238fc443088a50f42208e0c8cbf11142208e36883f154c65c863b083e1c7c2e185030cbd1c7e20f855319721114221865e883f154c65c808900c6107c2e19401240e02f220fc553197202240318445280202f434587950e3e11142a98cb90886107aa24c323288f164c2c79212a6474c8c7085443997205a431d8503287b18ec31e8e2f1baa395c9279442a40f1a2c3ca871f0aa632e431d8503083f05a40448e571baa1b0c20f8e3e9bf3198c690441f8726107a32fc65f1ba9368e6ea844d1b9d1e260e38e168aa7368c2a985c30dce10eca079305266238fa2a9c7891b464c742a94d8f8bfa481a3c4c7891b4618f41af83750aa64cc46fc427b84f637526b6c63d06be0dd496e8d6c8f13368c31e835f06ea4b743c481bf1ad91e26a1e8da30dce18f41af83751b56368c31e836305be0d7c1ba836525ba022403182b50aae02f4989868904821e4c6b68d8f0d6e1e240e95313a62602f2a22c1bf1af950f622885531b454fbe15692b89b47368c31d93a71c2d4c8e31d809327de24a2492ce1d1b5a18ec2f785e7079e155c2b98923124a03226d1c63b1b4610dc2819322a7e318ec21b935126094c8e31d85c327e2395a6d1d3f91b724c8c2e193f302d218ec31e943d249e368ca209443864a4e245ce544180e250e2a1fc0eb2875368e0e3808900c602f434587950da61a940b4863b0c7a368c075832503e222bc0b9825f0136062413880a919a550f60b4863b0bde179c31e85731c5e395c2ab892317360c94a1cd4391ba94c8e22293f32646110471753238bde179c1e785731b72071c0448063017a1a343c186c7018a05a431d863d1cae155c5cd832506aa37549918230a877024c06454398c7a024c135943785960322a1acda525e232baa19ccbb25e23722a18c031085150be72a85511b7150b631e835f0c761914910936d0715506605e9315024d05a60b4863b2832140a003c0bd0d121a343c987830ce61c5403c800707a950ae31d9429a44235c29b4c1670c7a06fc9b48d71060a0d8aa13c63b28470254215541da59e0322a0cc44302d1504e15582b51b4d35d69988d74a82301bc06453e98c7648846b44ca78c7648846b392f1194d31466ee92f119a5313e2f785e7282107de35286d303ed099619283cf08721fec98241f980c6152c9f492c483ef0c9415781c7011218f4266859504ca22fc13185af001e07bc0fc81f704e219540b881890136484c627933d18a1109e04a863b0892109a9fcc63b274d4e06031855704824b126d1c6890f2619cc6ee8093138637049f38da2a6230b8c96552c3a586504c6e752c3879e10e4a098dd0a5530aa41598da6917718ec365c4510a0505a636181688cbf395c32f82b1087a022403181f10aa6155c98892c48d8718ec0b7c095283105a60b78e570bde179c31e8e3f02d2032c06980d5019a35f46f48ccb25ba023c70b92f11baa165419288bb0192110471785691caa15345d346919b72395c2f785e70c7a38bc2b985558aae2e9a0b4c16f1cae38fc21d81691c2e09ec6ea85950aaa197e6dc92c3152115560b78e5704f6375404481670c7a154c6f482450cbe4e044fe45538c7a508c1af427b8112018c31e809313864aa46dc826f06c60d7c13882b503d607f416f83651b3a090411486cb0d861d143c986910dc202f415f81bf1bd24b746be416982de395c21d808900c6071c15b80bd0d161e54369816919724fe46ea416982de395c21d8089038e018c15b80bd0d161e543698db902d237542ca832503e209920b4cdb902de395c21d8089038e018c15b80bd099a05a46f4824504f50b862c9921284f7024c15b80bd0d1a1e0c3638c550c7a4a5c138826d03d607f496282291b3a15542a982e104f6484a0b4c0930d161e5433086890f2619fc04480630c7a4bc4135826f199609c40f58039013a10640b48014a83310fc2134db19b6236aaa07c0950c7610fc075941d085538763738e1ca6a70c5409e830ca643034c06a94191aed05be31d940f02dd4c26225935282df111471f816f011218f42e18de926ee39541288dd526424c240df806d1afa03a43fe80c8a6430a9412880d50b82152c03194251c5e4f146dc81f126424b14363841d0f061b54132542581aa10e4994524b848a492c95c542386ea380265ac0d5019a32d2a06d40d0179508612292c4a83f49941ba92cea8334b746f247fb888a170c9bb863d1bca50647218251283e1fec064541f9bca1914320863d283d4dde31e809304de00949bb541f811e331414f8275104d) (ReplayFast.packedGroup 6 0x4fe46aa47e9888a1fa404892d30c7618f40c3802301ee32d606486450c8632d23f4c63b0a061fa265ac0e901be06f2653cdb31a4609149884ca1817618ec281816898a3034c06a92f319691b1e1c98439011a4aa403180bd0d121a2c34687930f2a1e0c33986610d8e31449ac863b0c7a02440c380f701da377c03181f1002a00ec6778cd7048a0b8c95c4c518c7618f4048818701ee370c67592c11b4930ee9ea93f51b85197e2288d5484f702ec0c1863b0c7a170c32f8d451c3a02440c3803104f616545cdce110856112470b427b8cbe09ea34fc63b0c7a02440c380ed1bbe02ec0c18063011a10ec2ca8da51a260b8c092869f0eea1a3c05e80d3019a359c97a8cb28cbf197c31d85030cbe16ec3f44b319baa4e2472b45bb8c8a190c31d863d0b7522ae05d93fe8cbf02ec0c188ab19722e6c598865e9737031c2e18cb9173618ec31e80c5030e00bc11b85ef0bce0f3c2b44bed9a26336c6b34b9b8176060c6ad940f270522ae05d8443018a060c31d863d1156197c54b8187005e09bc598cda30b2a503c2208e2a952f11046a548aba81e02ec0b485c327e603140c1863b0c7a2a5c6ef8187005e03b41378a3901a603346ea88ab0b2a35dc97a8cc4952f10dc06280bb030618f46ad8d371a9a4e0c04686f125e209bc6998ca103d603349c04a7185c6199a51cc4370176060c0318a39011602f434687830d3a29c42ca8db3115e348a538c0631a5622bc6e04a39886e031403182651b4a344c04682e3017a4c549b049f7839234ac69189238b2a344a457c2e3024922ae6c192f519a51fee6ee85571b491fa605d8d548d4b0acc6d245bb81224b4c0c3802301ee032406e80e70379107e388867284f702ec31d863d1a8a37240b9c09102e5099605d863b0c7a35346e88173a632061a0b4c1c91a4e377c6aa40bb8c7605a405d80cb01a603540b98265196a35a4047931f264209ec3738a91152e369c6f1844126ee370c2ca8deb147109ee22287e9283909960b980bb01a635b20b9c0bb01aa034c13280bb02e6034c12fd42b1c2d05ce0b480bb04f6503c12f80cb0c7618f41928b9d115e5044221938902d202ec0b980cb04f618f431d88af2822110c72b427b84be05a405d80cd02e618ec13d8cbb1c3a36b498f8e110b2a4cec51c44179b5a387431d85ef0bce15cc7068557187509ee12f825502d202ec0b980d30c7618f41928b9d04f60f3c92784170b2a50f49108d76882f18ec31e816904be0c940b98dc113ee05cc1248e5a84f718f431d816904be0c940b985ef0bce15cc5cd89f702e618ec0b4863d173a16e46e080bb01a6360c2f985e7044e3824598813d0629097e05d80d501a6097c132d3e91bd1097e05d80cd01a6329ca0580bb019a50d40698ca702e631440b4825f04ca510471742658c7617bc2f383cf0aae15cc491943884bf05a40b985ef0bce11042b98e2f0aae097c1fa8e5484bf18ec22a8bec82e702ec06a80cb02d218ec31e84450b8609ec65a8de1011e0c9445580c88177097c0b98437083e05a403986450c7618f41af836306ca0b7c13280bb00de0bcc1c580e9244203246f4930d101102ee05d942d1bd21a946dc42658da650b46ea425f82e6107c0b486450c7618f412f82650e3e105c1928b9d0b76395c91083871b060d9c5bf441782e6099431d9395249e4fc2132c25f02e610dc13293c52612105c70684391c21105e98481690c7618f419287fb082e2e72132c173086e18ec13284278a06385a132c2652646097c20f81690c8a18ec31e8325084e48841c38b7f06ce35d2213c63d0c7605a412f8325264636e412289f684cb4c8c12f8173086e18ec21c941b02e610e420f8169064a29c4213826494e30954322863b0c8218f471f931f053e332c13a8a7096874ecc5a1425f82e6107c0b4825f0e3e270c21e843b1bf22812660c3671685281631d8dc69387191431d8e1d1bba395c04989c3244237041c38d83048a0d9c502471fa58e37b2369c43726ed09ee9bb8dc282e7107c0b4932302e61b4c3738a910e3e09ec6d8806300e618ec2f785e70c7a27dc51c85b904b616549268a3684f7107c0b986d315221b9c99181690c7617bc2f3827b26ee36941228a390b7228dc99c857284f705cc36986e7088609ea369c1732646107c0b480730c8a18ec31e835f06c61114369806f05e60e2c986880901d20322369c173083e1b4ca168db88da74c8c12f82a502e618f41b182df06be0d94352c0632495097e20f844526ee07e698e8dd482e707e499e808900c64c8c20f817319724fd405e868b0f2a1b4c3528d8704be11142e093c50a9638349948e1a84bf01bc0b480890c7618f419288af02ea003c12f8275088a4c242e080c90ff6152c06f8ccf278a50946604d87997211142e093c50a96373c9948dd882e705cc0fcc41f269105ce99e9323083e02240318d8b26a64f5405e86890f2619cc0b98e0d1b5a09140f881f9244e382c9c78e1a82e7022403180bd0d161e5436986a5264605a431d863d064a22bc0ba8173001e062412f827104ea09cc6c38063017a1a343c186c70d121e4c370824527314d4e222841f26a64ddc6e45353a67a1114991841f02d2022403185f30bce0aa405e86890f261b849bb8da5048a0b149dc93b326a6359a99ec1c7037e50ac3c44d87995e4cf46c34d8b879e11146274a979522)))) (q (q (ReplayFast.packedGroup 6 0x9ec34f85f303c20c5431e83250aaa36cc6918e4526860b8c59b455584f6170c34f93f90aa91a464be8353131109ee2e1869f0be6179c0f083150c7637246e88da51a260b8c13d929b1ba9154e026808284f73774629863b0bde179c31e8dcf0ae61fec59b8b6716ee099619184cd0caa511a0fccdb905c6349a0f0c1f904f61a7c2a9813b03f209ec34f86910d4a4cc42a981e11c2e4cc41e7869f26061b1c5028325266218ec31e843b0b2a22e45ce81f71afa1e5434580bd019e332c20482648d8f4cc472b46a58aa604ec2f385ef0ae6154c07186450c8618f43528e111b5a383470e89250aae16545d3816b265e26ca352c63b138618ec28185548d3f4ff4368469184f607e422185bb888238fc70b85559cae0c942ca86908aa702ec2f785e70c7a31bc63e8c8919320c942ca8c91266215cc2aa8c84885702ec648427b888a313c99880bb1922095e0a08e0083f3095c0fc40a5a65e0292132c04d01c601b40414257888637520f0c1e1055e0ab46d641e18d4a37220c1c41b168502ee363827b26fe02ec13d8183152232ec048806f25a618f41af864506c60bcc1c581e1019211446f44183997609ec05d863d06c60c1416f835f06ca32e496e85bb04ae099422886e6817709ec31d863d017602543f48ddf030e00c4215844906be0d8c9a2836505be099205dc63b0c7a1fa40488187005e09bc3f4869f04f602ec0c1855326fe328212bc2570176060c9b3859526d5154e13d8ddf0c7618f41af8363268a0d9416f86cb04cb18ec31e8091030e03b496981891bbe349c66d8d7c84bb1144627425784f6095c12e855304ca4c24548426584f6095c12e85530c7a0d8c18282df06be0d9465c80950c764b7465392d3030e1c7c2dd818901da112c5f682b10dcd097651c940f18a1095e13d80bb030618ec31e8b9b19720d7c1b1836505be0c1412b932114720244969818718a2062407692dd0b862fb42ca86e684af09ec5cd863d06c60bcc1af8cb90c8a099412b92d304ba197e0ee838a84bb095c13d807325ba4f3212bc63d04f60d7c05d8183115634ec152825d04ae34f432f941f0592209a132c27b173618f41b182f306be01bc03186450c76329c04892d3030e03b438f838b03c2032421b8caf017a022c0468264995f09ec31e836305be018c34687830d3a049413d863d06c60bcc05d93a48e3f18ec31e8091030e03b401792d3031209ec1b1830505be0d7c1b28cb900de018c96e85bb17da030c21b808b25ae02f438f8d06994f09ec5cd863d06c60bcc05d8d40973709ec2f985e70aa628e46ef8c51166319bc3768375062128e606a80d304f602ec9e98d2e8aa709ec31d85f30bce18f451c835f06c60d9416f8b310122377c9698187268a0c440c4802f01da0dd4137855317d92cc631e827b06be02ec69b82a7273a34f251cca39086e18ec31e87e90122061c01192d326e632d251cc7e90c7618f4048818701da00bc96981891bbe09ec031835f06c64d14137836505be2fb404580bd0d121a343c987830d6e1a740e981251a0d1fa634f827b017650b46aa469f84f602ec2f985e70c7a0d7c1b1837527460c4213dc0bb0c7618f434f8d450122061c0188b9b01761a7c9d58d450c7618f4048818701da008c017827b18a2060c04687e91b5a32e46e48c3b0b2a387445789f7038250a470b49f780c61c7c05e48af886e10e49e28e0c8fd302ec34f93ab0fd2070412f47e984f61a7c6f080bb1a8a18ec31e8091030e03dc67a8c51258219cc3c98689054e023403180bd086e109a34fc69f0d8f18ec04a863d0d8e50c40c346c7817618ec21f85031aa91a7e05d81830fd21a7c65c88ab1bbe27dc3f4869f197222ac31d863d0122061c076802f04f631446ef93bb00c61b1c6918dd1011622bc05e84371387140c71f48af80de1c7e031868d0f061a749fd81248d8f1fa434f8cb9115618ec31e8091030e03dc076802f04f631446ef80bb030632849dd8063011a1b1c05e843708764ada363c0bb030632e403780630d1a1e0c34e86c70b2a4fec9b046c78d121e4c339806319fe00ec03b82511cb51a7e36387e904f602ec31d93f31662377c34f81c902d24a6c690469f84f61fa436393f3166231446ef869f194e4ad234fc7e927e609ec3638b310122377c628863b0c7a061c01780ed147202ec0c1869f04aa22bc38f843b083a270a457d39304e2023431d863d0122061c07692d3031231446ef8063017a1a2434687930f0619fc339869d115e333c673809d195e01dc1459374999f023466748af80c634544578da68d3f1a7c98e8e56966302ec6ad88ab1a7a35346a58d37011a10ec598933102d12cc606a8063017a1a243c986730dc2091406a80930c7a2cc4017826d19a709c41604b3180e2024c05d806327ce01dc6998037007e07f401a83951a911b1e3f486c719724fe405d8b310305248e4918d2a994337946e185951bd91b1e05d86c702d2110c65046c784f61fa49f98cbb0c7618f4048818701da00bc6ef8c511472140c3f493f304f632ec0488ddf18a218ec31e8187005e03b451c93590fd209ec9f98cbb19a631441e793050d8e37a49c98ccf84e2333a669c08d1c7d333e1228063252d1b1e65d80911bbe314431d863d030e00bc0768a39079e4c1403186c71baa395c6f2808b03e24d0ca104a398c7a09bc51c4cbb8176) (ReplayFast.packedGroup 6 0x31f465c8c3b03f222bc7068069072602f434687830e2a11142e0854b1c360f5c1f692ab1c15029e32280ad070e05b465c80bb014e32246bb86d11c7e013412b40a782da02b4322838703c207dc0eb832508a6099404781e1064a114c0728cb90c8a177c2f786412446150c053855383f6087a191c12f020d099665c855504af01bc19141d781ca19141c38cb9187601bc6e18ddd1ace0d9c0eb84090aa6359c62986450c8618ec31e81b904ca32ca0ebccb91b86359c1b38dd501ae10ec0e393030c76373c03480bd0d121e4c35b8257011e075c27e425780d2375432286430c7606e49e5825684c7030c28141f782da02b4322838703c2071c65c8c3b260601bc0fc844501ca17042a581f704c60c9419184538c7618f4027804d265a337c4c5841b13190c8e07286a484c7370c6b392c31b9e376406b8069072602f4344868d0f261e0c370871527720f5c12683e90caa36220fbc44501ca19141c38cb900de155404780c883c332e405d863b0c7a31cc63a832318cd02b60b68cb900de02ec2ef85ef0bce19042e180ad18fa38446e48e1d0b2a07dc70685691c3608dc2a6801d03f6488c6c885451c1614cc62440ad8b8605b465c806f0176177c2f785e70c8218f40568c891ba2391419281f71c5615a472182370a9a00740fd92231b2e15147108533174502b62e180ad02da01bc31d85ef0bce078407181f70ad208dc00e84530105097e2a68497146230b42c18c3283ef038c2048083003e48720f0ccb9280201bc05d85df0c7617bc320863d193231cc21d8595064a2e740fb87950ee6078464285bd192a152c11b922703f632042a18c6b0a662e920f0c43b017616f42a68c94815b385c71f878902da32e498185c3277610ac07181e1059e09c438f8e010dfa02b472b8dd50b2a0c9412f826305be0be436a93eb1a4d1c7e21d8e568dfb32e49dd8789260618f472b8dd50b2a0c9445c92df04c5078665c86450c860e1437e81b903c11bf6071806f0bde179c0268083062e10242b4823a83f3113c9e2416d82da07e4378cd410176054c631416d83f235340b68d45255234f469786fd1a8a34dc37884392662352a378c08d01ae070c03386f08dfb07e46aa46f1817a1a243c986e12772091c6ac41f983f205b49a488bb1c2d1b4e035865580a2020a0fcc63b03f2488432a425f8c7a0c9412f44cd899a484a345c44d0ae519560fc80bb0caa32420fcc63b03f24e9c71f41f982da1b4c9fc81f883af141406c804d1c6e075a0fcc16d03f21bf42158d7d1b7203640268645070e17cc2f38e570d16071c04480d700ce4aa421d80bd0d1a1e0c38a8645070e0d9c03586f1099a315421d80670bde179c31e85731c5e0e4c2ab83db170a2f5430a94488dfb19141c38643037235f431d863d06ce395c62a8ccb04cb06344c8898904ca264a369c63b274e37a2135c0930c8a190431e92e304d507e6320864502da07e4049863d04d609bc0fe82a30da6036c012937a8da705b40fc86410c8a024c31e826b04de07f4151802504e24aa40e3808901761b4c38f84510192036437e8c748e3f4aa40e380891bd21bf406c937a8dfb02ec6378c67269e4d74033836725651bc6204808283f307e431d86cb1c7d1b466e88de50c8a190431e941683f307e420e86c78c76488432ac1531c01107631d9221085507e60b686450c7618f41c381f91b4a369c6b18323864a0d9c5c3841b16fd07e6222863b0a0607e2053c29b014d095e0e380890c76370c6598d67031a03441b381d71326264435e841d274107e6033864502da0e1c95481c7011218f42158dd5064a37a41918d7d06ce035c5c3841d017a1a3c3ba86fd27c6095c0fc43238c8a0e1c2f985e7064619545a1468b99820c8c32ac1410629155632286410c7a0a7c6ea8de91afa29bc66543238c8a17cc2f3830d07062d0a13dcc7d02a637ca12fc595169507866ea83250c7a395c6be8ccb0b2a06344c6416d817618f40b6809304de00940f08c6301c6032412f83cf152d097e0f085c31ab634dc6a68d450be617bc2f385731a96155c13d83151a060b8c2aa41e18c7a05b4049826f004a16ec0b68255064650cc3788d91008636b403385c3272a384404493f30c7a024c13781eb1c1a0e4c0f08d1d01e6071400a86610f2a1a2c05e80cf04bd078605d81e118f90c8e31e816d012609bc01283230b7703ac22080c883c305b4049863d03c209ba191c63d02da024c1378025084e0c8a2c7c469242d155631d8b6708362dda191ce3f0b86179c13d85f3062a07e42f385ef0ae636e431d832316ce4d5c72b43238c7a133472b8c5526ae2ddc59b85930b1e0c8c32a921284f718f40b6809304de009413d842781d6105e22180c884f718f40b6809304de10ac0f0c02f004a17cc2f38141061a04c20b6c5ef0bce18f40f0827b0d3e071c3c48e111b5a372470e93310b2a15cc70684170aae05b45d3427b884e351413d8168884f1e2413dd33104b9078631d81e10b861a7c13d85550d8e109c22685ba8d8f18ec363929b1c7d1b1e1e785f30bce0c5436386d10e3d1fa61718dc08e3f0f3c363863b0a0607e2368c44d03f11b1e192863b0c7a2ce42ca929c8aab09ec2e1869f0bce02ec2f7863d0ae6155463e8e111b5a383470e806b01c6155c2ca8417174e05ac70b89b3265a1a969cf80828aab179c2e185ef0ae6)) (q (ReplayFast.packedGroup 6 0x28e04780a28153023c05445438c0a150a2a4c6050a91151e3028546892b181c24a44918c0e1242246c6070919124e3038492810701ac04146358c0618d231bc6030c6d0cf631e833c867318f419c43358c7a0cd234ec09123f90606048818082ff02440bf418581220612274c63b09d10f8e03883e287cb01c41f240a5882a0292349c0bb268d1a3e30f866a8d1b0e7491c468980a248b2331c0bb1919195605d8c888c6702ec64245df817632022aac0bb18e9114e05d8c72883b02ec63743e78176316a13dc0bb18f9097605d8c9484af1de436e425381aa4b020dac345053506ce0da86510365088e111818d03163d3a111cf83031e3fea0fcc1c700ce0b8c33141e180e20f9a0ebc6d70d51060e3a286fe82d3447c1719040814b029c2f985e7014a377c59840a5814a02f637680a6814b029c31e835f27da078431e80a70bce17cc0b4831106be4b741a680a5017a191432181b9026a337c16489650b5e4cfc4da8143250102962f385f30622029c071808f009a4b743228643014902f605385e725ba1914321863b0bde06e405e933104ba15cc373869f0b2a36946b38cb31b9e06342ab841b135502f60eb80a725ba18f41af80bd1afa191432181b91baa060c66540bd814e4b740fc80bd1acd07e605381e102d24b3c07192dd288a02346dc8dd51996019c156818d019e4b5a0f0c16903ed060e0c682c925b21ef20b4c0a70c7a4b3205ec5950b864af2053c0bd1bf6029c0b480bd02ce17cc2f38ddf061e4ed43228383030637ca021c08701a209e4021809c817b02f40a9841c817b02ec12981f918fa05340ac8e15014e059c9d58d7102d2378406b8e11011a02ec63e81e10382019465c8c3b00de0244322864325a606f406c8083244610241f482231c16383405e8391092e481c34941f984a601bc05380bb03f232240a680bb19120784322864325a606f406c8083273e38fa0fcc16904a632e461d80a704ae053405381690c8a32e461d825703c201bc048864325a606f406c8083044607e49cf8d7c844701bc97641f9814e4b4c0c48169197230ec12b81f903920194046822301ae0d9c96a422380de029c0f086450c864b4c0de80d9010605a49cf8de883f302340b48cb9187619141c380a71bbe341c68a836704f6088c21c940303f2348213dccb900d2235469081f91245095e6ef80bb18ea4d3c62f8c6703920d9c05d8ddf18be0194046863b25a606240e986bd0eea1a3c05e84370a063242129c0a702ce02ec12993ab18fa07840a6815925a6177c32185f1091e385467a8dad017631f403586450bde179c0de80d90106488c2048e0b1c3638342b784790aa2125c6044253814e377c2f985e7062a19140b483870176190c2ef85f104a632246d98de51aee348c0f0814d05c60d9c67c8159091e38ec59f847924463882129c0a702d2377c2f985e7062a19141c38b4302ce106c9da42239bbe341c68a81c301ae0d9c05e86890f261adc0e9818925a5061e077812482d305a403780a7012218ec31e8223030e00bc1298234844705a403780a71bbe17cc2f38223061e4e4411a422382d2095c07180a703c201bc0a681590106377c2ef85ef0bce19042e1922302da10242a185690446349c72b8e2f1caa36747248e270a9a125c2998c2c84cb00c41e5425782d201bc05380bb192205b6048842682d3029c048863b0c7a061c01781690c7a09ba0b4c0a702d2377c2f985e7062a02ec13d863b0c7a02440c3801b004600bc96980e725ea059c9da8ddf0bbe17bc2f3864102da07dc04181dd04ae099491092230812150c2b58dd5043e060c9ec8d971c8a33149a1827714d5099631d863d0122061c0118167276a032422881831c7d095e12b8d1883ef02ec63c416d8702054c5a180bb083632220b4c0a702d2384405d8c7d01221914321863b0c7a05b4978826f005e06140de814d1be505b60b38ddf0be6179c18a93b51b9216542e18e1c82d3029c6ef85f30bce0c540b68167276a024432286430c7618f40b492f104c905a60538ddf0be6179c18a85c327e619140b4838503ed083607b803483c3013c0f041f782ce07dc9da416982da038c2ef85f30bde179c320814d02b2114c10681e12446150c319831f06ca0b240b441e181221914321863b0c7a4f0a0b4c06b02ce4ed46ef80910c7617bc2f880832446102422c83a709fa00d40b480ed1baa15546d98d2305c607822aacdd5124616543f481e088a705b40a685df0bde190402892230a86088e04886450c8618ec31e821f044600bc14793c084cb09bc0178185037a4efc0a681f684af0b8c6d541e18bde179c2b781e1024a1a743c186fb06ae096c53589b914d250bc2bc8e3283ef060c6fd41e180ca019c687416d82ce4ed404880bb0c7a32242e18c990b2a4c6c63940a782da32e40538d4d0d3e07e46a58439072607843788cb92606351469781c303f2352c0348d3b055e34f406b80bd0d1a1e0c34e87150d121e4c35b83670c8a0e1c05d8c6300de17cc2f3825703f607dc11a8237061e152c0ec814307ae0f6c2538d5084af34f465c8d3b0c8a1904699829b04e626f41268d5883ef07e46a580690176318c03781fb046a05340a082df27190786053816d1972075e2e1869e814f029c363841d014d02b601983ca814f05b465c9303015a029c70893491bc235c406b81bf0176) (q (ReplayFast.packedGroup 6 0x17f46fdd3c723f5316e62d83d48df74edc26842eb8df619f2172c2e50ba60baa343c275013a1a1c1124df9838a03cc0b84df38e8a1b9a6f6c51508c137ae27781ba8207040c94f4de980ca5062353c1c502e21a9c0934de584ea07c41124de380be00d26f0c1ef04ee08926efc52d1bbb188c2fd4dd9887a15341eb4dcf818608dc00e80829b9303f40984dc786660d6a6e1c33304d937062cd8db9869a095419a45cf8b9e195a6d9c35905aa0cd26d8c35523f6480c32d4dada402195a6d3c4c50c71369629085388dff1bfc3a84d9788ca365a6d1d3970a1236763a287ae9b2f12849cb847d0e521eaa6c8c4c509e614726c5c4f10ca53626278848c9b0f03dc0bf4d838e7634626bec4f9084935de235848c9aeb1ad40cb4d718e9a1db26b6cd49090135a62d886529acf180c6b1c349079b16cc32943c38786007c1e64d5980be0f326aac3970789354633585e90a89352639686e69a8b13b4235848e9a8316946654d3d8e4e1d4c29b85d508f534ce23584929a5f0d44195459d8f2e1c042ce4d2b8e5211ea693c6dd0e6e167a691c5f50a8a150c02f8399078934861a683369a3b13bc68a4d198e92141a68ac17b09c5344e1dd925c9a1f1cb43c792709a0f1ca423e4d038c1649c267fc52b0a5200d267cc46b09c133d61a0865299df4f3c1b54ceb893e339e08d848e99bf12946624cdb8e6e1b7266bd3c70c51333e38f873e999702340458ca0998b4f1c9384cc18112021c65dc1cf032932d615d8cb38e7a32be9d79270994f110c22f80c89943148c2cf4c9988ce135264ac33306c532460338719264e26ec995800b0455323600d821a9373074c4dc809c9913016494c4c8580b6087a640cc85038a3202642d0830392071c8144a9781d22a5a640c1c7208d31f61288c7987260fd463ac3d7083e01ea639c0e9082d19fe0208065019e31bc0c392f70cfd31be0c8809c98d7181410f403f807e035412883fb00f5319e1548367275a060c1ab4c6389e606f262fc03f07de0f5c62dc41f00f1315607e817e98a702744dc81d498a307241718124989f05fc968810509c130ee02c934c9813110c280455f8abe158c2fd4bed84821b425eac2910ca52e9e27a865287430e841cf85fa974b06bc94c416982d246025d1c39b07890dfe1bf8652973b1d5439e84ce9737039c1bc82ce970f119c2674b7f83da4f9c540822896cf0dec3294b4b80aa4d325a1c35f06c20d0c5344b3980da0322598c5c50ca52a5e28a81e89523005c94c4a6f80aa4a62502c0dd00ae2812535c325038e05c2534c2d5249128e61a485b305412816147934c93ef03d409849c380be0f124dec06d26f526e634086b8936b0c1c18085fa935711341f246978d2e1a0a4c9d35503a926461ca898d889a49123ccc6770d2e4c5c3cc8078931700e403b49898dba1c7c219497d88824912118c6c9046125969218014852f11042304295852e0a543294925872a4912491c3950789235601983c69177180c32948b9a4aa086a457c025043522ae02b92988ff711040f047e9809a4a6214ec44f01910a6614e864f053106b602b80db052a06b405147bda47a14ea3d3c0db26991e8e02b87a181be4a623cfc09d0d0619dc03b479d872a0f223cdc05501551e6608884a3024d1e5631f870d06d51e4e0d681af0ca50e6e1cd83990bf51e2e03b8789a5921b1a360c2130d821b523c1c6710cad1e06373877f8e8a141a3bdc0e908c10c4e21787230dcd0c2e18585ed06251de699283d68eef01bc4fb477580ce4b123b9c06726251dbe02e92308ed30234a12466980d219a23b3c1c1260118b6045862c8ecb01a49b24699810e1a623b1c603246d061e0e081868b7701c42dd476183824f6a3aec2ad266d1d5e02d821a80f7018c03d407780c601da03ec06300f901e6031807880ff018c03f453b8bfe14ea0b8c08902e108a6033822884c3022c1304175811205d21ebc06907ad0276043809c87ab01a41ea43db80d20f6a1ecc06907b108b6033822c8463019c118422b80ce08aa117c067045d049e032812682530194094412b80ca04aa092c06502491206300848088ff180423f447d8c0211f2315c5fd0c5518be2fe862e88f7180423d453d8bfe14f229bc5ff0a6d14e62ff85388eab1e2c3bf474f8f161d82398c78b0e611bae3c586ea8e9b1e2c3aa46e18f361b8236dc79b0db51abe3cd86ae8d831e0c36046978f061a5a387c79327ed1c36387870c8df31c3c37c46df8e1e1b7a35ac70f0d691d163a7874c8e831d3c3a047338e9e1cca396c74f0e591c8e3a787228d671d3c35947378ef21dba390c7790ec51c7e3bc87208e3b1de438e47158ef21d5a332c7a70cc91c063d387688dff1e9c3ae46fd8e021d9a37dc7010e6d1bc63a287768ddb1d143b246bd8eea1af2330c7950cc11afe3ca86be8c7f1e8c31f46e78f4218fa370c7990c7d1b763cf863e8daf1e7431f45db8f02176a332c77b0bb5005633280148cc3198400a46d180ce4fba363c0f30d53019497c46a58c3e4a3a34fc071243902ae04780aa8a8b18142a2423d80de08f211ac06f0469109604a842488530254214423980de08e211bc06f046d08ee037823a84df024c1374269812609a2136c09304d90cde31e8336891f181c24744e38c76138a272c63b09c9139e31d84e689c318ec27043e180e20f82098c06d0261) (ReplayFast.packedGroup 6 0x17f40478085012602440b5863f0f2e1ad439c8c99013610647b18f59032e065412c810d021625940c34d07a20e22340b58937811e024404d8f66923b207c2fe893705a6247249bc81f0b5e48b499f491d86aa38fa3ebc8b10fae341a2edc5db122b1cb423d47d7916202540499107123a24dc12d841b22a91f5640f808f012224547b287d5068e250a3eac81f122a3d9488387d70bfa3df43cb87390fc61f547c1c41b17853df62d487e29ecb14143e18d07811e02441a381dd037206cc27781091a0d250e27a925c922b207c2fe8943122a47f44438797220e1ce4446816b0576222a48ac805103e18442fe808f012602442d786e70dc21d143c392710952245412d90751f3e06342854943903e17f440284af1eca3df430892710f0e1b842d485ad12853df625785fd23fa1b843c392710c1e222a7b2c4af0bfa3d947be80930bfa47f444c863f04b61b7c8ac857d112e16c42938545041e026c1404f7da3f61e1c7fa86e09ecb12bc2fe8f650dc21e1c8fd87f89ecb16a440b4e9f8bfa1e3c37391fb23f93a3e7f98fe1031a3d1a402c8051242207a733c63f0df24e1a717c08f0032024c015821f054135d67bc8f7d064a3d92490c345011e024c1649236900b20144214903811e024427a811b037522c61a3808f0122435a41ec8b1278e47ec25488a8901b16a445f48099fda063479f4805863a21dc926808f012602447fd883d120624843dd88051ef2481c883880902d6026c7b148058f7600ac11a838106ee054c74f816b101213b42759207100a20340ab8f8d095e3e0a490c02b04e2006410d8921005608d41388093218635d4869824721b535d6048809320d200ac11a83751c5e3e22490c02b046a09c404989211aea399c767824f2215399e047809304823e847478e6706ea38bc7738ead05c606343e34d7582a605347bc87c29243024c048906d048641ea481c83d249a0c7443b8ffb005608d4138825b12420dd47178902927f24fc4088575102924fe2be8583127d240e2fe88990fc6240c7b281090b5e026c6ba863e9ecb023c0488fd71ef9248641e865112423d6e1b18386920717f444c900f0c2213b427589031d7f16bc662492184e2023c00c802b06ee24841928f5b04363afa490c271003200ac7b2483da49a0c7443b883d12413a7e015823501260244813906d20e641dc74f82e31f2520f67fd883c9f43090411f8ee49f2709143fc4f8d811e024c806914d220a3e84773818f048a1eea7adc27704e63eb241ec377005608d43e1883d1f1a023c049809b1f263d6c1718fa09f1340c47c487c69f1b096c4384f659eca086c8354f65811e024413b82731ec93afe7c6827521bd248618e88771ff61f0c490837b063a21dc7fd8ebf1fbe40f69038ff1a20e217275fc271003200ac10d915a993f1fcc10888649243493418e88771ff63afc64f89210b463f7c84187c69fbf3de412d8363245a3df27bcc0931fbe3de40c6818f1fe13de67ef808f01263d0c0c58f789f13023c0498f89031a423264fc0950122194c2f1904109ce1f0c42e808f012205ac64f8cd9032234b275fc09506c6029a490d207220e053401582710eae08d4047809112421f1c3fc888d02d6026c9408f5e9243481c883814d005609c43ab8921207a3afa8adc08f012602440b5809b20d63d941398f629d7f025404980911d7e1eec404881702d6492a81ec921005609c43ab9207220e0dd404a809322b6096c81e9031042220228adc08f01221f8c40b900f013608447af4921805609c43ab814d240e441c08480950126456c1ba85b1124240f44a1515b870e0d34047809122b6096c3f18817201e026c83592819ec2090472f515b85a60c9c37b86b30b621f6c4908093012205ac0cb929b20d53afe049821120d6403c12d90d31d7e0914861500fa01e1f8a86bc4f303c606e27fdc347011e02440ee8ffb036606e4084811b09de341e2fe886110a621742d78d06a063435c81882e32185441e04a809109da4a0281ec25b0836456c81e82e3220d4a7620d859ea53709e4839506b811e024c0488f5f20d209d4835528188d6139a92ec1dd0371492e12d841b20f1409600c802b04353f5e92582e31fae40940c88f58a49b00a4098524b811e024482c8fdd03223d8291ccc6b054148de2d9829ea0b71b7438a85369fbf023c04980911ec6416c0c88fdea4631cdc2cd522d86aa2262911c355111931e621c8c78a43b0a8482fc0190056087a66dccdb0b35403e0b589289feb207c2d488709efb023c0488f699efa3da27c1c08f01260c947d2818f201d3df67c18ff5031e3df2174c2e90f553da67b4905ea427023c048905d1ece06447f052078052006409051fd8b522262841c355267d410601480190c0e0482481c903095e24da814c1dd07093fee047809109e63f8e0ef81b89f0b1d543d54d07895e119c68386d69a93352423d4f699fc606447b44f83831606347a44e5b831e3e1272bc203046d39261fd824f0a662862722ca25075e2842721c5a90b724a9a71fc5a904b61e5c37783269c77082410585fa9c6f07ec11b4e33a57e0d2494c4e2f81ce0e041674e2b8aae0f62713c2512249388606880d71cc13876199817e9c37184c32c4e1781ce032270ac44f07c9384614281fd04d93836907862a9c17148c29d4e09a8760324048924891c70ecc1d688e29c03))))) (q (q (q (ReplayFast.packedGroup 6 0x1c40358f311e0a3c941f58f1d1d0b3a1480cc027002e122c1e24e8582921472740cfe10cca01ac740851102a23c12741c0c700de01ac0139427014b029432a48f987a220aa471c8e3075e23e2740cfe10cca3a041f780710a223a0a740cfe10cca14447404e8382a24652740c3e9097639ec0a8918e9cf7009c00b83c489031e1c39384808ccb199403580711d06406c063901d07fa406473bc5110a0119961f480c7018239dc1fa83f32042408c288846083eb009c00b84bb078907ce0fa81f30cc939de0358e8700da39dc74090d7221639ec0ab8e85092e1454485510b80d63a1c03681cb220b05742888fe0a1bf1c5c99392432656002409350d78a0a3f82869c5270a8941a68348ee091af1f940e788d6a197148429b457185664c422b6c5710bd215b2861d0c307fa0fcc8cb50c3a3260fd48d14fe187d23f82831c07100de44741249196952303045484f6d9eda418c0c78f809edb06440c58f6ca14b4bdc092509b8c0a35a2849c60b0cad423601380170b620f1a74ec351251939e6063802708490dc61b883609cc3397c73d8e5d031a39e272fce5f1cc2063c74e4e5f8322062c72f46978d2e044263ac013000a31d2841c1cb02b541ee2d88542a0771194942502f868a0b241c54dad8c420c6431a4c5f8b6a194a488c46508f5223e24b902e91130e3c62f485f80e201bc0358ed9100f432c12591108c63217c31847f5847e090477c4631900e0c74318888900de450c036905110aa219c403831b111e1fd41718361237d223e12491f2911318c442a888900da01c4826806f2076219c82a855104921a3c4094889900e0c74037807110aa125c89c863110ce201c18d88890fea0b8c1b091b4911301bc038913904924792433c07100da01ac7988e99092e3c92403c63110be01b4038806f234246548219123092e19ac30f862112222224113880690bf031c280480380da01ac74c82e31e211d2e3a59147227215348a4474b8e9647942a791e68e9715442ab91f68c63127c038806f098e130483d86310636200c3a5888f10ce15c442f85b71216185c44a485f8c3a01c403785710b6e217c44ad0750cad223e038806f111e222444a86150ae2221628385b71b5a1d1a3a5c54b0e96089c442507b818e140483d849f0c6a182430f9083211a0f4c433508d898e212a841c0c70a0201bc48589110a0e1d1c90086570aae15348a3507b80e2465283bc65b20eb1dfc3d7507386a649f4836c36920d71c343d85069847e3bf2820c65309ea0f12818c2471d81409e75582471d5d404612482512125403e84d8eb9049242fa806c4ef0ca539fe8088e7f0492400a47fc2e30cfd236e122824121b91d2e037806b11b6239449888ff12222254232861d0a0e1d243a587270e6211ec24d83ed07de3b8246dc855201e238446d900d0a0d403e038806f0afe0f4c89d500d88ca1d2c398928510953fce2da8548910b220c44788891fe62212407c07100de3fea401c07100de202c40387ff1006119428387490e961c9c3989259250a0ec4409880f1ff7149c2b74ff388ca4a14283872f0e8d3f8606380c108c13f7e32592389faf0a9c3ba46698cd208aa7d6c2d51f430d0419b4f9f83da3e4e15a822a9f1b13d42464f89803e009c016803323f212427bed0a5048a427236cc0c30b811aae1cb94228d0f137494f4685840a08d20b8c32504ea1a140b88003001e1a1a342c6ab25f61b64342862d000a0272343c2a50d0d3d961d285fa9ec7137c9274f5d820204c27acc0d901053a7e0d08d869be7112c1d284249b671b7439b85989aab1cdc39f4d53867e36ca683c63d067e194a3fdc7fb08252d2e2918536928716643f58656926f193c32681b9169606da494c5270a8524763918758912315142a1805f1aa920f62d7809b0dba1c7c21a4835876e0efc01a426580360992413c5ad04220af4141480d86a60daa3f1c4bb1a891f5602c80aa8f933b4c88d83ef22391cce490810a84b3130431b410b8216096446185fd10fa209c406883d021621f40158235100a209c926808f11621f2404d8f5d1f2e0b8c1b18fb484b3042c40282590c6a031430f87c709fa22dc45f85c10b72469a20cc72f0939096626288050c71042e40287330faa042c12c84c50c6e20d4062861f106617041b185b906aa461a12cc8051162024c12c87e304b60d8c1aa915284b32014062809104b2132c0b5850320f9096640282591122096c04a8091083224a212cd22309d6025404882589123024c1b191528fab1f54085c10b10ed223613c8f9e9117025404884ef09c9221e30f86348fab1ccc40280c50faa13ec1b183552305208e01582348fab201431a87c7818a025404885eb0f6714042744733900a208c39988910f6622348838887111647f430086e70e5a023c04884a108ca1f5c0e5847d021206cc3e3818b24251ece04780910f661f1c1a389430fa91f5e6f985088fab221c2338601242e22623d9c16b0996208c8fe80c5012213ec44582bb0e82354c37347338216226c402873311621f1c0b5893710451cce40280950122223420cc4eb04b3139c2f5810d898a18da085c805249a025404885fd103e1f543eb891d23fa1f1c4488d07110e042c44684eb09ce222c23185eb0bea183c2528e9f0f2e1b8439992010f0e126c32b8629079e15342db8569112d042e44391fd0f66) (ReplayFast.packedGroup 6 0x60c1128683013a09c4457908f27ce07b433a86610d2a0eac08890af08ee0f12112c0711f02033403790990076094a0c1c0711f020334036902b01de01bc84c803b0182008c0c48f6d02fe0c843c690ab03920acc1718c5126221a841208183211e0d5c1b282cf04e20a14112909e8f1b008c0bf8321018201c41ba8e1d213e4c3c112c06f00e242640f882ad019a089436a82538cee01dc12490b8814702ec038806d07fe40ac077806f213240640118253054e19cc65592f718a242ac3c6818901463e047b68e1d02fe427c1908de4814702ec80c83ff00e21e340c4806f2132094c33d86e9054e091406a80c1002e334c051478d80e201b481580ef00de426412986750d2a00ec1f4811108ee39ec1d690ae8e3b0d443ee46b981760424036806b02b50ffe1ff81c100da01c482680bb00d6042488243ff87d2031c06083ff08c118a612090e087ff406405d8faf0d760ffc548867701a600ec038806b0c6601bc0368629207236bc0778799079a44da314c0d300e201ac319810900da4f9c314815d079b145c1e6462980e2005c0128c6b1b290ffe80c80bb01a600ec35d867700ee0424036806b0d72318c5bf815d093e12ec26287cd0fa21f9430785870c521e3438e83ad07fd1ae680c80bb01a600ec35d867700ee1ae4340807100d618cc327864b0ca23efc637827120c63f14457882b10be4f9c87048af802e22ba7e2c0c116ce0b3a7dfc07100de3e641248fc89f5f141480c80bb01a60304038802303aa07640c4819106ca2a447b6817f16fe0d041968fbf06ce0b3c7d74b7f8312008c03880bb20322a447b6818109d606441f48b7f211a3f141fd8fc896ff01c465f8b7e95230624548501d811607c43305019a03201ac0388c830c6602ec08483e9018e009c00b901d0a2e12ec1e283cd1e2e39bc212842d1e41412e2f5848ea03b4074035806d02b9407603580710a2a3c9280dc5c30ad94066038806b018e3c7e2808f249dfb18c449c4ef98b62238e1f488e29dd70b8c3b04993932601da75bc5b112512f560608b6717aa0b3a0fac3e903ea3f82753c023253e3a8e1a181809d0b183c9384e8181aa0914153870f1bd219cc001807696ff01ac319865290430fc41fb8f168f8b194c1be851c8ccb19948e483fd239919961fc83fb23c10dee1b88e2d07f2387a1b8c3ef07ea0fcc8e940bb87d219947f08e8106f61f141f783f31d460dc41f483ef07e63a8c5bf83f50176474c84686531d0a01bc012882121fe42f48a2803d0482034c03b867325de170c8fa85571f3d3a8e80c850f23a120660f8877486e319947f08e8106f61f141f988191d0a0fd4038806f00da430c85e914520a645ec06981c10ec20914153931105be0dc48e04e9f855a3782742c5150292468240cc3e907de0fcc40c8b7fa03a388a40cc3f307ea0fbc05d83e90ca642348e947c58cca3f84740837b103202ec1f4807100de01b428785150f8a464c8259137216a38b406981c123c20fec12491c9211a194c5bf9173054e1d8498882df06e246ca5bfc071004a208487b803d00e201bc89b824900ee19cc97785c323c6153c7cf48f9855a4cca410c28d0ead1f167f086651d020dec40c851500da01ac0b1837b07fa0fe47f086651d02206428a850f01760fa40608071004e005c85c91cd1c6223e48468653078a38cc08d8fc90f8a0dc48db47c580da01c482781c101a601bc89d82b305c64c443b087c5048245d404d90f9051a208247cc06d00e2413c069806f22760b7c3b0917505be01c4718806f227602ec0608317059e170c598828d23d243e415a883184822dfa415c2b9048a217a40cc3e900e2477c8ca83f91d0a472a3eed3851a150dee3328fe11d02406c036806b0a2a058c7f086651d02406c28a850f21ae0fa4038806f00d6009c011801706f620ac1f883f719063b6475a8f17079a0f141e3908d1cde48a440c85c30ada3ca42a7811b0fba026c0c688311d420d040bf4819a1ae01ac0388c832452145475a806f1db23be4123881900e201ac012875706820d2474f87b9031a3a8240cc5451aa22064293857b102520ae1bd83e90a1e435c038806b105623e488583cd1cde0fac73648f980d640741e68e74905701bc0358ee106f601c40358ea31e4e435c1f4901d211a48a4043851500da01ac0308e9b1d76125c0e080cf1056170c79b82b5087a155c47c482b80d601b474d84971dfa3a9c75b8eef04ea20aa75bc02504d13a9e03585151d7601b474d849706820d2474f8ea7031a1f42751c07100d639c679383eb1e3d23e66f490df00220f6a1bdc0c70a1e435c035802719160f34738837b1e3610942168f2a86f701ac86b850f07d2322c1e68e71004e005c1e38f3321ae143c8a4864f0a2a01ac75b806f1dba322c0388f230aa20dec923834106923a7c751818d0fba203c3478623063d0dee03590d70a1e452432785151d6e322c06088f906f60b3c77c48f980de01ac76e80711e46033c043806d1d2e070401282a7048e23e413a82691dd523e603088f9252d45260358c8b00e23c8c1f486531e6642341f68f1a879b030400b8e33079a4afa888c35b1e15442e038806b1916320c1f58c7e9faf08fc7eb4ef980e201ac77c50d7818e4c721bdc07100d6435c914837b1df33bf477b83f11df1435e0358e830aa9407601380170c0e18141e4501b87d2)) (q (ReplayFast.packedGroup 6 0x175469351738a4e45528adc1cf24ed455630f8568a2a72b441a98aac97af12a42598bd6a29b42342518b02a293119c64c926b08f5418e5f08c1b20c6303289bc05f043d442e00f821ea20b177432950f7a70a49c22d0c5250b72168286fc4e30bc618ec67a4cef99de47ea86bc2190a8d430e2fe860115fd342e37087871a152a1e2a88a86a16b0c5c185484b8146212a855c4ad095e2ff2853c7270ed611ec2ea859e881f057c207815aa1472be457e909f8bfe41320c9c1cf0325423e60384a717b5423625684a115c9419e101826e9a5734ac3b650638b7249ba826c5a52073148c693502b8c16331280ed3c70c5d406659185a5165140460e78ea69fc312bc2508b0a9fbf0c7c6fe4fd7895a12bc5784f7d8952331277cc1cf0fad264e069899282e30aa40b84db18c2e36c263ec43918f9314e0678c52844b035c1124eaf8c8e3f7a741d0111ef938ce06981d48703039c1c04ded8b4a37b25eac08f17a91996033901c86e30dc43324d9183be3642715c43d1c551a9e07986a698df0104637462d855e18b23b2c2b10ec91a6601c86989c1713bc77c4d5b89da3a0a6a6c5a51c15352e1a9927c9a77037c7194ba581b62e920c3c065030d34de06e92e89973022431d808d1a9a493c6a5808b1a7632e469b94151ab617bc2f38eae9f8b01ac31d80c70a0610aa7acc04d1eb13efe76b8f9326993ebe9a8842508d60e5c2494d15a6a2109401983a31a2a09b27c9c01d04d13dc62ab86689e33175426a4ef982f6139277ac64f0c9a3b960bd84e30bf2492276bc0c31d8309a401984249d6314946934eaf8aae15cc4344ead8236124a753c63f0d6a065274bc08d12262f0c4934e8382f62ef273dc6dd1cf31c7c2184e6d85aa0c32665c6150cad21be2d1808d0b6221bc4318ccb0ee21d04736885b1786215a736c64d0b4621bc2d8886319961dc4391808d010e10cc1d7884d076621441d4876d275e11ac246849f097a21d474288569b4b15e410885ad1b49316e017801b043d001e0038001001a316a1c0c38103d1397e2fb856e9cb7035433449f793ee059263ac0df015119a663a86689c43016c0904ded8766382a3c6c78d1cb6419a6f2c4f1091d358e31185270ad1334e924828524a51e7e01c879e8d0f04143434bd580d6036491a47e981b21fa25dec46b09c52dfe2fd839b0a5e00d2543c60b150e195a598c36306c229c619f9248900f080c134479f819a1e7a314c807048a18a227fc44909be13fa476c95112c208444ba480389e6358a184c56d0ad20c2409847d18fa22ef42528bce8fa312842548bbe8a6f16ac29b47cd8f6a23d425488ec8f6b12bc252890a8177155c7c940a38f6a02ec051806d0f9a0fcc1fa90528f9b01b40358e9707e23a6a3dac7b51fc108960c882248f6b02ec05187b507ea144403690548f7319cc03b47b580da01ac05d85111d310ffe233847a87a3195c901927083eb07b47eb40bb87fe07d405d43cd89be060205dce790175094e28b86528177028c1ff87d1079a1ee41298157017603bc037806b00c21ed43e6843907260f4476b8eb31dea3c2415381c101ae29c21e8c0ef00de01ac030804907a23aac7578eb1054e072462882e30cce1a6c7108661203a07b47568dbd1d510f4602480ef00de01ac03081c107a23bcc7688c5105c60acc34d86670cc2407406781ed1dca39a46de8ec087a3070407783e9018e0304037806b00c2035c4018ed506ce0aa41e893df03b1200e06b81c101de031c03082a70cce39dc40147cd80d63c641f68f2e8f6b094c1ff87d10176030400b87b51c66055c1f480c7018201ac230851109761f3478e48e38382035c6f447cd8c9e19440118017004a238c3e68ea7065a13840bf85f506922a4610d85468f9b04240358e5f03660eb43e647b584a60ffc3e883e9018e030423087b50a2e144425d8a910ca601ac77c8f1c952301ac30288e318fd26e6303860309911ed69b680a6879b031c0358027011a0f34a138654879b26e41f480c7018201ac23084bb079a1ed41d68c7e9373021c0358e6d07da39d2457c2df1b8d0f4635d86b7262e1c3c1e881268f731f441ff825301461ee405d485f819e26e2415c37506c11ee61f480c7018220ac03583e9115e17140ab885f1d06031c0608b310f72131423047b99d0601ac4578b671f8a01ac011827106920a441a0831f02fe0b7c72f867f0f721f942c38e74915f324c1f68c7e90bf01ac75983ed1d7520ae28b84608fa3028c1fa83ef07fe0fa406380c108c2009c00b851109760f148ea43ff81760424036806b07fe05723c6c19103163dc21ffcfe10a2a0ffc05183f507e647ca1ffc3ff0f1a028a383c7070f334ebc685478d892e215235cc5eb0cd50ffe05d810900da01ac0ae83e9018e03041ff84608c670dbc28687450e150ffe03585151e610eae331865286af07dc32942538d720fa406380c1280e094a149d1a7233a16548ab425380d602ec084806d02c1028e12980a307d2031c060940684a7028c80c83e9018e0304038825307fa37b48f24253818e03040388ded23bd089613c809c83070ec425191c882230fec70f40a3a03202ec03883ff214e028c851811103060a4c0608017253201c46b9806b0c660fa40638bd509e611820c1c0c1002e4d32088c07100da40ac077806f213200ec1f48061004e005c7c08087019a) (q (ReplayFast.packedGroup 6 0xc4e2d88312a5c748f45a546f18de21c6296fc2350ae54b362d592c787663522908c7a91cf53bd62d486e69cf716e430986569cf3119c6a44d3d8f0e0ecc69e4cbb842248424dbc5ab0dc125b60b38338813302640b746c18bba17842b443138d8210a204cc3130b6626dc04c85b10b46105473d896c994309546504099862616cc20a89b7013225e42d885b319751db6263863886330b546a983590c420c64403830c8747007411a409981320c4c2d989b7082a3b942d889750136168c20a8e790ed9026618985b3136e168c20a83a30c2e3bd49638a53013229944b0c61f2525026618985b3082a0c842d185b112c2026452f52c78c2e18047dfc35326813bd62d985b114be148c2d19307128526de32682091de91db630086dc874716c42d986470c7a105452f8a4f07660b543b68623136e112c6f98425074617ea4dbc62325863efa3b6c5b30b62297c29185a3260e29842cc876d0e9a14dc2bc89b6a45b16942d48a5e9f2748dc6094ea78bee494a5f1c4a509622f8a6a4c6011a91259e36b8d27275e09548fd8ea712cd3ac64038e6c923b0ae42e344c38866247429d436d898619aa189ceb11d4e0c4c4b6831315fa0db4548831306da3e4a826c05701553e4e20a8f929f7f4b342b44f938b4e39ee52b8af9013617fc73d43139d623a9c1b6831312c22a444bc841512ea3b961d985a70c021b9c36b904d0e461d3421982771bd93a9e27783431dc90c4e1b683131d4d26261d989889ecb0e8c7b24ea7882a2a4465d4de18dba1cdc2104db3869a4cfa68ac4a5095e309a189c36d06262a4695e86c18066007c54844218a4a16e42cc431386da169c20a84210b4e1804189443181d60b3a04cc601209a0ecc29186010dce1b5c6d987230e9a0ac42198ded0a6e026c04c81ef1bc2160c36044218c0210543738a5f0e46026c21842099d4e3e4c7df8807012a34541a1817b0372108492084e30376499c10485eb026605240ee831106c10c4e1d98312a3930cfc16a8359066d2a7e2d585af153d437e0f3851c9d83160c4db4eb186da10fc7604cbb8c0232ea753c02f04d132ee5318b210b5e0ecc04d898895230e941cb8a908b3b298c2d7809b1d4d0db61a0863d21be16741b688bb09b60ce492482d525be0d8238ac1cf0f290db638a8afd21be1c544b690df0e2a0d042ce92df2586105456990c30b4e18fc1b68af71d6217742f0860515f236cc2db85b90ad22bea1b6c70d039e0db416a880d155d1c5638a8cbb16363ac4302860116422ca48e485ab259e407265dc3410b3a32ec75886050c02105491685a720561294677c4b108b22b9265dc7150c022c7430585a7198a29a62528b028e2b437c2ce85050e2a32ec4bc90df06824b7c56f8b29039e12bc1a0860519de33d455d84db14d132ee1a0859d21be4b7c2828cbb258e25a296fc2c925b30a6c96bc7a3053d4b1e4bd84af0c1649c43c2920125ae259c1a992c6a5af0d0416a8335069a4b1e9cb896e9977167438a8cbb258e2b82962c5b915b932ee3008cbb0b4e18fc3cb836d24020b6c16a82dd258a2af459385b9245132ee25781cf0c02169c3eb436d8d6a1c340e7834106760cd40b3834d19760db404b82b9053d1c562ce841525ae2c6c1a08601162e169438a52d7a5ae2ca425786011a5734ac59052d78b3a10549638341245b180459190190e2b1b9c36e83b30e461c54219922d1a994b1e25785a7258d483e29b920f0c5d4b1e300902aa45b083c04b82a08b3b167413392c7245a0a142a292cd874a4af292fd25f24e14b1e96280312579473630591cca58b149c2a2854304320e5c92084249d6313ac67a459d8b3a095420a8eb0a57b10fc212522d8b8e428e21f85c09d63428c3008eb1076616ac1894eb18c020b2459093b12589310e2d38eb08fa348b4621459d84aa437c1a0863d082a428c2ce88bb09d61f426efc3b312211f4630087d116362c844bc8adf1612073c25085ab0fad1f46300904d15b62c5c58284a12599167620a825521464b0c95e87d109d633d42ee85e10c0216745908b09239211941d985ab1a91167630085a7209a16742db85b90ad22c7a695c60b0b563312614c63d05aa377a3e8c41504aa437c8518c2915b62b5456f83b3194211943e88d2a98534af49638c29259d4b562c189509853180461492cca59f2c842c189dea59b169c82689751df22c5a963d2bd0c0230a49638b210b564072963c5a720394b162d3859ca5870e742238424a58312a46094c29895e1294614904d184d4af6591909f1651437e277817b21bd4ae63028cf4a56f148c2d292b5a47a14e2954c5a5203936ce29185a51b654a9e84f8862a537161c2bd8a44a52f073c85d528582d62662940c60719eb18f467a526f8c2a4d02106c095091a123c1cb820ca4db35c46a6525d872e4972657c60b195d49ae1a288baa4bb1304246524b8bfa17fc59148e9814623a2462c0a3118933be1a98cee91cf028c47352478bfa21ca7bec60f1ef948e60728082a46f12a46034ca18b4a3282916c4a1186148a630b83530cb13c669368c988b9b1cb43ac44d59e32172c2e6859f1aaa135278cc7971a4e1ce478c5223a846484e1d283970a85481e10581fd0a8932ce30584af19662e1a3ccc7990f55480e25284b117d147f607e8180a3ab0d4c55d51cd895e33128e5c34d0cb147262528b08a30f) (ReplayFast.packedGroup 6 0x4cee1d081e0a56f17fc95b53218c0248f46f6525387662452902c54300be086a6b4d2bf18e606e2189c343062613bc31e93311ad1473690292709c1713bc0bd83771a0e24dc0618ed70a02382a65ac60f1969360e2638aee95330f4c8f048b98bfa40aa189c31316360c4c8e68b1311724cec1a1863115fa21c458492530942360a189c313161a0c4c54c933b15ea180458092fb89421e02189c3430b4e4d0c20d831309fa38f292cc44926a122e645c91cca29b12b492c48b9a6760d0c97d8ae915ee2c341d6914d1636106c45c9148a5f74e7c9d0937915fa106c99092faa7434db4577841b25e24c84576539f95ea2b9c1d684ad1602496693c9258a52717b49495379875a12b49bc48b982ce22e29cec73926d14e662638faea64316c430f8eb72642434a9cac05903754e4e1d68d48a71f20d42a1532180be348c990821aa71b15142a192ad80be4ab41e2535d86c20cda753c02f006611d245cd35d0b623a9c2a2805f117141ce15e9072a713030c2804d699ad24732933c36124cd35a62778d68a70b11242125383875a49628e6d33b21864db48e68b1526762bd49c18b00a39b4cec8e68aff2186119c90b8b28a39b4cec861938526da0d0c9a191cd15f94e1699d8af726da4e0c58152538b62494c75382db05ba20d26c1c1671b064da29c1c60f19bd4e062d890d2a6fb37ec5595379a4f20ffa9bbc5b10a91461e20d843304ee461c2674d0f9a1e0ffa9bad26124e14dce90a9368970f106c5c3536d8b4e16bc53147a7836e1e9c0dd536b803a00cc1e25253a6ba494c2a24ddd8c0a149c6ee4a998b4e2a629b4c46709a14d869b0857b0afa28429b0cbdd0b0e289a9aec5f70a56483a8f1c2bd06d1418e5fb8c47185631141e985b923c530562648c1520c630727ebc4651a912f66048802126a52f5e5ec8fd717ae4d72602d34706692f8e01280c897b32f645f1936097b3301460a84ab17b14d9e922856ca6cb0244015920ea6c32fdc2518c2aa6bb30342538be0a6b312a45725357962a12a45804d2b89ea127c6955355889214029a9c3370672024c9a353498122024c19c534785b60b7401a5345872e10929a1c41b04194c86302863d05b614ac2fd530b89ea4c8270dc0652615370629285b91b82386a99ec5a70b5e2a9a4b6c25512d94cee27a8d698686181431e8d68a67312a483a9092a66f13d408d84bf09292a662d78a98a667106c97853318b6222ea997c167066d4ca62f584830cd541b68368658a5f30d6497c4ea78a863a9c2a453258ade15ac991c44f248917561a69318841b1e5c39c86dd0e6e134c26781670baa17442cf934104aa083298cc62105aa0d0c98c5321898234aa98fc109039606da98ec6e10e0a0dba98cc335100e4c625bfc63d006a0b6c5bf4eb19aa60d64758531b822a046c0c05309893e12422cec59d02dd4a062d586e69a57046c24a459d813213b42ce846b2636138a2cec0991a56167492ec4c11f5f0c7431c459d8132181c276930f08d6138c0b38d5b032e497456f897916362c840e785ff0b3934ae04c84ed08d6138c0b38d5b032e181c20a8d2b1a0e168c2d985b112f2298c9258fae9a570264276846b09c6059c6ad819716522b7c4bc8b1b25022c842d585fd0dce34ac359849f2612064a987c5b319e949762d8930e97d312a42598be8832f05bc04c846b09da065c92e92bca6330c6c736531586a64e5a989c58f16154bd6311852f0bf54b5640383348ae717d42f58572a553483c2f692dea41f09a49244cc58bfa33120cbc19702dd3b062c08a008ae708cc2b94cd78bfa335a706c167041b0d3419c41978132181c20a846b09da356c2718167041a341c2d185b30b62065c925897b1f5e29920cbc09909da08343038d070b62356c2fe819712ea383422c89731d824b549544ec1895225ba706c9750bfa4c4497a896a832f083404c846b09da138c3038d070b6216cc2d18167082a065c9898ec12626026430384ed1a0e16cc2d8841508d6138c0b385a3032e148c907860b097e12341d48e0ca41f4c4452a849f241d4c4e20a809908d613b427181670c0e341c2d185fd1f5d4bd624f92f4832f17f498986dd0c7e1c7c35a8196a41f1604907531189da11ac2468d4520230e5c02e83c6841b0264276901104194c3e67a8a918b622a42940c5b1152216c498750118b622a442d89280841b02646ad931108d613b4271820d24964064532897b15c2059c98d8b1d01364042613c4ab184d48b610889d89f5f1b9c04d86b30e46065a4b3c43f1f5d083698880991ab648b498a89750132356c20a896712ee148c10649678bfa3782106c0991ab61efc2fe846b09da138c3038415087e1094019801f1852083424f8966a62b4c4404c846b09da138c91685fd02ce105498d86e70d661c8c98c9315039e064c084848f093e1f5a98ad31514a54c6e21f84250066009c00f84bb04194c6652e93158136065e21981970752042424953138136297a988c5b3261f02642769280a61b12fc247530982123512983c62316fd4c1602f805b0925348694681671a414c0e1a9921a8fd70af490d44218b7210843f58e1aa603180c31e82d50c4217ea97dca5715f616a497852f9862e39b297ac581255138362d28e0d16954bce2348c0ca41f0ebc90752f188421fac73d52ed8b5a1b8248acb4b122a1d62974c4651849)))) (q (q (ReplayFast.packedGroup 6 0x1d6e6118fd7181d1d36105817b06862a7c3a6875b0e562bca3adc5ff06861d423a6cb01153e3f5c57a420b841a0d0c907924914be082c8ff93008c5f1d6c14145cf8c2a185c5b14597a0d619621b6c61f06d9164e3d4865888fb4b1c60e43139fae3092170c46725e508361068313162e0c4c1068b21062611f42d382d10bf20b841068d1d0b2e13d467585fd161e2c14305927108d21e1c3c2873b0ed61df490085931785165e106831308fa17e468e82e10c5e2c3c1688af9160a119430585fd24e232cc3c387850ed61df490085938b2e164c2e746d78dc2484223ec2e1041a0c4c1a1847d0e521b5c2d48a8f152a182c2548d208daf11f439482e10bfa0834189834306324d0c610447d85c2083418983430c5e11f445c85a915162a3c54a84650c16295a23ec313041a0b84317834302f613bc19b834d08fa16a45458a8f1b2e4c7c6d1447d868605ec19b834d1a3a118c2778313041a0b8431785fd0dce4eac396847d021206dc0e587d68c5f345491b43198bfa3df2170c313041a0c64591420d8c5e2c6c3a685f9041a13d467586d716e90836106862f0e9a0b5452e8ab50c220b8236bc5a50c5e1d3416a8bc68c5f1d342fc862f09ea33ac36b85ff063232ec594462f8dae083431784af15f918be36b8afd041a298c2d68313259e34f431747a7a4ca0e2a36bcd2b0f4e2dd43a682d506861b5c52d8a5909523b9236bcd2b0f4e2dd43a682d5063232d436b8e6c9a572dd42d285ff0632353481547a78f4e1d325bac74d0bf20c645ba8d1d16291d4623486e724de1d041a6932f09a11d363a68b1b0e9a29743a8860b05c30b844ec449da73612722ecc5d909a134862348a57a4e21e1c3c2873b2402348426842e18a461694170474d8ea237b42548a59161237b452b91550daf148c2d285ff1a560ea477a86d70e461d043a691870a7545563a88ded063235326f6c7510bfe37b465dccbb14c543de30590f69bdb16946f687509dcb13d452c8a4f23f619743c781670e8a49d2736c5ff1cda163c5584e6d8b4a17fc6fd4e0b8b4a37b62ff902a995f4e5c65787aa9a9b12a47f08af294af1d442ff831914ae1ca46a6441988321e1252bc7510bfe0c6452b8d4d94b64d5c65dc5ad2055295e3a8834302f613bc19b834d1976296452b84a91b464c7c9d24cbb868605ec19b834d0b5a4cfa65ad357185d1d463a88b75863217fc9898b288ea30c643a8817b16291d461068319154e17fc1a183370e520d349378c248e5311ac68e465d895232d2266cd4d08361d4439c84d285c3160c65d420d86320c4c1a187291542306462685a90c0213342fc82d10bee0b6c16a8b750c2e1b843d48ded1872119c10682e10cb937b65ba8617189a0d0c0bd84ef09ce39ec32b8c4b0b6e4b0c95444cd8e520c641898c190c02313455085a906861b843d48ded1872083432e8593099a30c26f6c34302f60cdc1a693971861328640392f88e530c645948319154e1ca41a185ff26862c52394c7290f4f17e468e472982f60d0c907801d066e0d3418c8aa70bfe328436b872909de1e9c08483b32682174423f46db8db61c12553c5ad0b4a2a9a667d369276e49f2650c31915fd30be2d685ff26f92f4e2ba8583147d2f1e2ff8dfb15692dde5328b151c1a2ca22eac5cd1bd910be667842e8633175418c8313162d175618c85d516352d961a686fa961b0b5496a8e6c8bab175418c8b0d160617fc2c746fb8c2a11a437d865a94bf0d0c9ae496d86a62d922eacb77275d0c662ea831906260d0c4b693b914be2c842d4831d03ba2f1c1c28af9069a18049a04bc789ea2f1a5bbc603068605ec68e85eb0bf20cdc9248e0b0c6925b62ff85d50632180c1898343276a2f4c5bb84f51a0e168c9a0834d12d92dde2ff8343153e1b5c3948b77185e4e646504c2f8bfe4d0a5e9c5d506324ed42ff8603068605ec2778d1d1a0e17e42d18337069a4d025e3d2910bd64eca5bbcb0115ea2d6e2508dde92db0c7481445cf8b9e166a2ead3af0626175454f834309fa25b45878b5b1642106c0cb8e3c96b70d0c37093430f5230bc6a593bb272d25b65e98bc708364d0c71e92f126a2493c214844b074a45545e845d5862617542ff8a9f06863b949a186e10f52352c58485ff0f2e1ce437087a9068618549cb896d17860aec32b834d100e13340b385b72632147c290833716ee17b42b544cd8f2e1ce437087a90c2a4e5c15d8b5b09994c2e30f92869dcb17fc1a1934315bd2d6e1a6816705a20cda2eac313275e2b5c2ff8a9f0dc21ea46a585ff153e1b843d48b5b0baa300e27a930b26524eca5adcb0109424e8a2eacc030baa2d6a706c41b1dc925b615d8e0d272d17562ea93968cbb1804370865d0f52173a32ec6e10f2e1ea439c87010cba4da42cd834d12d94eee1a6931916e51e0e30a8782a773185430b8b60a76b185430b8ab0a767046c260848e94f316e453c53af89de05ec1a18d1d0bd617e49079249003a201c3d382090a024d74061831b269a0c4409981b8841313bc0bd820909c93476277817b1a3a4d5427353aba4de301a3adc6df0eb54e966cb8a58a4631b7429192308ab3089c2ac51499aaa166214ec071053932865778b1326f22bf2395c41b07660ffc8a4872b02ce1cdc6509248a7472c3c5808fd787663f5a397c72f0f2d4e86590939f876639e254fc5a7153d) (ReplayFast.packedGroup 6 0x3d64161837703ed0b0e33786050b620d1c27a8653014e17bc2a38059058640bc69b934c858719bc30285b1068e13d43298f590585015e33786050b620d1c02484f50ca6177c0f184530cca34dc02b46658cde18142d8834709ea194c2f785e70be20dd4367811b0b62124c1dc93250cab171c22b85c080af015c817934c8bbf19bc30285b1068e012427a86531eb207dc229837506ee49cc02b85b1230e086c2aac09f1a55114e30285b1068e13d4329863b02de029a024c66f068e16c4024937700b20f140198a73059209bc14d42c3814e0dd49bf8554809319bc1a38f590b62181402484f314ae0b0c2f7854287cf1654130404980ae19bc2d88049078a00cc10d809f059234aa161cd9114e5012633783471eb216c430280490362194c0fb815117ae198a024c66f068e3d6402481af22d20b241c3902f062e0d8a024cdbd00ae0d1c1b285b10c0a194c31d85df03ee114c1f38049239a086c13882c902de15540538655054a1b3c1bb8391083a06dc9a792a3058603b433286e2a39b0d1c9e89187805e4a828b8d427014d45a602b92be9d5b47e47564a3b857a28ea5afca8f06a62d7a6fdc1131bf54556675815d00da00d2472c5b911c944567819169048a4482846c63d0b6218141a18a57041941060ef851c8efb18543be502b8bfa16bc8154fd7861a051418a4ef5a17a3ccc8bd90530ec24512337cef500ae19bc95f4ee586a20daa704ca6523c6278253ad0bb237e0d9c8bc466f8b6218141a48ee514ea13cc52b863b085219ba53ac09f14ea16c470485489efb49042304f2387da3c8a77aca7526ed05e6277847302f23bd477dd38509cd0b8617092e89deb13bc5ba84e3084a05e49204ef188ca2c0a772c5b10a5229d42a1480f8bda203c9a34e81969e2d4c2578b589cdb272c4df4e0d8afa2a0a705c63d063e0b54264839b05fa0572704c28f1a55364604785b10c0a027c14782950b8e3f1491a842a9afb2f5c1e84cdf97c230046c88bee96f7188c53d85fa969b1184220856d1ac608d2595cb9916992a961a88b2a93c727c44f189e491b72dec76188db218d29fe567825b1651272e4e585870af6271a4e5caa50afe272a38ec71d07a129ee16b8d7c94f301bc53f466f8cde194a53accdf14e7016495f471d94f21c7453985b914e929e653c8a7a9bf70c7c675c12f02b92dee6758b7a99bf337c6f6c43f268936462d38e789afb0b6401a4d3d8886118266fccdf051e027c1a485b10c0a34f46954d69a2e23c4c12291309ab728d4509857b146135366a6911504a23b7a6a6c24704923bea4f8c35306aa27c23ffc0a30ffd34f652b866f8cde029a695c461088a171a5c4c60b23990f4630583d080cf019c7404b4d97120d545a64d218afa2392687c3c50a521512195c3510cb64dbc1954cdf80b2337a60fd2c515bd0ffe23d83ff08ca307a675c24b047e3b4a66fc3490b6218142a285ef0a52410265dcf0722da09148924cb583660574097929e9967423457984a715c530be27a91f9006a045c2474a8f951e2f3a611c57b13a1308694f81ba890349c42409360981f2b0c1d68ac097433c0c3cf8fb8965f0d445974b3ba4522cec32c4b7ba21a236c778400780d2001a59fcb7b06aa2cfa5ccc35316770d4459d4b95972e2e542518b9896d32e5c5cf8ba126f22e525afcb6916be2d649bc8b6e81f713cc45d40f981f203ec2fd45cf8c16173a605c4f5091e055c0de4bc783b6020a5e0c1db019129f653e910d04923bc20a5c1b9029606ea5dfd29f03652dde79986991fa12dd627784e090ff202c2be893090f301b48c29125208a0b8c43c835110fd2a56113925a951f2f245df9379176d2a2e1e9919495132b645688ad726f22b4a53fc06d06be0c2a53ec24704a23b4a52fc5fd19bd296e5558355157d29661a98cce94af13cc32947998f32424a515c4c902b91dae22c876a926f24dc25884a514fd24de54484ab14f91dae9018bdf0956302a3a8cbab09562ee2104c209041a13cc3a8876b0bf2339a3d3c17b09cd1dae104820d0ed61d440ef820d09e6147422b85028ed708341a1846b02f6483c019876a8efb184c619476b89e6356c6be84e68eb717ac6734751841a12ec104447d88ae117c704420b8a461662104c20908fa1dac105860b15fa2c4c1d98d0e88fb083427983430c7a11f42f2875b0ca511f60bd847c8e57119451542098e56082416a820b0ea2298a395c77d04120b54168820b0e56148c2ff83b30f4e296c52784670c22176a3d3ce0d185d1df610482d5041616942ff8dfb155d08263b58afd04122a7c9d08b128ed7382c10547518bfe16b46fd8aba8e9b119c2328bc08417083427983430c7a082c16885e505aa1d34329875115fe1d6c2ff8b29157a2c541d9852308ce185c2ed475b83c605ec22f89368ea31cac5bb8afe8e9b083426285ed0cd51cae16a85f9041a13cc1a1817b09ce02549334313898a1a3a105ca9f04160c4a23ec20d03c613cc1a1920f25ca06e2189c3430e9a082418982e10e5611f2104c343041a13cc0bd920f003a4924012936504111d362ff8343181a1d343a88c108e9b24141a19365041a13cc0bd920f24920074104cd690411082e106820b0e9a05ec9d38d908e9b08340f1834309e618f445d9365241e24dc01280c3063a1e9a105ca9f0bfe0d0c105817b0e9a1d6c9cf87511815)) (q (ReplayFast.packedGroup 6 0x23a41a485430bee14a47d28a9085c34ddc052c36f11d217241a485b10c0a495c1708219042e1a2471b82c3014a194c1b785c9069216c430282e11c6e1a24474821724ae086416180a514ae0f141ca83a9059613bc69e84c917ae2c7466f85c3182a47ac8a6866488f70c7c1ae847a85c317241a480490b6218141708cf50ef911ee5af876a85c313cc27785b10b9201241a482a104aa0ea41b78c110a8a14a417084c917ae0f8c23d87270b8634648314c11a186306c6088c1d0836310a5d0c65b0c2630f45ff937918890eae30284c917ae0eaa5cac189037606e46c88147222a2e821b7c5c9069201242d8860506de2e540d7c1df035d30ee9a880a6972b01242e4834906de2e543be82170b6218142648bd717660a7c34483aa976738443f14b9586de2a262e488e78b624ae238ec2450f3d0dbe2e4834904e201242d8818909e60dbc38e84c917ae3ee43be82170fc61a247818ba10d32161c8d1477d8b620a843be85448ed71dac8c248e58a5639b238ec36f09e613bc024871d151213245eb8fb9233610b48c6466f814619bc47288e695234d1c01a817719a52a2692c809894a300d40bb93528e3b17241b784f304e201242d881890e3a14a41ca84c917ae3ee48c98545177e468c3448f030f4b0fd434c471d89e62f5c2d885c900920d241e282190542395c029836f09e609c40c484c90e391dae7da91191dfe09243cf471d9e0643ac5d0824122410dbe2d8836f0ed61724024834906de1c743c882170432046427984ef0b622a242648bd70fc60ae416586890f4a37ec7be47e384de0a7a3c8c5b10542151c3bec52b04dd1c761b785b10e3a1dae29485428e3b172408c831f06de13cc1a485b10a92086410b84c9177e0b547d28cd30d12068c0ce91548903044c191436f8ed61c741d48119063e13cc27785c9069201242d8860b06de00cc2f88bbf05721a2426484fd17ae1e9465a8109090247ca3b5c1190b9218141b7831f05aa13cc321834907360bdc19b81a3033a4aac705436f8b921c7427984ef069209c402485b103120f1401b821905460ae45eb84c91a061e44386875b09fa0dbc1b481c318a63f3a3add2611a051c7608c84f309de2a222f8c26f0541177e08d81df097614740d98687091d17262ef8eb70be20ee42d890d300be149c2e48c3b043607ec24f875b264917c661a85df8c0a16c402481191876172424f85df0efa17c438e8a77267a2a443b58a508efb430c08c871d0c0a16c42ef8a770b922e543be933d15c20d449a0476b88d635140d084e68e3b177c3b587e31876172424f85df08ae140c82045f194ae1c742f88d88926f15f45d9476b8bbe17243b589370b522cec9b084a50962356c2be8be6967717f468547518ea212942588bac9397020c0ae471d8be20b742478c25029207da2e4c1190e3a149c75b85b121a64ab41dc805f043607ec30285c9264a188c3048a7708ae4d9c2db831f06ba0f4499e8ae116762e643d48def0dc11c7608c85c9139618142d88a770e3a4cf43f18a5195c22b3c1a88b15164e2ca420d84209397172408c85b10c0a29dc38e8a6521862b845678351164e390c594471d8b92046438e902b13951c7630285b114ee17f4528871c94ef18f41a18a568fc7046c3f147eb8b5e1faa528c5af2039172608c820d0b9208343058a7714a217f475f4a519a061e149008e9d14a129de68187870bfa29dc704c5af0dc11726570933d159e0d4470487050e061b8490085c90cb538261a88e0894ef1e3c3a2850714ed3e960488093249139b62d88544911b452c44690d485870254161414b8c8a198c951814a8bbf177c2d88bbe9397272c7068e6c9f1f3e3c8a78fb104ee438a7c7cf8f04e609e47d24f8f9f1e09d486c4f2b86a20ca26decc0909c936460dc8149037534de05f82ce991b109429488908f4b072c3d28d02988f14042724c358b6230d261dc4f509e6177c2d88bbf186b3adc95690d2984b014c5e34bbf9a56231636c85c691071b6469546e380be150a337c8c511d2028c6c783531105177e08c8430865f1b6416741e381860b3a08cc0490b62046427981e3065d046602481190b6213d40ee832f8c0a0d1c0d7c2dd0ca504661a380490b6218140d781191a0e194c19782c925cd0cbe0ee8347037206f48c3875683ff17dc0ff9204823307740d78049065e04641a385b105920a7c10b826e823306bc2d885df0232086c019852b078a150a2efc4ef065e06bc02481b3253e15560178c8c865f06bc1a380490b620834164902f053e0e1c367833303660534089815117ae01241a385b105920a7c197834d09de06bc0b782170432248432186050aaa23a401a85291a4617ec3049077188e290c61b841b0bbd1996612841b1869177e89e8f2b048a45da2aac5b108a7182c681878524024ec432c41af868e01242d88605035e194c0ee82dda7ba06e2161c397006906be0ee8049035e13bc2d885450a9214a492b83c500ba2efa0d7c5b100920d1c106805785920a8a024c66f0b6218140248d07035e015c817908c80af19bc1a380490c0a16c468381af034e015c16183750c7a295c2aa820c858716c419b83870bee0b2406e8c3b0a8d015e024866f0b62181468381a7239206bc0d884f5068e18f452b8f591b7a492451582dd0261012633786050b620d1c02484f50ca618ec02b816f014e) (q (ReplayFast.packedGroup 6 0x153c8cb42e9854e396a025c61705d249f200ac39100960052306c0632819142e049808f05321fb2284c0e500d6105a24cc43907260f5220cc40113210f6607e83cc86e70dcc32943378822039415dc5111a7908c62768bbc83f313bc45d41f3a4c23a12030c0610cae183424f875a818f16ac66240618832031c280807100de01b403085fd0c1607e4681878524020aec9cb91df228641447ec8a870566126448580ef039204940f98230857701840fc8419018e1404051807100de01b48ef914320a2407c1e890f7121610f41ec80ef03921c5c921812683f301842fe860d01461064038806d00d612a43e688dd02ba072c20983bb0c4a243a030c60d083201b4035806103f212843188905248e23a40ae8d45039624ac284834d0a161d2439d82bb02ce1d1c99b8491092a1f942fc865102d60cdc460474787762514312c5ab24ed14269cb87af0e8a142a0fcc62503f1018620c80c70a02189403081f98cd6245a030c60d00e201bc036806b00c21854318886723be450c8288fd91c8e1edc01d849901de05740e58839120a351449585090e921d1c39d920103e62f0c15d9397072625940fc48398932185428487490e8e1c9c90081f312224e5c1c7896518a11efe0bd85f9066d106608480c70a021834037806d0046005c01284190242062442a88670c6224e48a190512342052405190bb01a61efc54382b31dd620c48bc90fd043609c414786991f9d1efe87b8d971209106642a88d7018e140430a86310c1a01bc4398859095211a48a18419107220fc08d87be907f2164306802303120604843816b107e472442248d78c1a031c280807100de01b423584ed09c618c442a861510e612a48ef914320a2126420c883915221efc4988845a45e4a5c42246258c6218345a5862509522152312cb4b0c4a17ac3068bb3172a235a5d9c62516962ecc9178917018e01c40368501205a125c85b4bb3969617ac5cacb95122d2e868358ee4972b127c5488938969718c45a5887296d3468c8c9855122412d2e306860926e92a4627a8ce6950f01bc036914305c64142499c34d21ed24c6036806b00460c5c498835902fe077408d815a926301bc03690b48c4b183432b88550952189c312492f8b6e0f42485c557150d106687b82e308323a1232bc63110e5189683a860900e201bc036865b0cae0d342db856d216a189247ad20124f9238627a926290ff0eec83d480b895e497a3dac003024d156e37f855a8c1b202c3068efc869f0b4c1a782e68c5716cc16485c68c1b1ed443f89310c1a18ac3c292011cf624ca3dac0a3169623842c18a91125e23d4293907b0f6a242c1d48b5f9a061e1c5a6c72712212d2e038806f0ada16dc3cc4a918b0624bc547c5b115130eec49449398f9a24142508938844b0104112420b8b4a082a3d3c4ef0f4d29e627a93b294eb16945a548e7819e31ba170c5b505c121e62768d76821b188418d810c8ccf0194333485f8386319a3ffc5570ef202ea3f1c05124fd1e462ff92ec858f0b1c064477d80ba0f123b5c0e926f51c7625d8de48e0712ec86f466f839e1422332c091012a139a2e4c3711e363c8c7994565a3e6477c1fa8f3088f70bdc2fd43ab8bd617b4083436f868602440498b4317b10d5e06c934c82e314a41dc854281a303440b842dd9a1e15220edc351158106ee96e80a6835f17dc2f4830e8347070c42f41198aca17ea052c6230add012605281191d6e0ee427a85c9069201242d8860505ba212c05284f50b920d24024811b037a240c08c81a30b7e2f020d1c0a5023213d42e483490092046c0de85b121a6085c0ed8b4c8233012408c85c9069202940dd835703461e4410b821909ea240c0d78a791d590d5e27a811b037a055c24a41af823206bc2e480490692068c0dd8791042e0294481821909ea3ab216eca570c760b749d48429014d06ee0d180a509ea17241a4811900920d5c0dd802314f2364408d929f08d6302a0ddc1190b920d2405289030b62012427a83b905c20f040d191f9006a045c0dd80fd18160d7c11b830a86af04642e48349014a240c2d882e103460c7c1ae823906ae23a405187ff1a4221e21abc5b10b9201241a484f507720b841e08035022e06f461281f709ea18142d892190b910b8629582170a8906be47480a30ffe348433741a3814a13d4544414ba40e09ba052c0a50a4e16c475b85c921a608641e28395004e00b46919257042e0d2408c80490c0a068c47381af04de0a7c344835705c22f5c0a541a3814a149c2d88eb70b92434c10c83c5072a009c0168d2324ae085c1a48271023201240c486050c8613bc27981a30fc61a24170836f1c9e4c1c6b183030b7e2f04264816286df15bc2b686230b6e35f423d42e1863e188c98382ef0add068e2798027005a0d24614831f05c234ac0ed80e506c208d42b785ed066e13240d1816485c30b2c727856d0b7e0322052c5c9069201242d880a5053e0a8c0fe8bb305c2172402485b1069202941518219053e395c1b78271023206243028a7709922f5c5ca817b066613f4547917922863f3c53a871d178e3cc2170c4f30b622efc052c5c9069201242d88605014a0b8433281af0d1217241a485b1075519962d8860519ea1e42170c2b906de046427784f3151e0b845b4835106d21c0c9008ba115fd0b862d885c905c2085c10c80a506de) (ReplayFast.packedGroup 6 0x49343ed8b99245205343d4816922323ed43a98243085a14ea3fcc5ed1cbd1f6e44d8617011e02441b1924d118639bc46c8597039606cc6ba87e68f8f031401080bf00520064049802b0122020c411927b098e4e6409885ed0c3e18e41b0833d029a054c3e3821f25561f6c2bc88c113e21fe23edc08f012206cc3ef88b7177e225a3e3c08f012206cc44987db1aea22d2362c095012217ac3e384eb09cd088603488770c4202fc00c8083098e4a0a034c94b00d20884362894d116e36b41af88d306a200640158237102a087c76a82431d891b16110894b00d21b142a888d10af2206c0158dad06be08dc3fe8e931da923460158947116a36b41af88d106a208dc76a4221929601a43628019012600ac04882d50676088443585511bf220bc64f82371d7937e62bc87f2988b40c475e494b80d21b1444c855110d523ae1aa9340913f03142e04899818a170444c487d864a227c1a9887c913300ac11c80951db6024c6228ee30a9a252a408c5ed005608e4049809116620cf44088899129622fc2a883551da92046926802b0472031404985c1102223ac6228551112e0d5445b4c459d9e165477148eb9dce165478a4811805608e404a8f0d1d2a3b6c62282e3112d01a6049809100d220442f68623166120464758a7100d2024c04888110bee2cc49438095125a253c20d8f2c902301a4015856f1d7e15bc034881111d629c478248eb80d2025404888eb09d217ac2fa85f90ade204431a887691d701a474f8095012213ac27385eb0bea17e42b7881108b218d44a3881b0b0a23aa389c18d03a901a636288772616493438980691d311c4e06285010c3e0216288866a80d3221c73581c90a9601a404a808f010a024c0488f2d1ce63a947768439064a0abc7508713264e4bac9958df9019e063c75c81491d0d3a8604a8f2d072610e4016801907ae0fa41f683c71e3939ae78880951e1a023c735861f005a006474f836d18ce0f242168f089d3f03142804e9386a22122737c7331003024c0488800900b024c04883410671200619f83388d8b20043628805129d29c606285029023024c04882f31661201604a8f21128e3c7c22c8fef11d60ebc78b46c58c3e18d418d861f0a96024c0158091046a15bc2fb86c514e22012362c02b046a3b6400c8fdd01263ba412188110d8a23e2408c0931dd207c40488ea1011e39bc13b8e9f0c5a0c8488848019fce3fe47f588110af215dc014802b046e200476c831b02621fe474982e31e164e641b04811803200ac7f288109ff3251c7fbc57910353fbe01680190796106c883892c9e3f031478f4feb8c6a031401586210b8208e4794cf290a9e3b627f3c815003200ac7f2c2371db2090c7eec21f1d8d3f660498ee9012a3c847948595129e45cc4a54fb98b6622ea7d8c3411f62099c6024fb1806a05f49a94ee58b6a0f0486b40dd8542037494c459786a2165c77242c5a7c20b12116c1ed048208b27c2c6030c0e2f5a7bfc31f1c053df64ec8b1704222972677cf7b0c063f845858cef16053dee3038af29ee31814028821f03fa087432586471eb21a2414f4f6b8c0e2bda20fc41f09313d9e290905a9ec3180c5784f5d8b4a4b8a799cbf121562f6a3cec0530f393c8e2db9092980f180c3038c0718193c6e2048f58980f18143038c070b0628822acc61b0ab13c0e90984249dfb03dc1e64ba78c0e0d245d348d5803a235275fc2ff04693ab675690691d993ab6756824504824392756d0d10496445a72dc06300ca01a47494e478c9a193c0dc4e43806600ac012801d06863012705c1fb190937ee303863b09da194a24ec4650c2a4e5c250849c9bdf12ec24a4d918c9a194414f4357809a0d5a6bed171072e029a6bbc05d0919343e488846524d130461aa82d3064d2f666878bd91821356e27a84929a43024c3b54d0f83223042685c19103163d82159c2b3045d2e165c28355169133d621e8f7099cf033403d4cdf88820f9265accb521de45b411f9124996b32d41268243221932d686e8247218d32be1d78536901b41ac4064c6f81d21472633c4b90cd53146622913f23b6155c8f84c45988a44d42a69140988b15442a791dc9887310c0c7818b1efd310e7b5819120c1306e60d8f4c982b30547a04c3d92fa30a600f8082984b3d447f5818d1ff930767f2818d1fed306e7fc818d1fcd30567ee818d1fdd30467bd818b1ecd2f660c7905c978f08445914a4f956e08445274bbf86aa3da2411c82301912ef61228f9c932300f44c84bb384a201fa5cac03d00f12d7e11d823705f608125a5c039013903ce0798126950f132c0c04991849601da4b2d31109cd251612485510cd124e620083de92630e4c21c83d6925700e403c491789e212ec0b2815d091e0c5c7ae490f82fe23a600d88e892170b4c194485980be00d41dc8858920b14fc42c48e980620f1a46ec051043e086c46bc5b50a852306460855121e214cc8d548c1a19214cc8944873840608d2223c447073a0782433c0eb0d9b1024041458b8a9e3e7c36686fd0b151bc664883d7001b003400987748b7b1bc42de41b58b6606d227cc4f9087e138242cc05f0441211602f9325107f08cc10d4839895232ba3d6cf850cb507e631d81f88e431c843d647e5868a4f92161c05f05851f362ff92308f6f16cc6834747894a2d7a32bc06d26a603f401a46318aae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c2376c01b0106008c0148455019116262c4854f0aa238d22c4cdbf0a9a36ba1e4c2c90036181462d80ed006200bc3038c69112e0b7c0978c5d0b8600546498c97113631940e081250d4226ec37683c908b20f2c63f85330b1208dc636854f04863e7a2c4cc930c0a17842ee86070a9615a42c48407191634549608f7a8793006c00a8c930c0a316c63480310c0e0f2463f853315d5226e011802918e6323a44cc4a517c9225e301831f18ed21762528b1c90a7160c50a401585920054429885d07d217842ee85e50c9616cc2e18569112e38a470f83f107ea388c63f81591eb2050c43e8310912f0fa4421487d9cae38dc150485d8c060c7c4358df71bea0fd49558c7690a7214c00a83e910ba0f7c63f485d90ba0ff400a83e90596181430383c3052e388c2888e2490bb00541f486050c0e0f0c7144015859209c443e807300c60fe41f783fb1c9638c443582df112e05140a8815710ba33f46bf80ef030e19fc9218ccd050e0a3c6eb8d9f2586022c0f780151c81225e43e83fb1c05224e2209245005a16ea43ec3e90bc217742f2864b059216cc43e8c9310d6170c7b88f5910a615a41508e311cae0fac725815902860c4243ec60305920fb443e831f1bee214c63b487d87ee0fb41f485e10bba179432585b310fa320c71685c302b23dc47ac81430ad20c4472b82a090fb0fa442985c310fa315c346842d190d21f664b86050c060a1c1478c7118d214cc9618c870b2a291c2c38c4c90d7180c7bf48658066007c757485d98ba0fec694485387d20b2c61e484f803e25f2424c1591c05210e3028607078520be41790ef224a0904783482f905e09241218ec2905f431c1278ed2904714643bd481f903e208c73482471cc9208e12482511f29207e7d98bbd1ce9205e53e8cba89b31364968480d9d06409c75d47f9862a1fce0ff821c8fdb05640dc47c78f8e422c1248ea88f8f093c1218eaa8e5f0d441a98b328ce339fc3388e89048a402a338c823048e39f20dccead03721fe4622459986a62a920dccead049a093c1218ed08357038c062c0530105008605f882f0b6216640108271059e1f1c010882f04e20064015872e80431fcc010882f018a16640d58587101a1fb40dc8817117d06e640b88a3116e3adc1d483bb0b4e19c40dc48178a760d8440247ed803200ac10d87ec901b20342d38870901b21c40d580210b0e17f43cb87390b3203144178b870bfa1b843d48e9d0f87234c4638a8f11911666490882f018a0064015821b270221aa062c0210afa205c0d5841b0b4e1494015854b046e17f40628095005a1e5c38085990b6e0784628422386a2228a0dcce7910a506ae11181ab1fe206e442e4671914e129445441b9803200a4090888b018a00b40dc924508b2140224dc60f14bd06e600c8029024213bc0488095011e391c27385f5004206e41a48ff50ce2150c3e1849b0bd615a42db83d100411f0e010859108b2213c2c084b111f919c6084802d07521df433884590b2119c62fe8d6d10a5126e2a1880c8357088c33881df0356126c42e4671a07a088e111885d0f8619c47fa9107039600842c885fd0fae2182338c0bf124207a41a486708f87025404884eb0a2a1392338c08f012237aa2c8c591094a12bc486459191e212a447b422390ba023c04881b300421f0c4388f79044616442ca85fd0c1619c44248921103e096c37088430f52472c43e46718bfa19c43058659069a0d4443e8842905f0084417886490fb0254049809106720cf432885f909cd20ce20d909e905f160c3f9478d8f1a3092111c095011e0244111882f20ca06447b7482f812a023c04882231fd11fb601087ed0b0615f441793811065205604780931471203649f80208e5f086c9c046fd901a352a010c6fd102a031404a8021220e24b44a785a70836246427d8bc31c7a4852267c41b0b4e452426743cf805a00a423a4021902a253c01086fd120e0f3c23289188937031404a8091188d0f3e49e8907079e169c300891909421854397849a902b0084062802d102a0782411c24904a2400a40ac0c5005a008492288118c3e49ea404c08f005200640488121029206e2400c35124dd1ff619f8fa48dfb0084016845912f916362f685f70ad110d601c858d19ce1bf433e4069813610d2010c069004221da399c8091fb502167ba9057031e3fb2010d2890fe6008406280bf10461ccc00c802b06c2021440282cf04361fe2042c7fd14e21b1406280850a011ff63998021018a02fc411824906c2024c0489109225e21f483847339b5a1ccc6d68093012220049498b308ff30924128824f21891f7e0e7931c8fb70b547d247c7818a1eee2e085c680d301a494488768a77024c04882d5067505a60c78f7680d301a40b480c5004202fc4118ffb0c3e21da0b4c0690f761f1c062887702d220442e0853b1fb105a604780910cd618d493d815102ae06cc73081688f8f1f1c2da80bf003200ac0418877098e49ec6a885e9255623723e3c0bf0032020c3e382ce8f973db460d47c7a73221da3ddc87700d203143dd85c10b62171a29dc0c50b8200ac11c853b1e511eee2d882208a77154444c42218a4e187c2b78e4f21a505a63dd87df0afe1f2a034c06904421f1c4a38ff7129a226c0628021017e025404780930122208c40d856d0b6e253c2d285230ff22cc4737833d11b2) (ReplayFast.packedGroup 6 0x61c3638ce51a6a067c45a40b781e20b24301831f00fa0bcc05b82df01320a1c00b803d1aca358412086d125de19cc432407d816e0b2430180f1063e0b7c00b803d033605140a881d71ade337468281c901de04949218679002a35fc127807c83af075c07886030592066c0a282131a360abc0e180d3002e022c2f285dd063e0c54037803d002a34a412783810c19084e00b81d7011617942ee82c90c0603c418f819b028a0c540378151042633cc1578cfd049e1d9c1c0c43704c9084e06980170592180c078831f05be00f445f818683af0b2430180f1063e066c0a28151016e0b7c04c8287002e00f46888ce91aca23040c3419b816e0b2430180f1063e0b7c04c8287002e00f403981290c0e066c0eb815d116a067c10983c9049e375a109c09900e6180c16480f1016e005c143831f0336075c0ae8607025222d40cf82df04e207bc1c080d304250e066b78d05035234b2109c09900e6180c16480f1016e005c143831f0336075c0ae8607025222d40cf82df007a084c68d8d430f16093c70c4213802e07bc04c80730c060b2407880b702ba181c09488b5033e0c7c16f8271042634946a781a983521b1a109c01703de026403980b702ba181c09488b5033e00f413882131a0218b436a8677116d084e0e1809900e6180c16480f1016e05743038129116a067c0c4831f05be005c01e82131c66264c35d824f262e2342109c1c3002e0b2430180f1063e0b7c01e85050dda22fc09541d785be04dc17c8cdd19d233cc67280d3055e20c20cdc0b70592180c078831f05be0264143801700e604240ae806d05f209944518d791ba636d406982ad106102de164860301e20c7c04c8287011e005c09485dd0bca0b2c0ab813d016e077c0cd833b25b60c5422b9410833719242f2864b0bc605fc0c0833509f20bcc70b80710fde21541208d0d1b5e125c6da40b781e2180c164813d02ae052418f82df01320a1c00b80b719f633a466a86ed070206240cd8cd90d8e1a9c3508325137633cc1798bed19c906a634d93350c5902de0788603059204f40ab831f05be02641438017007a018c42e8dd31a4a022c0f780ef016e049434d866107020e34302860701420f2c711838f072238b49618e3881e3181c0948099042606a41438017059209c46e281ef19e2144c0c4819b1a7e03c45a18df10c5a075c53545138426026404782cb0592144c4618b388a27181c0948099042606a416582c900e605840f485131bfd06a60d488b48427005c109824f1c05084e6b580d3002e02641438dc503de00f413880770cea1afc1094865802a01f21e4cd391a223594069878a8133170c00a85b30c96005c10782a1012617842ee82cb0b7615a443e809908aa50ec3f7824f048236ea04cc5e10bba15a42c48aed1cb238c42ab8dba802f0f24463828510ca18143038765002a0f24463828510ca005c04c92bd198502662e18cd1050a17846668cb10c0a417c2ee85950b7632fc2b4854d1c6e25243c48588802f0f24463828510ca005c09482cb059209c404c88d3085a1a640c48a971c49234e7208699031207a422c88a68133192430385e30132062434c4099a70a10a404c817f09c5231e1e48017059209c465480150d32062454b8d9a916b015409048a78c0a3d843bccaeb0b062742012c0590c0a181c01243c9851e023c00b82cb0ef20f2403888a68793170c2f085dd0ad20f2403788a798e6366a3bcc08f0c0a181c02c929907860f2c22a80271781005e164801701a603346ae934b19491d9602f83ca815b01740904025872e0f2a00bc5c30bc2177400b856b0ad201bc2208264802f00542e186050c06005c0378e37046e367c6d080330f120f8c6ca854d114d005e05680150b860b241e4934b050a21943b28789004a005c635476587c61624714886b1cb236ec6eb8e3105be0e3c21e87650aae1de22c4c6050c061624453cbff1436160c5fc478988aa09921e4c6050c0e367c6d08d851b26153c1248a450766289a056c0150b8618142f085dd0c0e0f0c2008569015a08dc89b8d9f1b4236546c282b5049233d2056c6050c0e007405642658c0a192c16585b3286e50ec047921c8253181430182cb0592006c62d83c9114e03d407b88b5063e052408982df025234246988d5d0d8e034c9218679002a24ac94c8ca8825318143038265079200f41648603116a0c7c16f88a70226052407b80f500360b2c3c48129118e093c714478981a6033494c8ca482530b2430188b5063e0b7c45380f701ea0f2407686050c0e1e241fc8b950ce64bdc46984590dda04a4694824f0a66289452484af1479234e3028e4911a51e261648603116a0c7c16f88a702a203dc07a83c91a9e005469287891729234e1fc8b950ce64bdc468cd290d8e355a464ca11095e285a463cd470f16347a45ac8a701ea0f2416482cb004600a4a1b88c700e622d40b148c78226230e22b81e89183034c45fd2430cf222de00a8078914f229c0118029286e22d6301860708aa115c26448a7914e0f24039860518b603b41648d99007a22a416f812f02c2349405b8125248619e400a807d049e392a05bc2df016e02bc0e488311c260bcc6da48a98c063f7a453c02300520b2c06488a38c06181c22a845717ad217667786ed8c06181c37684a109522bfa376c60310ba3daa1e4c2cb0dda0f2244dcc330b06)) (q (ReplayFast.packedGroup 6 0x3d0c350943704d11a867a082b50d373d5c341c4511ea5074e15a8f57088a074a1e4c3c91e7915ce16b857325e91986069807887cf0ac41f3462d81ca110c03585138a263d520f5c0d701aa3cf40f58e5c8c1b097c7a4422fa5ee08ba2f1c7670b1721cc0458f428b13170c7a245678eea154e38780050f7114ce038851380420322284c44d1ea507be0f78e5c89f30a9426dc0eb1e89133e4398f4288eb01bc18185fb073604048fc847488b71024614921e80f701ec0728e5c80f7159c7a68f55019600f41fa824f00f619ec07586e91e8a0a9413982c0824f0ccc83340139e8e1b3c79f40118022004c09386c90455113e38b8719248626ec093800f04550f8603580e301910f2e190818902fd061e0e182a90e1d01b603683a3030e0f2609e8f46874705147a3406d828601b20e9c2a7055a3d14a1f8f428277111473b406d993a326c09d806d1e920c0418383a303a63d321d1c3a10d3d0ace1248f54830f059417a8f4900db3cf40368f51030e02fc07580e51e8a39740b2836705f20c5c18d8f41048a283c50184a90956281c22d8a00830f01b416f80b3086e327464d81871cba059417c82fd05e23d041d18f4d26760e842a5897d08023d2c7aa93bd049219cc97782b2874710dc21c8f4f012a03221c8ca8100fd0e367a382f91e810e061cd8de286130d0c631428f8aa23d520e9c1d31ea50a1e225842526a200cc26d826f261e09a2132c2f91e8d09861d1808284bf0bcc7a3422f8d8e3cea116c08b10310856117877325de00043dc41a981ca06a41f486d2835306a406b8f3d03d7054c7a341a99eaa10f410980e500d60ae40d48f530ffe110c1c9943b03d63d3a109c2471ea907be0ac8f4683d73d147a182ad03d6397406a8cf507de37b47a541eb887e025403580e50191075e0108f5483a710e47a780950a11074628a85008353091c01082a703d600140f88f4304d209c416086e50cee01ec72e85091ea5067e7a38141028a39741f98f50833710f46f98f56830f05047a3409f8692027c0de412b97b23a3a094c129168e0d545c1412986a60d4459a40b7970a0d4c1a88b3681332d141aa8b80808f034c0e9402583221a6200bc469099d005600b8015008e319404c8157027a322c62e8cef092e320c64780710049026600b8c77008f01ac00a804702a605640a08d791a0a33bc24b8d73004a35ea023c0151ad6011c0aa8dfc808f00546b5806b19de04ec68b84971bee37fc012c44d04c9005600b82cb0592009416f8897002a013c09a8083029e22a4301831f1a2e18142f085dd0b8610244358e071bee15a412f40158592005c01282df112e180c18f827119e2011c65b88e70d064c9c2e192ab002a21ac7038df5114e10246fb807d871e3762023c2c9004a0b7c00b88971eb2116442e84111151009604c807d002e17842ee85c3004a011c2b4823b02860be463b4047880e224a012c0150132005c0128407008e219c4538c92808f101c42740258b86026403e806f002e17842ee85e50c960b2c2d985691c6e21f472b82370476023c00e81eb004a0c3c21380b708b2020c647402582b2054462e8c831cb631a46388c59008e022c07781870d3619841c7839318fe009464340b785e626e42088c76813301f403781cb0252181c05b819b0132057c0278121025620542138dfe813301bc04c819f0f123e120cfc5c300de04a42f08e4b004209942dd84550612373a0cdc1cb0336058a05bc07d0396005c09486490c0a192c301860705920c7c17c82f3016e31740ae8c7b1012382c63481d10c0e09c414388b518e2067c0f781a918c107462e185e10bba192c2d9887d0b7615a205bc07d0bc2177432585b3016e170c0eb887d03a215a20ebc14d255633dc67e8cfb0c0618141478f5919c211643768533180e345461840b7829a180c164807d063e0bcc17c827103ae349405b8e1300ca03bc0c38287051e1a6c6e98d99266a022c0f782af04c2011c330838d0b864af472685951c71075e2f085dd0c9616cc2e181d10ad221f47ac845910b9074634f801f10cd04ae302855280fb005c138807d18da04ac6da8da9029a05046728d0d19de19fc24b8cad1e3636ba095c1591b5101f600b807d0256066c0a28c76833701b400b82651146322a095c07d028602640a080f190ba37f204cc06d08ae099203ec27100fa0264078812b02b2345c33f814f02b233c2095c159196d03c604c807d059209c407885dd0bca22a405b814d062103c604c806b1146099204cc09900fa005c2ee85e5059209c444b8c5d1906315c18881c10cfe31640a88c8b092e04ac351871b0b8600547158c96813301f400b86490c96181c138809901e2317462b867f18b220240388427191d03c62ee85e10596170c22084090ad6020c00f83e0816f331c692867f19f5026600b85dd0bca0b2c16482710622225c65b8d170cfe33c402786cc80fb01f404785ba80fb170c00a828f050e005c164809900fa17742f0856f0c0631a462e8c71192e320c64981ed04860704045843d0aae16242c58a0b149a1dd422c81d117a5026603587891eb101f615682b51bb5005e05b80d301e20b24301831f00fa0bd417982df01320a1c00b803d025209c400a8b950ce619d497b92ef0d7e066c418822d056a09042a581ed0da208546eb85510a66376c6e68dcb089e48920cdc6071a1a) (q (ReplayFast.packedGroup 6 0xfe2c5800980463ce47a481c90022032c06080a31cba001c16f80b11e82011c045808d00123d0c7a78203007e3d2c1618f3f01d63d1409292c9132100fe00884db008e00240118f3903920b7c0118f39214a028c72e8673007d011e16f80231e72072400880cb01463974031870f26561adc98b80231e72072400880cb01463974031800701d203ac79e8f450d8e0d9c42f8f3b0796011a059c1fb070102c60118f391e92072400880cb01463974036c2b30ae1008e0038131071a008c7a6828f004e3d1415380a31cba09140118f4d000e04c403680110196067c334402781d60042011c3a3000e04c403682df0022032c06180a31cba327464d80e901d63cf40b28f4505f20bd417e82f11e823d2499d8245054e070c2a58214802300447a684410a65004600380110172009c03681308023008c7a0828f014639740088245054e07ac0598f54804f00440118f41054e028c72e824503d63ce4013854b01623d5c7aa844501663d4c0e8800c8163028c72e801100463d04153824503d633d41f98f511ea6144460440278022008c7a082a70146397412281eb00c6009c7ab8557087a21a42b340279e7200440118f41054e028c72e824503d63d542a883f505d21da47a78f53001a009c7a1839111f1009e6908027270901c69618f4c804701bc7a984430a2500467a28f55004200440118f4100f611047a6854d0d35008e00880210a9e15447ab829d1e9900460518e5d002201bc7a0824910260044038806f2035004601080a31cba001c64e8c9b004609241278f411e7e3d1ca088e4f03f60bec17c843705de00441c08f4b088222247a6402381623d5c010810700463d02083c021056e504205dc205046d008e06482b50146397421b80230a1202ce1fa86688047028c72e8023002102c60108683019102be072845a814718b47a9407b81d65042011c0d30791004601081eb1e8a16ec7a680d31e7a3ce400884971ea2055c7a340119e7200840f58f450b763d341fa80b3015e02c47a98427088601bc7a083e10aa2004422783d680270fd46ec400d9e7a3974009800d0b11004e0eb8012801b02cc05c806f1e821d84775824501460b7c7a4807f06c219e41b286bd03b214140064013994e003621b8500800f00c42af8f4d01763cec0038437087205d47a9400781763cec03d8f39002603b401180291ea6066c0038f57020e114406480e902da3cf44718f44800f3d4c05d8f3b0046001c0b68f44800f157c7a680071e82155c7a9812d033601ec79c8013004600a410981a90019066e7a9812d00f63ce47a980230052066c0d4c1c118e63cf20cdc19b00f63ce40038f4103523d1c16f82631e92157c7a684971ea20194009932b0cee07bc0f6822d10563d12116c2450c1907b60038f4101763cec03d8f3900ca004c017822d0eea3d0c0f683331b86371c79f8e1104e20d949598f4483df089c1e9807f03dd098e03d8f39000e3d0417181a980f63ce400980ed0336199a0bac1751e9d066e7a980bb1e7600c40468f4f089205d626f9422800f3d4c09680bb1e76157c7a6807b1e72004c0768023005200bc63984431e7a03240e080e51cba001c24b8f510a2213ec26f8f4f011a1dda003cf5301763cec2af8f4d00f63ce400980ed1bd2001c04683ef1e9e3d2c26f8422825b008c01480cb082d041e05d8f3b006200bc045808d1e863d3c225826f02fa508a006cc91001a0f6a05dcf530aa6041c03d81670756157c7a680bb08723d3c0cd856e817706a47a480290ac23d1401181eb0176032403d8f39038a0224032801301da357c975812d05be0d8c19081750996098a096c089020e3d0403d8f39038a15847a281eb0aa6152c2af8f4d002603b40968f470ee6125c1228f510c1b056472e41a98ac23d140838f4100f63ce417181a88ac3008c01480bb01d6032205dc0bb0d35154e05d8f570d0602ec7ab802900461b6406441a983d6041c7a0856100f63ce40118029086e032407280e91cba3bac79e40bb8c1a157c7a6843d020e3d0403d8f39038a02240328013275a26ec3508f45042606a405d85531cb91a8603d8f39020e3d043508f4705c63d2435f882a8d43157c3508f4c8d7f157c7a6843d00f63ce40e28089002603b416f86670c1b008c014860c820f00bc08382368d4310f42b0c07b1e7202240e280ed0026199a083c07b0abe059c08385610062006c0118029005e327464d8f5308a2140c2398b7b0469041e1d5858d0ad217d408341f5804600a4064403f807e3d520d4c1eb0aae07d40d48f3e8a6714cc7aa407b80f63d342afc02900460adc064803108ba25f203dc55f1eae1afc0148023056e0324065807b1e8203f479d80130aae10f4366455f856e040407f8031193a326c2e0854b0abe3d3435086bf0052008c15b80c9019601ec7a080fd1e76004c21c86cd8d9a06fc367c0e91e791b360cf86f08d7f00a415b807b1e821a9e1f08f548d4310947a745098a123d321f0c24704923d141f08e5c8c1b032c06482b788863d4a132c26f1f4209a203dc265005e08d2009c6a1005e08d435080131eae0adc30640138d061a840118029005e0324353826f1e860abc7a4823700f6004a353c02900461a84018801b005e327464d93470d4e08dc08cc56102311a9e23985031ea51a8e7d0880706791a860118029005e3d0415382ad1e8a) (ReplayFast.packedGroup 6 0x46c60542e981aa31f2159c01906dd015e1a28056854b160494d41fd843a087c0fe8d90853b17f458a428380b649fa0e2c0cf0e2503ce0e280f283e709d45a5406580ca07249d6407d87da01f2092c5e90bee17bc09240c181822ca41418b1b053a2c2406081f3165107660ec82a284bf073c31940c1854a097c1418b1b01822b7c33586090c42475483b42a585d22bf41598979054a360a159c2e915fa0a0c58d860305660ca458984c726f22bba159cd8304be0ba457e83ad05663522194c4ef0c76168c90c936c854b0a0c58d825f01822b7c0e7850d0e921c9c15242e9980625e41748325898219aa190c5b3174d0ba60608adf05062c6c310832484c73674337425f9612127c1418b1b09422bf42538aef01822b7c94792890bd62aec54882fb12f10306584825f1576185c06085b705062c6c194889484bf36b459480c10b6e0a0c58d9339161103061748b2106420e8c592861313be0a0c58d886d10e218ac6d68a63165217f42be83ab0aaa097c83d936d0bea33fc0608cd700b64c2457e425f8c56298c1908dad165217f412f826312f10eae1748b210b62097c4bc82630a910e8e75b93810a4e188c02f862b26e215aa190c2e916420c841d0ceb727020e46727838d927215b2190cabb0c2e277c5928227047618ac1418b1b16124db41948d19064236dc37042e985d20ca458442e985062c6c1c68b2905d2298c3c88d18871b2584592939905522bba12fc25f16110ba61418b1b0c160ba212fc2830652097c1a68b1b0707185483b425f868e07741c2831d065207743f28b290c1e097a194c283163612a42538b2927322bba190c28316122c6c1908329165212a40f9432985062c6c31a92890cd60c7455d849f15be41d498a432185062c2427e8b1b0bd617a41908afd09420ca4594861f164a0e0c57783d31a1e0ea41d8907b16410e0e9448abb05062c6c9cc8adf05f64c544ef89790f56089c68e86eb069e2b32194c283163612843a38e8507521e1c83d872700122c82190c5eb050613f458d832115de129c19489791a3a29e45668b2910720d341a8835515be2aec0b6c34702d90ca61418b1b03e62ca492e928915be0c9617d8aba83e70a0c0f98b1a86430a0c22a850085f7073c37e42e9910a18aa16bc10d02610b1625d8a90858721e46f68cf8856f14842ac42b58c0a317a102c4c509e214741028c670292412a159c46516110aa62ff85770a4216ac91e8cae854b4e0c584429d89522c2214cc4f10e050a3e3038d8a850721b4438845f08ae0322131c3a91079097e9b68cc4847b15fc113913a808f0d14023422f8136482c141422d868607e2115c2a305320d04137422981164d6a10ac5551c41084e05d8310840b12e431c42038a4201da0f7c5fd279107b62508da283d70d449cb41d9843a087c2d992fe83ab07040ea41d78bee0b6416b883520f5074e94687a926be1cec2ec8328812f025c13a888c83a30e8492241a995d6067e1d98ae2833739140cd83ad1431066e1d98e4482eb16c4903416d862e40a2003c345000d04b607b8180824f01543d0412587420f8a083cb2f1681039e22586aa818312bc66b40b58c5e14e2059c3a5085102c62d287cc813f027c051c0a3219e092476540a3849e090c76f409fa2023cd4120914680ff131c310863680ef0ecc29b4071a30a4564192907e80db3a8c19a400380063ecc7c882731f51019e19f8384808f0b241c1403f8b4e106c2178f82807b01bc0594027877612442fa907a8047492419a816716c900468a282e320a5003612d8c1080170d4c8f14009894a377a003c5b31bf5001630093728007000c8a8827721c9000e13c827521b5000600182df00123d04000801109f2133a001c0091e82008c79c80a31cba001400080110196001c0138f45054a0aa40018f431e923d347aa820307ea2ecc005822f0ce5002e1998e1d1b864a7c277809e8013004400080c103a5000e00082a91e920a947a182ab1eae0a9c7a0825f0479000600880e90002000c7a7800900e1000e0118f39014610ec001400980463ce400880a3087a03a4001cf57001a3d4a000c00900023d04001825f007d00160748010800701b400480011e8200140118f390022032c0518e5d00c64a54001803d0cce3cfc16f8e4e800b022c0448f43024e3cea000c00b0022032c0138f45008e0d94162800b0022032c0518e5d00ee01b40008004808f002c00480231e7200440238067000901b600880231e72019e0e086ce800b009c7a2800b00463ce400880cb0186028c72e80630e1e4cac94a80670ce64d8c002807f04560fa41e9854b07ca3d32023c0231e72004406580a31cba022c04480b51e863cec45792ca8017004406180bf0d4d00260118f390022032c0518e5d1e920724004806d1e8100260118f3901463974008800b1e8a039c79e80091c9e3cfc2f1803f814639747278f3f049e3d52005c00901463974005824b048a02c479f81fb1e81002e00880cb014639740118f391e92072400585711e81002e00480a31cba002c01e8e4f1e7d002e0118f391e9207240518e5d00c60044065929500123d240118f39011600040058f43007e3cfc0fe80b1008e19cc97781071c9e3d02083c2e3045102c60518e5d048a08d47a040478022032c05180771cb900fe00480231e723d240518e5d049600fc7a082e30fed)))) (q (q (ReplayFast.packedGroup 6 0x244b541d38b5618fa063cd030f0a480456087bf0c22031a025c0090b3211bc24d81d321ee0c9c5d7875d00961bf40e78ae880970b4c308899710721f7432d804b0aea160c3d4860d0f551d764cc82fb17e1074e24d86110b3217f487b880b15a20b4c24f861103a61f7432d85750b061ea43d5935f0dd63044173933f0f2216943ae41d389e2266437e81cb0a3a13640e98beb08d62592405c75b1721126e2cc849b16a91d6e2d593408ea312ec278851c88df11bc2cc849b0cbb22645ed44db8c9a171a237c59921ed002600483470cba136c3a8849f023611ba3a8cd030f0a1d444788ac08ea31d6c5a944db8cba2f5c3a88ac11a061e1490084db15c91efe26d8be48ea319740048b551d02340c3c388f5069a1e4453387e50396182c5a9880b169d19760db834f955a2b041aa834f093716ac99f434f97b622646d8400989360d3c004865d1b6100260db8008869f166400481b7064f2e3c41c8b8c80131efc2cc849b15d60c9c5d587510c2249c43c3872700110c9e57182d30c2236c425287dd0cb6012c2ba85830f521eac9af86eb064e0d3a3dfc49b17222e2c2d587bf1c01126e2cc8b5511ea06dc2d58b4f09362d4247acb5310722d42478c35511e9238e276846b053212ec26c896491c305ac73348dda50a2faa2ccc599167a16641aa8b7891b317fc82d48d38c0e2382468c3210419200e2d588028fff2ba418c8ae48d0f15f45fc446f89ea3514247849508de11b494f87ff078d19769ac8ae88653046c27a849306920ca402c83c686df2fcc2548be6858b19745fe41b789ea0dbc162811b0976077c3e6851d00b21a1c0db465d97e22f9432e8bea88eb1194966406180c211d23c5c0610f1506a603081a88e07018438146f180c21bc2389c0610e250a0e0308282823b018408e459780c2165a23dc06108f5162e030858a83af01840eb48c780c24bf21c0c0610701230e0308fb0918301845bd48bf80c233fa42cc06110b122de0308c04858f0184163476b80c21daa1edc06107b522d60308bc0915f0184617447d80c211f2454c06114f5229e0308b7e906b018441a48a380c250ea44bc061286d22560308ca69127018491a442780c2109a442c06124c9032603080c8806b018401a487180c247e2401c5a717f5071e40181c690db2fc45fd85a706322f92004c009175921ae6a485d11989219e2d685a5150921962c185751435082e20d820a8f7f12945c640ab81561f5402a84928f4f0d0c3df87a690bf348c270450d839e14322e6cbe107662ff203bc0770b9a377a336c4a917191436336850c90bb0bcc4394855a1fa3cc41209142909f451c17190549097200c9a6483189da34ca415c2412069206663384b90bd637923e3c7c721223aec120909c902b20340c8881e902716d45d34809a38a44cc2a891b8836f06dc69d81b283df169c0f747198e32411a030c06108b2212a403c24b1db91ffe02e93948fef083c936469d88d61a723f7c7ef0fee312c2c28bfe8fef15fc2bc8bfc8fdf287c5248577149917ce2fb85ed0be617e4342856e8fc70b4c55a47cd89ea12523dcc5e90bd612f46894027897e009a3c5c60701f2121414147338a5607ec2a2420b94ea35c41054085810a1cca3c4c8ed21f906a604880c8831706a41d68af8810b02140c8818b1ebd03460c680d08eff415485f8fd30cfe408a3bbc1b3041a4a7a139c2731f1511d6181870308e91dd60448e1a8ee716ac937476986820cd2372c1fb0dca08da3b3c08b010e02347d1476189e2125238cd1b5092e46fa389c11d09211c1e2348bba8e0718ec2fd86f188e611c401a46e5a55607ec028821f0a4e237236ad0c12172155c84e46d1890a48ca367ce21015a151a12cc31b0c420962366c3d30f9501b6036833c8d930cfc19a46c78b3a10ba35fd1d722be16548e746b7a1ce090c88d46ab978e27fa23dca7b08f51a9e06980cd1f01165e2da859705c220d205ac5ad057a084405a44d98d0e361c26c848e8d4311249518031284d1a6e2f685f70ad51a465538aa10b523132341c34912f519a656b896902d62afa319c5ff1eb918be1ca848c81c3038436945e38bc62bb42c389dc8bb70d442ed462d933615f44aa460da6be1bac19382e68bc715f461145df882e08aa29cc7430e821be43d785388bb71c1c1b545978b2e150a090c031003e04822ecc5d90b06161c5d845d99d8228222cbccff043215222c5c2e1271d15c62b886ba83a705ac0e945618ac21a422c4c18f01a115c698b80f28ac30d442b04567a4ae02b22b0c35512fd157e066898a8aa70d4c1a88aa88a734f5c79545378c02274a299c1cf0b2d098e1318d4a8a270c7c40b450986a243da193c90b064e03cc36488f881ff03fc09844fb8bda17cc2fc8e3b04dd13e60bf84e689b70d549cb44cf86aa49f208ec115023a00d20e2c1bf03890b0e27682c28987128c3bf420983ce245a0bcc02f02f1071e298820881a3071c068445b848a389a092c5e1024901fe18d807e84c3038c130444f84022412225c0cd125506d616481b480df01bca1d42b3805a0aca02bc5b300ad10be2768cf8884703a431d8fc526f600849108e54882f037c64443e589fa10aa035c06b0fc50f8630085da87b70d0c52843d78b6617c21e5c5a524a50f262d593208757169448a43a38b56130a0bcc01b02f10dbe27985de8653) (ReplayFast.packedGroup 6 0x1860308627007a012403382930c1649c410a878f025e1d14185857d17e619bc4cd430b92aa19bc50b429385260c2c2be836e8617284c2548a16852712cc21242158c164dd42124213a70a167209fc8ab053d04be49b8a0080d70d341ba845280cf0184313803d009216c418b8067027e01ac0ff83a9064604bc6a292ab042504be313803d00920184033813f0b6204bc035852d062e11c40ff805f1b02354c62a83230a7e0ea43028485026a04cc10a81f713690856313804900420e244428359042713f42fe85750b26448c1248f0483ff05c401085430bea14ac389406b825e16c4691831708e20a4c957821503fe01ac4e1907a80d70c5c2d88605004217bc2f4852b00d6084a149c3170b6215242a282dd11ca159c2fb85e900a6084e186816503ca0de4695413f862e11c42d88605027e084c83d854501c207fc191848b06220c2c2f383730525084e2fb849c827f16c418b8471027e152416e856700a6058209fc21501c1019e01e85b100c20c5c23886270092181424f84c9042604bc0a1813f00ce315429681ff0ae60ea4241853f0c1a0c1c4da84fb07c918362388389059a17f469e82310aea164c2be8bf31506382468c4593943628740f68a148aeb161c2bd8a4b146200fc51b45738c4e00f42d88061062e11c42648213025e14b40ff849f0a8617a42958933061914b601085490a8a13e61e088be84270c5c2d88605042607fc18885e70bd241ec243848906460c2c1b992ab02b5084e30285490a8a120c2f785f70bd2084a24dc5f709350c3611b830c864716c4191449d8bd20c4224dc1ff0a89057e8a68a3081c30584070815e88e340bc01084498ed618aa188c323062110be295811c884b161c2bd8a3e86471ccc11b40618c4e00f402485b11d6e4e0402f85270c4600840308171264a22a411983d1006a21c408e92d30645018602f85270c461814010936b078a348c2648bd7072a3fec37286631bba1dbc03082ef02c10c6606181e8838f18f40e341b789e2181c08d81df097606dc3e68343261e29cc0de41ed8b4e106c6f041239b2e12740f681090246420a169c4eb0ca50a962fe9276807b10bc01e82d3054a10942be83191891109601e8a470633169c18c842485a700f42ba858314961694169443f888a11740d4442f807a116405442d397a60c6416942a5854a28f2212ca2f0afa30b21acc231089213e2169c6270aea226a152c57d188102a61528865054a1a1c50c403d804200f4169879101510b4e18b862306b2011c16940a9807a0c5c2fe8021015216dc2e1876b205e0e24305834d08e102a601e862b153e36cc054429382be058c0b6c04f247102a601e8317015205b20d7c6fb13e502a601e862b0152115430687dc815300f418b85fd004202a41a6860b035e16dc3b58659205e126c3d441af807a18ac054834d153e4cfa054c03d01520c5c0b6c34f08c21dec0758388815300f418b804702da087430386230bfa0084061843f19c616fc2218455088227242178a9f015215a42b992d10a5a06bc08e8293093e04fc3c0842485a70cfc58642938b264b4431782d305262fa45fa462f843a1e247e7901f031e421a2c9c831121e08c227cc46b09da13e407b84e68b1b12ac51744fb8c0e18ec23585fa85eb057417a816488e3126c2c944259efa02144ac8583135d0f46303887111810c9e22a832686d32d343d4403d807a0d3e22a832980420c9e22e80c8860b28842548a2285ff008406442c58c9e171a14bc47108e610940bf84e4807b00f42db87bf0bfa424c1e887a905a6200c370407b90061e5a01ec7bf08de181c2ec803d05aa1a6c2c682ff05de1a3427d807b089a140203dd18305260d445c9858713f900f63df8c090bb201ec24f803d0a120d3a03dc03d0c4611bc3ae87bf046601ec1af85d9052e0be48d0918305a60d4419342978186008422085690bea14b45488713023a07a4062815c80f7008403d82970ad24914236862e852f17d42968328807b1efc2378623007a127c87b834d1fae127c87b834d1a061e3c3a282c50b0e16042838a3c807b188c01e846f0f7e17643ae82330c461b1c21b8021060a43dc1a686a3052e15a42fa852d15221c4c4748180852f030c14b43058d8e0b7c16982c5069a0bcc182928d234e410c3d8870d06d20dac06b82ab039607043ba815f263641f2162c6270d8e1a8c0b382c50b0616ac5098319142d0ca608e848e807b18f43df846f0c0e188c2a5802103a215b42b485730bea14b408e807b091e124c24f90f7069a1a8c2ce863d0c0e008447483c7007a00dc02c8053065246748ca90ed1f763c14066824f18f10ca636381810652083203dc02100f6136a237c46f0f7e3022237c7bf0c4e132423783c323a2066c2c1858710d911be237880b0b061972405ca13094a28423eeca9f11711efe010879188be115c064475d8ada15ac296897c8df716044fc466d9aee123a306c62708de3ccc2c188c889372a7c370446f8b0e16042588a2485070a0c249434f9582160456542d389661604613422f8b5e08ba033c35900cd031e11980a480971c545d840098bfa012c556834f018e0b4c004832708de2baa193c66d171d0026169800900962ab41a78ac1064e17f4237c46f000e23c4433879688df11bc1aa88530fb911be2fe85ab11c10c9e1aa88e311ba2fac37d8be485a7)) (q (ReplayFast.packedGroup 6 0xf2a3c2c7d118311dee04d8a92860b0c145218a35094228a23bcc3d304791dd6098815c8edf055c0ac81688b9b1a1c2e6475d8bfe1ef2397cc43183a000204cc72f01311d364b68bc48e8b17fc7b347078b6e250a380c36106691bee8d583f123591b2625189a488e31b2423846d187da45f2364c6c91e120fd48d546c987f60fb478546c7a3820fb48d946bf8ac2166408386cd016d1a8e8e291b907ea3c522a7c54f0a9a44aa1d3c5eb0bd20e9a34dc63b2019041e0838355165e2df206ec0dd05351a1e1d783ad183119be59f835106a62cb2331d2bd09d10b4e31d82d28cbb17fc95a45918b22241c49e84a11231196601091f28c230eb460945df8c7630ea2e4d1ed0c22458a042c0851cc10dc62e483711042177a2c4d17b2112458c8e090210b123f420b4c8150ce100468e080111de90216042824102d10b8e74d82e31dc11126224902e8caf195c2a785512331195e88e854d224d18be991838c86eb0dd413486c88c5b18b43fa8ec9048a438a316d113100e4332224c9210891057e51f815f144d189e8638f9704ee440a308c59523e918362f186bf07de164a2fec28524a117ce01d80390001178e7978eef0b2a3cda2efc3711ce117668fb91650b2a47ba2c9d1e923b616548b04397a332449c2a891a8856b18ec27782b4823f11ac08f839709cd163606085a70b17002459d45879eb20a8a2c1c093011e0a822acc5250b7215622c0c5b31c5d15ee22c80488aeb165c0244293933e268c1e98994823b0a4c57984a915ed046e08d83411f4a15d408e446f8e9a11ba2bac2db04ce04b4924411f88d63bec1184117823e045c45f4573939e0844529452d87de3c1a27dc3e3073e1232272c63d11a102a605487ee83e703340f9430187321b420bcc03102f103fe18080fe809b4cb400d92d30c8a190c31e863b009a013c61044b180562f8a0c3c3f51289025e15c809681af035c0c344af8fda32d2255d3490cad121640288c289074d2445b4471a36e3c4c1f791b088df1c1c5dc4209a556082207ac16501ea058a1f2c3bb26ed00261a7800887430d4c4e641b380b606ca1c8c4fd23410a962ce84e4853f17942f94169982a342c0b49058850734547c94281a58637b420941af8b72030209fc7970f521c046e0406b8b5e169c55140098012178a025c2570501003609f829a80130024237804b09ea0034303930e801301ac313803d08de012c27a800d004200242da82e1050605c4457849f155a184410a8cc480970034025852708de0b840108ee510e216d40b883e500d603042d387fe81b7036c14f407b895634aa025c03d08de01ac00681af0c4e16cc00483410c7a0a3c03d8803009501ee308806b001a00f431385b308de00241a0863d051e17f431585b70b7e1dec03d87e52402472a0d7c6270b6600241a0863d051e17f45aa8b5713022d4c2d28797240206bc59e81cf054906be791862a801b01ac0d7845327023adc1d48627009200f400683a1072216dc2fe8797240248a456843a1807a0e82006c1af00d611bc2298eb7075216c4303803d0bfa11c42788d0709061e5c37780c114aa003456044838c4e01241d0c5fd074111c603587ff08a716bc2d38a848743299c41e8980870f11c43cb404b8bfa17641a9804b0b06285c38a8954809726640258bf0835f1de4035c46f004212142d9806b09e206bc17081710506114a0d7c46f090a01ac2c0860709e24c3c2c38387035e16346d8406b890a16cc2378021095e149c9c082e102e23b9403583a1101e00f430583410c4e0c7c010811d26ba3724070849f24e21e149008f230042120c439897d0ad9120e1a08361116d0e8624284af00d60b8423785271dca0084438938125c20e842df803d0b6e16cc0b882e10b0e008408e8483112e0324255c0df053d120e328848f093e120a1d0c03d074101ae242858700d612ac2598a2c895f16042c38387147a18442599374890b121475b83a90c4e01242c385fd095e12ac4e0883d12ad12be9c08eb7007a24bc1c844a58e66086a24ec555030112162c0858713b511be23789d30b0e2b8a237c46f09621294572446f88de3adc1d480c10b4e21aa241c9e3171101ae1a2806a88e348046a54387807a27ac2c38b5480d716cc010862b08e20b24035876b070d08ce293802102e2150c9928233025d019e302853f00cd0f461a482b4861f0404187436f8a4e3fec1ca9324825f0ee409743038b6a162a0b0c2ef06060582097c52707820f42030c441088a358a01ec06108b2018401e85b1004204bc278817105060dbc170845390e20f9608e871c8507006c1e082830a590dbe0308627007a01242d8812f09e20dbc1f283a926ee155414143e58bfa0f94316883d1c1a26fa141c1710c0a00842a185f50bde17a4141436f8b6205c43118eb72702149c422412f80c200f409785b108ae0dbc3dd442585c2177c2a4436f80c2115c1b78021112d04be01e80211d6e149c09783951ac616fc22f80c887cb17f42c3857b138e20f44ae436f807a30d41b783e5101615f457643e58b0e15ec2558a308713008441a88bf0a850dbe9b688b883ff0eec25f81fe86b3105c14f4323842a22e2182c29306090c4620d91ea8227044c6754061869e0182186c4050dca3fea185c5b1125210046b14293895e29a210ac5a7018104be2d8907b13861512033c4830bf5) (q (ReplayFast.packedGroup 6 0x4ce0b18511224503d60b1851522450336022911b017f00e40a7840d026a051c09d40b9a1360f0a022c045019a033c05f8ed2808b058c0229121017240dc0a781890a0a3b4c28d909503aa1aec33b93bd224902e609c8045808a40dc05c80f501e741bc0b1850507f2112c33c86bd038a04cc84a40b9885a447c89184df02dd0116022849701e501160b1818901721c5c02280f3a23a10b4961911e817306240b1850524861af407981d520de066484a4045871e0fac02285051b520f5424c9123017210f488f8515224e42540ea8c530d764c5c2e180f3221a41bc13a82872205047608e8898827304e489041639812448a09dc0c502c503d609a8ed281d710b47cb40d787e6125c20f844a819724e488e40bf828e425201cc0eb01be03948868f971da600e422d855e807303947698039019624e405f40cb9da644741fa9124817f446c1fd912480c70ff4892403991f2039401c828101d6039440b80eb221a037c7cb80e51da619d4340803911f203a484a80f500c6440c0f99123031206341e6906e80c7030c9a88ded1dae21e488d819b0b6a323201cc0df1f2e447c01c911d017e100403140bfa23e00e405f911c807319cc3888039224e24c42a586d8817f23e40728ed301d6443422d845f224200e48938e1515ca158c31b8a170952287a031c42d2235010e09d91228073039476980df1f2e00e406580bf00861f2403c8043223a10f489180eb221a0aac0728ed300c6037c7cb808701d24254065867301ae1c3c0df906e8087010c89080bf2236037c7cb84070d1a0736216911e8087448c06580eb01ca037c7cb80e9212a02fc88d8ed300720fe433080430cea1a0488680d720de06340f9809d220609c492840d78cea1a0433980bf223603ac88682ab01ca3b4c03180df1f2e021c07490950196073406b870f2232070481b842d223e137c1ec92bb031207cc1999102839b10f421d911d1ec6447a021c6750d0244348638225008640142168189031a447c83780f7079a448a05fc0eb221a0aac0728ed300c6037c7cb8039010e03a484a80cb1b5236ac49c911d087a23e489083f30cc219cc33a867b01ae1c3c34086e9223206fc0e0912320de40dc05f90c7008609e40e688db057d02fe07280e902ca03f407280e9017e27dc07f830707020e6c100923b0f16137475348f9a24614449c447338e6608d247bc4a3207523d62788dee91e311442e0462d8fea18aa08bc117009109fe1a8827e847f08fc31648eba0ea332a473d2791221239622180c8918717fc46148e3899613f2361c9e1178e299205ec6c30179177e31e808301860d8c2ef48e188d22e7246ed2af117f149c30f8e4f264922de5d081ea8f971f2c023488f863a1122415c2d50ed1207e31186050c7a04bc16a8ba2901b17fc57547ff89821a3a242c21909091f2e18f81e50fc91d1e5618acf0e8e2b120edc1db15a11a5e10c8217006919c61a587f3067905a62d886cc808320340b48671103e010434b88e68d9b484c95e42519ad21b341288249221d1b3677982471da90a7e507835113fd02160428a4d143e257c3668a34810b02144bd400d8fca0d14006411996be0464177829e8ae715cc56d46dba142091c84b45358a6a474a314c8b713a10cc61f1837086071f2c1f683fb1d69092e0bd869b0bca0cea122c35d014d061e06a82a7030d040e1988102847f0c0c122824b047e1b6c24b8e8c84973b1c24b8e8a848b18a41258245111d0c0e1818497206620ac748427f857a09fa3e5d0af07ea3aca349c63d06ba029c20a827b0fda1a4a3c6cf6525791cbe05191c28e3b44bc788824923851a7635c84908d1705fc60484e886071b6c87042ad88a21a2a114c2bd045d044e2da86231252434c293830d02260c0a0f8c1f1055a08a208bc3bb022e150a1bcc72f0f1a0fac3e540db868a0de4006c0db00190c3e18785fa885f155445f412d8d3a04b438e437f8b6218141bf863b0ffd009e2d8887f004e05c4217483f8c463adc9c0836f00be20fa468c60115c5232609292b10a85130e26187ae895b12b484744f989f2045a461c60115f122e620d8fca90cb106c87d45398bfe26da0b5c35110ca05ac29c48b784222952457c16b1629226e7b284288bab0ec444d447f8baa11fa1b4c369199522ae232861907c1226e256861307a6343a44ccb1d1fc22bfa41cc3b3107122162818c6f019121c61338e4290db4adc060486b8bce4412433c03322151e262d6878890cb05ac9b445579f3a155c7e44853a36e155c89845f183ce1f92018c0310301037606e85f088ff0ecc23f48458136209a41ec09b08363f3241cc3af17b9156e290855a856f15e415b411f89da047a3dcc7b9251d08ce54482329043185447544258b6a109240acca11aa5203e0728d2a8c230ebc308480b803a08e2403c191202d20161a3869a856b0d2415a40dd80aa037232fc347062e197a08bc5f5022e356a3ffc16f03751b3e07c86ce8feb11142e04713897e1c4a3f7cc5502b51fb6083859907a602da06ec26f01b91f462d587d08fbb13ac27147d18b5e27123dfc3ad1a1d142e0498021011e142a3dec41b173d142e00181b90a150b8e1718f128db718a476c823f1ded09fe13f86db23c51e3e0f4815c8747106c1d1455b8c36089c2bc855b1b490b9e11f82e68f13084432e472b88ce1caa1e5c4650942) (ReplayFast.packedGroup 6 0x17c0598891014e348c30285fb002e131418f84bb08b201240af40b38b62017c2a18017097611640b2925726d622442a284c5033200b430280b3014e0124710815b23fa086c07f909b052a0a34144812b01a2002434140ff8a2e005a059c5b100be150c00b84bb08b2151469184c508b2495c0cc802d0c0a15ec71081f702b603fc2fd4085897616c416e860504360d14129405f802e17bc30285f70976116402f8ba30a4e0494059858d002e1314593845915e2005c25d84c501822c5457f8b0b08360eb41e991c680bf00643c840178b62005c0b285e90cd616c400b8165274e116400f852707c600b428e801d09e213cc0cc805f0b1a4ddc20b877d02ba47f411b808480bf16c400b816508b2007c29383e30332086402f837108a6162c57841658dc6151200bc4590b624e9c016851d09e213cc321845f0332181416e80170a8605942d880170a864e9c016851d09e2116492b845f09e6159c16b89ca82cb0f149b5821b0ace05740b281ad063e0bf4178839a802f00b422c8199274e147427885b105ba17a4294852b0cd6149c1f1853f06e22b9428f86cd046e06a45938bef1802106c62885b7002d06b649089bd0c5506a6060860f001207ba0ccc459274e00b42d88605033215149bb85ef0bee17a402987511745066622c805108be020a09ec2431cc904b67c88f9d048239d208cc5a90b1501c61e984a30f7d01be12d827e805b146c016406d807a335a016c51500da16c422c85190d9a0664037802d00e216dc3b580490c0a19142d88373069a04b40d6806d02324c3c1af41198042363c01088370fce253c41e892c80e316c428c86050d9a01bc322802d06e604b422f85c7051a0b3a037c5b10c0a48ac21181bb0b8d00b6037802d03ce077c2d8865108b2066422b816908be01b4096860502324c3c1448c4f027a0bfc038919f0f7a2ea209ec03d23490466928811880df079c0ef85b10ca211640cc812d00de171c2fe828d02331274338406f80da1164016845f025a170c2c685b10da61ccc40b881b0ed500b62d8865108b206640168149027a0df409681530ca2115c22c81ad02d2029c22f8605038a149c75b836f00be24e40fd806f0ad2086c2e1876b02324c3c0d48021079e162423b81cd1e6a0fcc8f241cd8a962b943e182230e310716016813d06fa04b403685b1038a38dc14687f9063d07162d88654805b0524096865108ae11640b485b10bd617a42708de50a86017c1e2802d110901b609685b10c0a115c28d85150a321b3434786390cd617ac2f3886b09c21f143dd85ed0bfa0a345cd855503be01b41a5412d8b6204b42628d50837f184c836412d8b62146428a851b08b204b40ccc2c303310686294854683331b3442f412d8b62077c0cc8459025a060400d82dc819b033458a41998b1a4e0459381df03322c5406085250b72005c58541998a32145422b82a5052e1f720b1cfcf0aca10d20afc49f05aa057c3c387a91a062c2c56781eb15c1057e16a82d10e764d7c24f815f02c6142479588af12f5058e607874682bf11bc33484d115ad03468c2907f215245648b680d11f79053e8ba913b209e42e48db8eeb1e4d051e24f866b17ad04ee0af8a1a8273293c4e641358d863632099c8ed1efa073c2b9410f8be60ba207ac4a10c021e02079d331078503ae2619314819b07b406040cb844e003a05fc05f078e12f43b240b99ffe40241208e86813b17d429f849280fb24a4869822100be248a02ac61f2702015446e406386a641b202ac66b0b624e0475b8527077e100c252856e808b003c021c631072d00ee80a90b103223f1a01cc6db2159004e199826e801f003c07a9094801f015488f9123001e10e488e80130832446a009c055223e003c21b8039085a3e5c04780c8801f010c0e5804502ca003c88d912300aa447c009912717aa03aa009c00f2236448c01c84431146010c02a911f0026109c04780ea8027440c1588055223e16542db8045200a448488d8479224a0fdc009911d0812136c24a8bde802701f42a685bc801f018c0219121001e0fcc065400f81a60114802803b224600e422188a30cc219d4340800f1f2e064404e862700264492007c6750d2a19cc6558045200a00ec01c84431146440c02a911f011e29cc20b889304e2062489383e7001e043a021d123008600e415d40438816015488f80b9223a10e488d84111da6449406988890086195a05cc039089a1444a02401380c6112c34c86730e2202e488685c3224e37b488f8013223a10041ca844126ce489a009c393002502e6138805f04ea360488140558072231a022c0b9223a110405f92450172447402a8133008a058c1cf8d89024102fe22c81628173015488d8045007229bc7cb81cd007201145378f97026644840b18505017240dc24b91230a2a425405f8efd20dd02fe2b881c4817304cc89080552236011409a8ed322460f640794055808a058c2828039082e3e5c02a80bf1da6112c33c86bd2246110c28a9095038a06a4837405592724474099912107e6018a022cdab1b52058c0228f97007201544254063a5563b4a022c06320de06840668ed3008a446c0b184f31b5604e48908489081602e209cc091031200e449c911d07e6112c33a86812246110c4518427220607cc886406381ea42540668ed302c614140e286bb0cee112c09980632241))))) (q (q (q (ReplayFast.packedGroup 6 0xbb427e428785da13f4143808d010e00147e542fd8bfe4a02002c2fd19720d242d9832103f20c0c19180050b4e16ac4a04005860e0012191ccb9064216cc0508089011a022c14390790516354416e840b1fe50c1e2ff808d010e0c1c4c488f2860f0224046808709a61cfc38f8737086635041d98900800b022448f800511f50c0e1a485b303f20bf465c8321060e0c0c19188f30c021e5c2d389268647211c044808d09a61d043d787430df2022c6978d4b114a21ec9bc862124f62282183c089011a022c467891b15922bdc78c8d2e8607022404586ef0606233469788ac86071ce4044808d09a50bfe2d384d485fb069c17e40b589e602d417ecd6719724e4431e826f197202340458dd10d42375205ac1b508b21314423884d103a021c00b88630d1e21a42908577016a1fc20dac1b510ea0a562628fae84eb4b4c65c41b5836a0a5443a82fd1f5e130447984c711be09d448442fd9f5e1304263831d05fa1cf43988857109a214447b888710d10bf6044808d19322f0c477429580aa24ea0dac87500aa0a540da42f189de13b43e74295867e21bc6fd8faf10a2131c42b8275109906d61788841036a023404592a7018106d60da8dad011a030441d8355273210841108868836b0bf431d85a3153e0b2493583451b5a06d4137801d05ae2e9414a41b585920d1496b81b485fb168c17e82c905c21b34212826f0f461d9a17ec81d0b520302178c603068e21bc34d42ed89de18ec6b342e999821f02122c63d04890b964ce8b59176e0bec5fb42d9822a0572018c48300620ce216bd2ff054500362d982c900190b0e438820c849f14842bc8788827b089c89c412d825a04f473182491f0d04f6127813c857f11343b142bb8c3218744f642b187c64ac47c441fd854601440fe404d883a01342ef42ab868a3ee2152c5ff13b509fe13f89e8852f09c40f8429393420a4c4d189830ab6258a14ac3630fc90a262538780850f18f46b3859d09de4962037c5a900dd0a16110862c8503128493c427f93ca073c4a940ff860603fa035d28900d627344e784c113a603ac26389d080d7131c2d8831d098218d4224806a84eb0eb48a6424185b21202063c52f018d08f60a8876e8467188c11940698b5e01a2110c5b10441089644184da83df182c01e81ee84433adc9c08221072a22fa111c525115508065b68353179907ce3b481e7850a077e3fa85c6839b11740e641d5888a07d20e6c62b088a248406441c580aa07120bac3170891015603f888f00a901fe06085a700fe162c58e407f80fe2c64347849f02ea2ba406085a7039a2bdc7789392839b01fc3ff8b1882eb01fc58c8811038901fe0ba81cd007a2c744ec857f00fe2ba20e6c175039a2c7456c8ab506a6186c6a587a90f561c9c375874f13b215fc2bc8227152a2ba458b82e50bae1ee493d8b0315ee17a483d83a91222030424b85b90ab907362be89d882eb05d40e2c58d163906a61a6882a82eb4a240ba8ae916060f4c55a854b19be06a44ec417595b201fc4ec8ab50233017c06040678b4e4a7202ac119163a05d458c81c500ce17fc02a8b16838b04649858b1c80cf05d458c8119163a1a3c03384c115ed019e0338ac90fc62ad406081751632297412d8119163a2c0c232861d00aa2c5c29187550de63042033c1751632071458b8eb70752046458e85b10a4e059443093810c7a1a3c24f861f14ba03042d486030aaa1fcc95788a700ce118c6a48af6838b08340ba8b1914ba25cc04d853102322c7430f89d9245a08740e283af0b0a3e443ea90f482eb152c0608a5d13b20754574857f03be16c40e68ac904b6079c0b883e316060f4c8b0817504d9079e060852514ba16a457b86010b72336a0e6c5b113b22ba42bf820d0399077e4ec81d515d215fc0608b171efa4ada0eac9d90182075458b8f7d0af24ada0eac119163a030452e85a90f722bdc30086d6839b2ba452e89730136152c58188c907a631d47e441c5a4f62ba208bc5b1022d046652e8119018106ee310928e835b0b7402c83d6835308ec11e41998d1e061e2d88eb70442100c1ca88bf21a501ee1a282c900f5057e2ab8fd482571dec4d441259c620fbc71440ffa17242cc1f78eba819b2c540668b0a81af148c3ae40d1856e1bfc86540cd9f06030200bc459002e05a427585b1010a13843328894816746ec8b78f0f236644b421c8186814f46f48248f131f8646dc06b91c0810b11ac691405f8b7215643909228805b476421d91e6802f005c016849f064500b602f85e70b6217a400b84bb08b2150c9b58165005a0214262831f0bda348c6ee8043a1860334593402d802e131422c805f014e01242f385ed0b6212ec6918ddd0bd215142a1925726d606640168605046e010c36c8c89030202cc710815b025626d47d6826f12f603fc004909b051a0342059c01708b2017c25d806d8b6201ae2f4938c8087029c22c800f002e131402f85e70bda16c425d8d231bba17a42a2854302ca0f141ca8609093e18142e385170086194c593828d00d601b2053c0170976131422c85b100be17a42a2854324ae066401680491c4204c40ad405f88b216c400b84bb005a017c2a2854302ca4dac1e280a7016640bc95740b3810a0c5c05e40a7802e11642d8805f0166029c25d8d23098a06649d3842b0c0a17ec176831e814f005c25d84590b62) (ReplayFast.packedGroup 6 0x4a24032802709d205f41998697054232242a44065868217dc7d285f5009206942cb40278c0a4c3c1a085f71f4a005c032802709ed01962f4863d0c0a149c2fa81a1017601041b0928901860d34294801707c6040424f84c900ca43dc04441018082030c00b81e90c0a4c3c1b085290bee16d422285c702020bd408d84f68343149c1a085f70b823e942da88970b8d05ae00b81ef0389052e30981c512f62b8456781af0a6503b636981e902b501f6253838280cb170c2da8065002e34aa032c0271512227a023c60509ee4c3a01ec5b7008e00f43cc404780822bfc5678b1512f605ac570404182ea019414285b50c0a0d1403e862b059201940248425051609ac32984450e66005c0e28047124209c431684f7104611842938eb708ee05c424587e501ca4c9434b834d0c1203b402089d113c212cc83b407d82960196490859708ba0754315404792420c9c2da801700f6112418b804706ee18ac2da82b5000e005c03e81a72702015c0d08f590bea11cc2a3813100c9069e0238c950c56001c49080170b6a086410b86f10342149c2df88910f6506860238c9511e2428c27440479242005c023859702d218ac239843f034e13a2023c047062e068403ec0070b6a01f431641a18b6a0b2400b87cb1a55052e00b85b500f505162c68b2681ff2b7400b80ff196601fa07fc017057201fc12f897681d700b41d485b1020204ec00b80ff13a2278c2728343045a1c0416885ed0cd6127c0a582770e56186c1f08525141a28cc0758a4081ff16c4080813b22a616c4080857f04ba068466f823b002e13bc27e85c30e9500b62d881010276337c11d80170a92150c9a585ef0bee17a431a866b034205140ab865109de396c19a816909fa166408380b713c603fc1e9857f0b8610c40e18f270d4e00b4306913b052e458209dccdf0476005c13d827d13a211c42e1843107521a8c190813b050f153c429427d8476005c13e84ef09fa1c7213ec27b034316c41e8832f0341002e1a0863d00163ee2065c31f019509de00b89e700d627a2111c779176a088c5d541ef80d627520d0c4310b8d052e00b8af700d62882087c3b90341040634481ab0a9103e62d88545002e1a2440740e783de0302056c6050d9d01960568a2a800b001403240db800a199a063c52720f609f41df80c72702086c311827727020c340fb802104fa358c29383b7077e22a46ee8541018e0e2430280f90e06039c082854b01b60d0419d8cd30d960a2c8b58f05232a043c8ce40db876e09dc01083bf1152188c302852704fa031c9c0830d03ee37742a0838902020c3c07c814b081e0d7c0ee80da84fb0f7419482778a4e39b4293827d014a465c18583e90a961b9478384451d6e4d148cf89310e3619f413b808f08963ef213bc27d232e0fa42a5830b088a3adc9a2919f12621c5c92183bf076e149c0638e050c0a20d413b88c084fb149c200907a84ef0b7c0768101020a4114354907e838f071c1064275a32214b48cb40cb81962c9a0fecb6f16c6129c5ac41a788a214020cfc3af033d06567ac81fc831f12e47d74181986e1f7c5e441798b62052a04bc88d012e09dc86e40c581ca4694041801f018a26348cb40c59eb20314041801b009e05e40c090132322065424f847907d61f345714179a02646447de8189031e05e20c0c083003e110c0c09245232d05e683f83cd02f1060606291910302065619b91a28303127c1f586390b1a26720bcc42d233d032e5b180cb146905ce9688181003600c2046cd5500cd022e4bd809b14c902263a58b26810f135c2ce400b802e13da002c58d02e6001440e87f1034e0224043800b032a1acc385938a8017069c43a81cf00aa002c108801710c5002e15e8087011609f412b870904ea002c41d400590ea001402a81790112023404582870ee21d0474b801705fe05e4046808b213e247a143c87502f20a1c74b8017011202340458d410b42247c4348c990c3e319c47d428790ea02340458741002e0a1c2d0831310d10a1e17e8940800b00143e08179011202340b98cc10d5a1ce4269885a84eb4a2443a41d38bfe074a0dac4eb117505e60608179036a09d4044808b108234bc42342758dea1bdc39b86b31a8200140da884705d2218c120c0170389069e00287c082f305cc1a08875000a09d40bc87e11f7213ac2768935120233043578913094234620bcc34102f221d400282751f7213ac02a4179800a0d0443a8275011a022c2d381790fa63ee497882f110d2128468c8727214e2d6c1d48eb70fb105e6046808b19821ac435a8737050d05ce0da8846800b001443a40b582f215d2002c1b5016a00141068172834b05dc1204173908e06940b98841063602341af8351230106960b9800501120234043824506ba0bb4181887b06a642047e08e0f034a069c046808b213622cc54f903911790c0e0b982ed06ba0914044808d010e0d448408fc11c1e06940d38089011634bc37c863f0b4622ea176c089113a22049c3936f099d05ce9aa808b02e60bb444e830306ba21ec1a9915c86070c6c8ab42ed8116022417686150656211a176c8cb000a022c181808905da34ba181c089011620a4412832b0c2a20b2176c6f50e6e1be4489808d011616a4143c59f0b9618fa0b9c9c9000b05cc043800501160c0c7d34173850e0bb40b98303000a02240438f728607)) (q (ReplayFast.packedGroup 6 0x26c36f882713a1018e32780470c8219347dc805915a2295406089d100c62bac108806f1581018e326864f008e1904998405980c627440328aed0c9e193432080470af20162032c961008d018e023802515d6193432082ab0c52087418e90ee80b34cc457540478b1a2bc2021c159018900f62518a98806f15e403b4029911a025c1398faa804b00a492e802527320c740368634805300942188028805b1c645838287101100a694481990b62077a012c0170b6201040058029004a17bc2f4852707a218d40bc831b24f6011c29f835b005a0892012c0290bd219ac31a815704e2005c0208241005217bc2f4866b0c6a016401b84f7001616d445d803d004a17dc302889b02b205e41708527046e010c16585c3051a0a442a487c7025a24e42059257019e4a24230818502620d6c21b8e5b1902028c2ec914703e24592021c041048200a42f4866b0c6a0164005803d02b20b84293823703721e8c944835b0085016601485e90649011e2da854905c20d2440981ac807b14dc01e40378b6a0ad402380291bf6002c0bc92d90b8617a41708527046e17d40208025006e024493d85bb0e9603fa023c0290bde17a42fb85f50c0a1944012878d09c1010e31a866b093e4a24021806b0112278c2868956808708f42b082508053010c2da854500520a3494485c7088a08842e040438b6a1514014828d0b8e16dc46b92ab1272002c02083a904820b843dc840b0d1e19ac11b862106ba05a403240298b6a010446b800b0052010c023805924f61b142cb81690bd6005c20592ab08ba018c01284e880c7315407b878e80b3005c042889124ae1a2a023c0430052005c27b85b5251202f445d40438b6a010c4358324808716d446b84870d1e00a400587b92556122c15882e1046e19ac3108041082e05e41ae8dfb002e4a2c0b986bf001601041ae801709fa3da438e89508053002c00b88d700864a242da81f9008213f40b4824521360164023806300520c9a032c065020e09444ea406586ba019412880750942274a03ac0b32381019633784a106d1018e46b83b70d1e01041ae85b502ca0904170859707124904098808f03c2196495580a7020e128433740478d1e011a02cd289098e061c023c8d7255601041ae85b5002e05e411280eb016e04ea021d32914f100f624f806b011228cc4ab85a71df1009e2c6800b0082005c0138043004a002c17085b50c0a149c75b80e70c46059402380a50ad60dbc20284030b7e2a247818063007a01642fc81d7012213a2031c5b515120fa400b82710312018c04780210b222dda031c8b50225011e02085b505c2002c0128043008e188c2938eb70c0a0bbc179806308aa2a240328075111602d203acd7d0bf60f3c19340658016010c0738eb70b6a149c0b2862305c2181402c803d1272358a031c04705f20bcc17793810dca149c1378eb702ca188c07382df002e1814024805915e2018c215823309922f5c056815d0aca0c640e840638c0a09742fd83012386459482a8f3520460a7c15781c901de01d406d8437124a488c8f2843923dd016643b8702808f149c0b2862327023adc00b80c706de012437291a503ee031c31185270c0a008411984c917ae02b40b087030721010e020800b063e1634012835d1656460a01bc663242613a2013c14b164d002e0058025802e3022005c0410016235c0138037004a0dbc2f6861f0c460f7c18f800f0b1a0d047d2856d0b7e225c8d289e1048e45aa012c00b004e00dc46b83a90b6a15141a0863d0082005c13888c900861634023805902e2019499881e72556089419a833926960b442f68dc90c6a19ac0a3815102ae0094031816b228e089c3bf4063a69603fc09d884f0efd00969a5802513ba03fc0c4813b201e018c05c8f9b0f4a3b7a05cc2491ce63a6447f8e8680c744e41248f24804b4d2c15c80170b1a01940b5857f15ca2ab4113822300c642648038ed9004a3e62031c6190a9a018a032c31f09922f5c5b48b2680b30d042da81650a8a079c241404780820d84021c0270016235c2da85450c7a005c30282d50086011c0b8839907364c044da82f70092132409080e0808f0b5429d85b502ca235c2a283410c7a010400b86050d2e011c19d8177020a03f407b847b01da0b2c1ac40478b6a079c2a2404385aa16d400581f30a8900de170823705c208d42da816511ae0b8429d881e804f002c46b83b70b6a15141a08041004e121419387db06c1009e013800b002e21fc023402780820acc193400b8b6a17dc29380270ed2079c01380650a4e17dc01b858d1f420d047d2859702fa0f940058042806f17dc293802700ca090402085e90a5218f430285f50ed202ec2c68059251218d433581590b6a079c2a4815702a2130413882dd082e00dc0b587c7025a1cbc05c81910201016602083e305c2005c2da8531019608642a48053078201642648bd723e63cc442a816281972c9c1f1834109560c5418f80cb15160b92032c5f7004e3e840b383411f4a149c29485e90bea18f41708041002e16d43028271031234741ed8177006e0864050859709f2152405d8049075203cc02992890cd6067424f806502022bdc1ff874d273a1c92080c101013e0d4c13b410181121f1c0d1812c80cb0194024408980d6280a032c72f02d5009e02081a106c2030c1a085f71f4a14a42fa859d0b6a) (q (ReplayFast.packedGroup 6 0x1d047c141a59f06058a070c1a302c102ce013924b018206842d280b302c203840a881a39002052a070c027249603040b087290b1e0022066c0090182033439f87410c2a106c39b87af0cb636e42cf4027804e0d2407041a18b1a2c8a0cec58d0d55022e2c6808a833316340fe40cd8b1a0332095c58d0255061e2c686c2830b163434841818b1a29fa0bcc58d267905de2c6887682e7163425a416b8b1a12da0b4c58d1819058e2c68c2a82c3163458541578b1a2f3a0a8c58d15c1052e2c68ace828f163455e413b8b1a2bfa09ac58d151904b62c68b96824b163453641218b1a263a08dc58d1469044e2c68a64822316344bd410b8b1a2782082c58d135104062c6898681ff163451440fd8b1a2692078c58d01e103ce10488f481e3010480c40ef8aee0032076c58d203103ae2c6801707662c8a073c46b001102e605c905281c700340a8804307c609d202dc3bb20f6016c21740e19206045a06dc3310019036695e8c0916e9033e4188008816702cc19040cb89c20022063c231001102f616f83b30cdd02ee5b88d4b17a102e685e867f1fa102d61dc862e81670d1c31e82c903ba197c7ad40ad8b1a1732054c4a30019025e1d6800c81270ebc006400180020b4a046c0010f25022600087b6810b000453b40778002295a03ac00104a501ce0008b6680df0004683406380021a1202ac2cd1189014600b80a880130154004805100c500260378063156604340048ac70a721ea40f58b008013071400484e515ea2c041408b5a80df275c037805f018101be588806306260304031868f0c3e0d9403f927b098200345808af50b0a0f2a02fc57900bd01ae1d7806e8013002400b8b0f00120154035858d0bfe2c540868387156501be22c800c80d71634004806b004a16ac587406b8b5601aa036c3b1001901ae00b8c3880cb0004987400980122acc02a81c505f625c2004c009004a2c3c0e2862104b24c2c93d8af516222c042ea800c8013002402ac05515ad00260e2806b0b1a26b40048b9f00aa0a7461f800b153616a4032406b8b1a30e461f829d135a16948ad406594760602004c971162a073c00485da80ab0154031c58d162901567d784c52732003492e831d00aa2c0457a8025110e2c3c2ea8b1080a30094587402b8bfe16ac0e9921b11b248fc10385d705cd00561d984cc800301ac00080151ca50006031806500de181400085dd002a054c0ac86490a3a1b942c685e10c06181c204856f00562c9c03685790609005603186470c9601bc302821d00a231ac00a82d701b2417c449406f8002018c20880751c9616340328063002a181432586030c8e01cc03a8de71b3200ac12686c3053621cc42e8153062e01bc507407599de000422c86ec80e700042048062805736d472585e10bba180c716856f0055000603180150c96191c0398587000101ce7b880628003018c7ac806300ca05340ac8073001a1634324864b0c06181c0de8075000201dc6ae8ca91b3206443648cee80ef163430286030d85000600a8ce119da09e400040758c062992039c06502a6018a037c0151c26379c1b38d7880cb018c032806f082203c2037ce0300ca180c006860700de37dc1f8807280df0194301800d0c0e01bc6fa83f700e713246fe406f80c61814303879c80cb1814301860708b2003470183c31bea0024343406380c61164604806480c7018c039807480c701bc0318075801a18143018607108631fc2c6868680df01bc64580650a2226e2037c06500e601bc2268e7680e70034302860707860dec03286030a221322037c6050c0e0f0c006807500dd01960398c8f1ca60034302860707f60192039c34f1ca501ae00a86470b8d01961e18e2480c71104006892500e900ae2a88b26802b170c0158065001a181430180150152324c07181ab010638a400f83e31c620fac4248e4a802b00ac03286050c061b040318c930012005410e86c318d1018e0718c3c8057018c01580650bc217744be8cdf088200cc00a85c30ad608d4218858d00d5018e032800d0c0a181c1e1807300c6049203ac3fd07f238a2037ce2307f6392a031c0630222320a031c3ed07ea31fa015c64b0bca3e940478019012600ac7578d3702160c5c00c80930056023c757858d00c501b6141878480d70c5c163806280cb163422c8605002a087430186c31812366a031c6050c06087409a404d811a4da2023c211045100360068aed008e0c4c02640598c0201aa026c04700aa0164023802515d617fc026868f093e1e0202cc06510050136576800d808e009406080590b4e16e4031804d0c262bac40680b1254a09541a6800c80b30304023802515d601b44e885790ebe01642ac8aac80db011c012853915d501663098063008e0094575880d0a4206bc06085a519b601b49528255035101360d78063009a011c0128aeb13a215e43098047004a20345758059069207e40608ae70b4a01bc03a806d03ba40ba03ac047004a2bac02c860314ee13940cf820a80df0c6c023406d83b64a92026caad018201344e8804715a2017c012857915d5013602c854b047627440238603100a03045568ae7044e013446988d103d901ae23387ac80c7011c012806280cb00940234059808e009402c8aed0b66018e52a8aeb049e274202cc0470d1e180c0128aeb0b66018c24f81c700b22b4452a896b03a6) (ReplayFast.packedGroup 6 0xc409d80c1001606842918fad02ce0132016c015068218f42d980770586030400581a10a46169420a82130b3a0e941ce84ff25e23e847d681450bda051c96f86170e0d00763008b71153a2f441a987ea8027470424b90488007004c3fa8013015e4a24001801d08b208ec604874a803b03949448013000600ec31c814d255619ac2f58491007202bc0168025001a020c3698f5902a6007400d8239008a15fc36a815f00e20d8401f80a1007a34743bb4071847200342bf815f0daa19ac2f58491004a01d40508309007b00342bf8071007a0a4c0c883530272400201ec03d12de0eb440340758cd617ac24880251186182416785c70b464d02038cad3007a2b52022d2890026000c01d8639029a4aac33585eb092200944618609007200b43e89341001a19ac3048025008a2b4c0388ad4808b0d4c15489ea807702bc072841102b2020c405804480271a3c0ac8886800700e40018a0b005a271c94489ed06a6009452285ad0bfe2c1c15d9340800702bc01c802d25124aac01280e5160e00ec22c8357001a020c36984c5003a013c3b08a61000600fc0098bd106a62dc2009c00d0b0a20e410890f4800719ac2f6802506ba0b3c162920f0026000c7c785850946305a01fc0cd238246dc1f591b080772c1c955802500760034208927b0eda17ac0a68491118600fc2d58afb25f6071201dc0af25124aac01280e507d2020c369801d009e08e401d81590d3a230c01f8585038a129c144853521fd00fe0128b1e80770fa40628075001d00e60169289255603947d7841102b2003404186d31eb21314443801d015e08e401c8043001e00ec0228b07007e01d635b824307da43a201fc9fb147e27b41aa807c8077127c01285b70b8609b42578029007615dc4e2403b960e23ac51f40399f5e056494480e50822020c00e8887047202bc01286d302aa4aac19f838b070a170c1a684c5098200340218045160e01f430886b7147d00b600c844902b23eba00cd2ab251200b42088159110e02bc2d9823b01ca1b4c00c83411eb20a8c2e1863d00ea0d84260804501660204583402d81ca18e40a692ab0cd617ac24892890b661a3c11d80af003201941a0863d004a054c0a08039001a020c7ac8195003e0ae42e18087007634f41b0802d007e002406c808f15aa2c1c4b781c504be0aa4256408f8d1e08ec3a58081801a009446182010182129c2d38780807f0034040874b0402030425383108077143c0da80fb001200fc0408469001a0de40b3874b0182106c904803b0e8220e43d780ba81032c1c628841b018100fe4b7874b136626c441c803e80734a24072868f0cd64aac00c80af00ca11540408361068217b47d2833503ea099c04383a70069006600c84110c7205040a9866b0102116495585eb029a124494485b30d1e08ec204835d04e2009404780b100ae02e41a48c090b8e16dc3358609004a1c6456a81c50072255c29989f4807300e40e7899f134e0ecc8d740b18b6600642088639028202040a692ab0cd617ac24892890d1e102422c835d004a1fa469d81f909fa02c48e18719160e27542bc8b0481630264083866f13c602dc09484a10af247ca047c019082218e40a0815301ca0534204845925124aac2e180b1011e0c9a058c66b0bd61244347823b06ba09c401280b9005a3a7c05840b98132041c33789e3016e04a4250857923a6408405e80b8816323940164019a5124aac01280e501061b4c7ac801d0032007c027869f0162170c13080df0d3a034206fc56d06ba010c0ac80b30cae02da068c2610ada0d7431c80a1028215b4213802c819b1bec1fb86c68167003402181590da245fa058c5b30455028600681070fda19bc0c181288113068429081870cb9021e043816e80ff15e4068407b8ff6036a00ac01500fe0d34020800b01da06842ff803124de2b5200ac00b01da01041a085b30162005414d82b901650056020834d00fe083c060800b01da022405883410b66092c03d8103002901ee020834d00fe083c060800b01da0224058807b0676033405081b28113068486183c90111033600582db043d0056060800b0342148c076820f01620d049248167019a002400a81688167430c059408981122bda058c00b01da0104005924b01620ae4059c34d24360542058c0c10666095403f800b034202cc00480b1213e16dc20a84db1b7902ce00581a101820954419408995a61c5407e407f868201041b082d508f901ee03d804103960d3400581a12496054406085a50f2901ee020835e80af16cc0ec4041808224843c84041800e01040e680ad03420b242d980c101e2148c315807b1a5616dc12a80df0b361fdc02b400782ea001c278808906c617c2003c0b3069a07341a282c9008216cc1b18089000e065403f80df01d2015c16b8c5b190a173c098811f02b901fe16481cd00fd047e24f907681671f940e681e5059201fe2d98d2a804f0a24006400780620304013924b02ae001c004858f02c500c61b2807f004e492c06081a10b4a02cc1b28031001a0a240d240318182009c92581a10b4a02cc36e87370c7e1ad41a085810a4612fc08f80090062485c00e801f077a118c389411f9a8a21e4084811f02ce064c08841a595aa04160b1915b020900c606086e70e820d0400481a503522b5408280670e2a09541a68030835300240d3c0c10dce)))) (q (q (ReplayFast.packedGroup 6 0x12e014802f249601cc02a4029805e0054003818700960024039806f0c4600a415c88150182492c117920d04b60482014c009005e0054003821d009601bc311831718ea00a475889c880ab05840a58821028d012e00a8007005e061c0d080c10a460324925807300de060469386dd014a10b40254049805e068408580810126035a017c0090b6200540039381151e20fc0248eb70faa149c0b287330aaa086c1b7838d005e17ac2df934500b6238c045805480e70054003817880df0054003811280cf024c3a2405b807603a2004c04100ce0054042800901064abc812805b00de1224071406f80ce005c00a8083204a002402d800b021641342d88757005e4abc1f181451812361c0638073062e01ba041c067002a0f9402485b1021e0f8c0048017028a1e6c0b08077010601d40e24083822616bc0e2808b197a1e02039c8e3028a08ec0398fcf1f36089c0cc40738256026c03b813c80df46547dd80770255015645c80c080130024812806e8013019c00a85b1010a02d400b83bb02160f0424d8e6d0a56015411b80831a5620bc1ba800880df019c00a85b1010a02d41dd80490aaa216422780f9005e002603380150b62021405a83bb0092005c02a80091a5500be19f806f005e00ea004c25d002a16c40b88017011200ec073800906fe01cc3f740b5802a16c40b88017019e0226060805911c6106c8f74085828a00542d881ff01b101a607380ca80cf005400381450342492c060818500ce0054003808880cf05142bc811b0b721e0a022c035008a0022023c03b01ce03ba00ac015038a04ec10a80f502c10056060813b002e02d400a806902c2119423f81a0802b054400a8047038a430c10a8111039e019a00ac151002a430c10a80b902960d440008017010902e60008113002e0684011807182221b7412b80b8802b054400a804780e2011c861821501c1011e1a180f0802b430c10a8001008e071408881130dc2073c00a404781d60004861813501fa03cc57b80ff002e0684861804681e708543708705039e4e2c07f4047826a2b4c02380fc81e318f484d802281df361c00440e982fe0132004c04d270a0022072d17d001a45fa06bc1a10c66030204dc09b020100be0178a8724a902562b9813902661bf2042c21502264d042e980d7018101c610a803d09ea430c3cb873900e22e1c060407189ea430c3268085007a04b456983512682174490b80c080cf071408e87d68047008c064403f812a013201cc0710a39008e27980010686008c01f80390bf200240269385003e4afc7f14039868611f2011c1610182106c0d085230bfe0d0c01c8bc305a21cfc39b806704aa008a038c45700e1021604280c98002083204dc09b024901a622c8068815b025c6a4406981ca032414a810b002e01040d08187022616b404080ad0a7a1d6439180690221032622b845f11620322072c10901e5018692e928a80a301843ff8050819700ec06540d78342148c2d2924b0eba38fc0ce40618752018405a81a1018203b406b40b58002061a052c75d0a460302030c10b00a22a3c9c092ab01ca018405a856d0b860292030c3c100a200840fd8e4f103e0184097835f1af9029629380a50a250396028801727020f049558041043607ec1c68c090b86353206fc1110116073c65140c580ea23aa028c051028a031406cc087021503160288145077606842bc810a80a3014406280d1081603640e280df05f6300c4a8857912ed037e7d78add0af23ebc4e740d981a2102c7d78025018a014460181c515b60bec4ba40d1818a0144066c003019a03440778a3f160e01d492e8a0b04c6300c4ae40d1804a28f4517807501a2497450440d184c6300c4ad40cd804a0b7c0438081188249743498bd105f641cc4d883211539031612c8025018a3ebc25e80bc818b031402880251806071455b85ff0af209fc31240c580a209645b6802516e217fc05e840b1f5e16ac5a48c0322b6261205dc0e70076123a028c45900a2063c63386090c4202ec00b80bd817a03bc04389ea817b27b40408b708177005c05d80ef010e291c1528a090b4e3efa05dcb1f01022772035c01700d60682059c0010166044c08880170342074c36f80b9908a042a059c001022604440e281cf042a1b8400ac705002901e61f4807881630fa40b940af87d205aa006c3ef001902861f9800c811f0fe400640878afe0032040c585001901f61f5800c80ef0f4c0064075894e0032038c4cb0a05016626584288013138c004404d89ce0022022c17d001100fe0bd8008807b13bc004403b89da002201cc61511c1002e0128116800300040a582150082002c925815106a249bc0b0400b8002002c8618215008203840a8400b802e01040e2814b02ee054408b8111039e002a016c6e1027d00569c5810a801722dc0b040018182002c0d0924b0b4a148c36e8737002a0954000806700110006020802d00160684925811102a216cc1a08001006307140e78624802b010492581a10b4a1b843d48151002a0d0419a82d51a96051a016c04102a216cc00a83410c7a01dc018813b005a1e9c004803906720cd40b382d514b2051a01cc015005a1e9c004804102a20d0431e85b300ee00c409d82c30182002c0d0852304aa00e40a3861706a6016466782d102ce099201cc015005a1e9c004804102a20d0431e85b300ee) (ReplayFast.packedGroup 6 0x6bc58f81af005a00042d585ff0b6e000c48e9302800706bc03940018b6600044ee8b1f010221b41088a60800316cc2d18459160e000446189dd0006007460b40038dce1cb457d8b5b038900060008002805b06bc0168b7116e601045b5801900722d845ae85a701e900b60d78ab90032010401c80c1038a2ac455785a501e900a60078009003f012c2474005826e001200ac14d0009003e0a48004801712844734005807e002c030800500520052002c005001600c401c8143005a07144ea805302450016014800b00c2007c02180b9000e00541528005001e1f4401e805903361b8487387a90272027498a89d480b3139403e80b519be031201ec00700b6002a007c00703ee062413885b3064202bc1e1819b1e02003c0d88058801f3c040fb81890f3e056c0468fb6800b0054021801f000e08ec00781f70312002c10e886704e20c8405780b7033600f4780903f000a281402cc79f1f6d00167809167054e035416086e907c6016403c80c52312462c21c8004802b02e400f8007047601dc10e8867102e002c00380b705960f8c69e801480ef007c11d882e8087002c01c8007018e00a405c800b093e08ec021802d139a01dc0e282fb00e101de4ab895d12b6187403b806d1a1d010e007800b019200b455b80bd00da010c8c88d59105d032611381c500e60bec4bb40c780c2002a062c0e51dfd0256004848e8047008c04a401d80460072061c0230fd900066018000817f0afc00040b99b4e000205bc0bf000102d601189e28133008c04c40b38046041a057cd67000102ae40c8000814f1ee400040a580461582051c0230251027e01180b6813b008c2b9409b98ce0002049c02303c5024653c8000811f49ec000408b8cd60002044c6210001021630f8000810712f4000407f80462b4a03ec02306b901ee0118bca80f3008c1b0407380462b72038c023139d01be0118ada80d7008c555406789720002031c81100010186263800080bb1a94000405b80720f0a02bc4a1156101560118ad480a7008c1d089ce809f008c2a98a5a8007000c4bb404d80f20bac05740278186110c0134049a1fe3b3405090f8807313040004031898a0002012c009256213ea001c0010062011c0018025007227545838b050af200ba01cc001004a071403a80c1018a141c2dc87490a722c7a00dd1e923ea028479b4003800212e400186b91b11000e000804f09e212e428a8039000213c40188047009e369c0868003082e034401288d5047223a44d584b9006602ec073813720223214026805b042a014c2e2801b00924d02029c0010046030427880650d2608e425c828f04d20cb40538049065e164c2e480a10bc5012602481b90741013e102800080971ae4000404980462b5411f89ce808f1ffc0004031800206ec0008023097a002494785eb091a0ea4018868f0f722b6c2d589cf00462b745558c1f00fd00c602380010f722adc2ff803100021ee455b85ff0b561b843d4836d157239ec060404785f6011622c81c4805b00fc557802315a62bcc1a9802d0bfe1dca020c313000100b60168000807f4a2400040338c261854583402380024e640008025000200cc01183c3052a0c74604918e8067008c0cf818a805b009457c4029910e0002013c8c700d1008e92e80008043000401280cd0179005600a918e802f1284583400d802e0034785808f2365003603e800d1e1d005e8d68f09014246aa00acf05001a4652004c00100060004004866b0bd6008400a848b004a188427884f508ba008c00b815d18b604c2011c0011f5e07a2004c0010cd617ac0108009002a009427a84f11f5e235410f928b002d0086000866b0c4217b401d84f509e219447d78021003e4d746e48a8725160b62010c0010006000433586210c3e08ec01d84f509e2000433586211f5e0d74012821d012a238c88090f30146278a00fc0030001006e2ff82a5047e2c1200cc68f0001005e00a84170002194432682a304b2009400a848b002e23a40d58774802f1154328864d0546160c44b4015891a36242488f8d001200040038127007619443268faf00321a3c4718057057221f4335807b0bda1884433809f0002276c152868f00f6219c01980dd13ba16ac0008faf002a07b45064015a60600b44f7400b8c720002004c001003e002434783bd0922013c3fd40098016124402780088017000433684f509e2006c245805300c219ac31087748013000400f805d0d1e036a003c0250003000400381510012005c010800b0046005401d80e70156001c10a8161038a009c94580de8047005401d80e70046002443f83e50a5614a404e9305008a011a005c021002a00ec073802300160022011c091007d00860bc8009002a008c010800b0052010401481a68083008400a80090016005c08240298012005c471808b005233243ea8eb68053051499980c0804700540bb8009002e002c4718e51016500260b08041004603b40148009034101060008113034217fc0768071005100be2d580668053001c0a840098bfe068a003c015000e002427880e7097612346f6804d0122225414c40098082001c00b81a100120304291818700d6022c1d14009836e0052003c015000e00240178049030e0874014804b0c7a030402a807311c6039c280806f0bda17dc03182ac80e72194034406f8ffa0c9a02ad355032d)) (q (ReplayFast.packedGroup 5 0x116404380010012001c08c803f156d002e0058001000e2c140d788ea8017000c000800715f22c1405484a10089000601f80030a620004004800d0102002c00783532452185c3d5874f056e2bec036802a801f00bc55c400d88b2023c304803f038a03042988001001617fc00485a50a46003400783532549003e001800b15722abc01b8ab0801b000c004800d00be015c557400d8006005c57d400b810a023c00180810182067c3194009800e01bc00480730006021400c808f093e002a004c00300de01c403f81af0af200fc03582b70ebe1d4c101400588ca02a40564003808e002422c8009000e02ac03380131b12000c46a8c848007002400680ab002a026c04480050006019c0098d8900a224e411d80790372053c00880a11d360b8c24b89e6801b001c055801500ce004c6c480511272026c04485c30002006a004c013001200e400a80948013003c006800709ca007c00480650039007e01c8024803b00fc01c802100460874024400980720022007c455003a1174006808300120194009848d076a022c2f68089091e19b4053800f022a087411d850b096200d200ec0830012004c24780f7003a00342728a86803b00740348447003e020c20983b52579007e00e80690076259c009801f0072123200fc007202100760138500802717ac01c808a801f00fc03c809311460cf2006c03f001e007c00680a70146017404f85ff0b5606bc3c1400d801a003c00e808300fa141447180bb000a004c00fc00f01060034282801d11c6039c05d805d00fa01540598b07006606bc32d87b10e1a024400a823b06d606fc0e782b904a2255a00ec00f00fa013c04180090116470c2f580510919003e01c808b010a009400485eb091a0034282807d181201448e180b3018601d48f0400d801a0264007801f00ce13c428e801d011617ac0428d890cda030c02890b9036e1e8405284d91f920634842401f801a116404c400f801a02640338028801b011c007807d19be071403380ab001a05b40288f13238202848db400f80fa007c041800908ee022c2f5930d091a00140078051081a47048248f13215a02c406981c10e6a013497b87b4803f01f401680830012004c002801e8027020c004808b0bd612342008051002500b603e80390012022c2f58085091a123c01280510059004e00991b6805b46dc0028012801b05b4006401d80ce24e405f846d1b11000e01c8028800300b430b8001010a0064047849f0072230c001800b06a61d6a005c05500fe01b423280c100e202041d540038002010400c8039010a023c016800300f6015403f80970015000e00c849f06a607141c18b048003) (q (ReplayFast.packedGroup 1 0x11d2002c00100c627740d78459000600044ea89d3038a1284475400180020024002800700c62c7a002c0030002001c57c8b05042a0012004c00b038a) (ReplayFast.packedGroup 0 0xc00380050002274c4ed89d50152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35005 : (runProg 6 (evenMask 217) (s35005,get4 s35005 0) p35005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h47 h63 h64 h76 h79 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35005 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4144 u84 84),(R Z7093 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z5115 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1845 104),(R Z5703 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6560 u28 28) u47 47),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z182 76),Z4319,Z7364,(R u76 Z182 76)⟩,⟨(R Z1101 u30 30),Z5250,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2162 u46 46),Z6000,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3373,(R Z6738 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R Z4575 u117 117),(R (R Z7564 u47 47) u116 116),(R u65 Z428 65)⟩,⟨Z1379,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1379,Z1379⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6170,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3613,(R Z6840 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z647 u79 79),Z4954,(R Z7735 u28 28),(R Z647 u79 79)⟩,⟨Z1649,Z5514,Z1649,Z1649⟩,⟨Z2680,(R Z6344 u116 116),Z2680,Z2680⟩,⟨Z3840,Z6939,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4194,(R Z7168 u116 116),(R u65 Z24 65)⟩,⟨(R Z915 u90 90),(R (R Z5148 u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1908,(R Z5790 u107 107),Z1908,Z1908⟩,⟨(R u121 Z3048 121),Z6608,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z290,Z4375,Z7435,Z290⟩,⟨Z1127,Z5301,Z1127,Z1127⟩,⟨Z2243,Z6040,Z2243,Z2243⟩,⟨Z3428,Z6772,Z3428,Z3428⟩⟩,⟨⟨(R Z491 u90 90),Z4628,(R Z7593 u28 28),(R Z491 u90 90)⟩,⟨Z1447,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z6208,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,Z6863,Z3675,Z3675⟩⟩,⟨⟨Z684,Z5015,(R (R Z7763 u28 28) u47 47),Z684⟩,⟨(R u65 Z1701 65),Z5570,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2745 u61 61),Z6398,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3878,Z6973,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4259 u26 26) u90 90),(R Z7251 u28 28),(R u1 Z40 1)⟩,⟨Z973,(R (R Z5174 u84 84) u117 117),Z973,Z973⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5838,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3197 126),(R Z6666 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4414,(R Z7488 u116 116),(R u71 Z319 71)⟩,⟨(R Z1205 u56 56),(R (R Z5328 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u76 Z2284 76),Z6076,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3491,Z6795,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z580 76),(R Z4679 u117 117),Z7622,(R u76 Z580 76)⟩,⟨(R u126 Z1535 126),(R Z5434 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2605,(R Z6256 u28 28),Z2605,Z2605⟩,⟨Z3739,Z6888,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5064 u84 84) u107 107),(R Z7792 u116 116),(R u7 Z710 7)⟩,⟨Z1758,(R Z5617 u107 107),Z1758,Z1758⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6448,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R (R Z4059 u26 26) u90 90),Z7003,(R (R Z4059 u26 26) u90 90),(R (R Z4059 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4288 u26 26) u90 90),Z7299,Z88⟩,⟨Z1046,(R (R Z5203 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5966,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3319,Z6716,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z365 71),Z4486,Z7515,(R u71 Z365 71)⟩,⟨Z1352,(R (R Z5350 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2342,Z6114,Z2342,Z2342⟩,⟨Z3545,(R Z6816 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4921 u26 26) u90 90),(R Z7671 u116 116),(R u76 Z596 76)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5475 u107 107),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2652,Z6298,Z2652,Z2652⟩,⟨Z3787,Z6919,Z3787,Z3787⟩⟩,⟨⟨Z798,(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z7828 u116 116),Z798⟩,⟨Z1814,Z5670,Z1814,Z1814⟩,⟨(R u121 Z2951 121),Z6500,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4107 u117 117),(R Z7058 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4160 u84 84),(R Z7104 u47 47),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z5121 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1851 104),(R Z5756 u107 107),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3018,(R Z6568 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4334 u107 107),(R Z7393 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R Z5268 u107 107),Z1107,Z1107⟩,⟨Z2177,Z6008,Z2177,Z2177⟩,⟨Z3382,(R Z6746 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z440,(R Z4591 u107 107),(R Z7575 u47 47),Z440⟩,⟨Z1387,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z1387,Z1387⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6178,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3617,Z6848,Z3617,Z3617⟩⟩,⟨⟨Z652,Z4966,(R Z7741 u28 28),Z652⟩,⟨(R Z1657 u128 128),Z5519,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2687 u56 56),Z6356,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3860,Z6947,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4203,(R Z7185 u47 47),(R u65 Z28 65)⟩,⟨Z938,(R Z5155 u84 84),Z938,Z938⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5798 u107 107) u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R Z3092 u64 64),(R Z6622 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4388 u107 107),(R (R Z7451 u28 28) u116 116),(R Z297 u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z5313 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,Z6046,Z2248,Z2248⟩,⟨Z3446,Z6779,Z3446,Z3446⟩⟩,⟨⟨(R Z517 u12 12),(R Z4636 u117 117),Z7597,(R Z517 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z6226 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z6868,Z3710,Z3710⟩⟩,⟨⟨Z689,(R Z5027 u107 107),(R (R Z7768 u28 28) u116 116),Z689⟩,⟨Z1712,(R Z5582 u117 117),Z1712,Z1712⟩,⟨(R u62 Z2781 62),(R Z6410 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3882,(R Z6980 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4264 u26 26) u90 90),(R Z7263 u116 116),(R u1 Z44 1)⟩,⟨Z980,(R Z5181 u84 84),Z980,Z980⟩,⟨(R u71 Z2018 71),(R Z5853 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3205 126),(R Z6692 u47 47),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z4432,Z7492,(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u120 Z1223 120),(R (R Z5333 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2289 u107 107),(R Z6089 u47 47),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3503,Z6802,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z584 76),(R Z4694 u117 117),(R Z7631 u47 47),(R u76 Z584 76)⟩,⟨(R u126 Z1546 126),Z5438,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2612 u116 116),Z6264,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3759,Z6892,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5069 u84 84) u117 117),Z7799,(R u7 Z722 7)⟩,⟨Z1762,Z5630,Z1762,Z1762⟩,⟨(R u57 Z2933 57),Z6460,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4068,(R Z7020 u116 116),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4295 u26 26) u90 90),Z7308,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5216,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u57 Z2095 57),Z5974,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z6720,Z3326,Z3326⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4506,(R Z7524 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1364 u28 28),(R (R Z5356 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2347,Z6122,Z2347,Z2347⟩,⟨Z3550,Z6822,Z3550,Z3550⟩⟩,⟨⟨Z606,(R (R Z4939 u26 26) u90 90),(R Z7693 u28 28),Z606⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5486,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u116 116),Z6308,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3801,Z6923,Z3801,Z3801⟩⟩,⟨⟨(R Z808 u79 79),(R Z5095 u84 84),(R Z7832 u116 116),(R Z808 u79 79)⟩,⟨Z1818,(R (R Z5676 u107 107) u117 117),Z1818,Z1818⟩,⟨(R u121 Z2955 121),(R Z6524 u47 47),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4121 u84 84),Z7062,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4168 u84 84),(R Z7126 u116 116),(R u1 Z16 1)⟩,⟨Z877,(R Z5128 u84 84),Z877,Z877⟩,⟨(R u104 Z1862 104),Z5766,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z3022 57),Z6580,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4344,(R Z7409 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,(R Z5280 u107 107),Z1116,Z1116⟩,⟨Z2186,(R Z6020 u47 47),Z2186,Z2186⟩,⟨Z3388,Z6753,Z3388,Z3388⟩⟩,⟨⟨(R Z462 u12 12),(R Z4602 u107 107),Z7581,(R Z462 u12 12)⟩,⟨Z1391,(R (R Z5392 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u104 Z2485 104),Z6186,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3642,(R Z6853 u47 47),Z3642,Z3642⟩⟩,⟨⟨Z663,Z4983,(R (R Z7746 u28 28) u116 116),Z663⟩,⟨(R u1 Z1666 1),Z5526,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2729,Z6368,Z2729,Z2729⟩,⟨Z3864,(R Z6957 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4234,Z7203,(R u65 Z32 65)⟩,⟨Z943,(R (R Z5160 u84 84) u107 107),Z943,Z943⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z5805 u107 107),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z3107,(R Z6646 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z305 7),Z4396,Z7462,(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2256,Z6054,Z2256,Z2256⟩,⟨Z3455,Z6784,Z3455,Z3455⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4654,(R Z7603 u116 116),(R (R Z545 u79 79) u107 107)⟩,⟨Z1485,Z5423,Z1485,Z1485⟩,⟨Z2560,Z6238,Z2560,Z2560⟩,⟨Z3719,(R Z6878 u47 47),Z3719,Z3719⟩⟩,⟨⟨Z696,Z5042,(R Z7774 u116 116),Z696⟩,⟨Z1726,Z5592,Z1726,Z1726⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6424,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3886,Z6988,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4275 u26 26) u90 90),(R Z7287 u47 47),(R u65 Z64 65)⟩,⟨Z989,(R (R Z5194 u26 26) u90 90),Z989,Z989⟩,⟨(R u71 Z2023 71),Z5898,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3209 126),(R (R Z6701 u47 47) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4448,(R Z7499 u116 116),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5340 u26 26) u90 90),Z1235,Z1235⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6098,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3517,Z6807,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z7641 u116 116),(R u76 Z588 76)⟩,⟨(R u63 Z1557 63),(R Z5445 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2623,Z6280,Z2623,Z2623⟩,⟨Z3775,Z6897,Z3775,Z3775⟩⟩,⟨⟨Z778,(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z7812 u47 47),Z778⟩,⟨Z1770,Z5638,Z1770,Z1770⟩,⟨(R u57 Z2940 57),Z6472,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4086 u107 107),(R Z7032 u116 116),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7329 u47 47),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,Z5227,Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z5982,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,Z6727,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),(R Z4556 u107 107),Z7532,(R u1 Z392 1)⟩,⟨Z1370,(R (R Z5361 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u126 Z2386 126),(R Z6130 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3591,(R Z6829 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z620,(R (R Z4944 u26 26) u90 90),(R Z7703 u116 116),Z620⟩,⟨Z1633,Z5494,Z1633,Z1633⟩,⟨(R Z2664 u116 116),Z6316,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3808,Z6928,Z3808,Z3808⟩⟩,⟨⟨(R u1 Z823 1),(R Z5102 u84 84),(R Z7842 u116 116),(R u1 Z823 1)⟩,⟨Z1826,Z5687,Z1826,Z1826⟩,⟨(R u121 Z2959 121),(R Z6534 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4127 u26 26) u84 84) u90 90),Z7070,(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4182 u84 84),Z7154,(R u65 Z20 65)⟩,⟨Z909,(R Z5132 u84 84),Z909,Z909⟩,⟨(R u38 Z1876 38),Z5777,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u57 Z3032 57),(R Z6594 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4356 u117 117),Z7416,(R u38 Z265 38)⟩,⟨Z1123,(R Z5288 u117 117),Z1123,Z1123⟩,⟨Z2204,Z6028,Z2204,Z2204⟩,⟨Z3422,(R Z6761 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z477 76),(R Z4616 u107 107),(R Z7588 u28 28),(R u76 Z477 76)⟩,⟨Z1427,(R (R Z5398 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u104 Z2495 104),(R Z6196 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3649,Z6857,Z3649,Z3649⟩⟩,⟨⟨Z679,Z4996,(R Z7753 u28 28),Z679⟩,⟨(R u65 Z1694 65),(R Z5557 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2740 u61 61),Z6386,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3874,Z6964,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4254 u26 26) u90 90),Z7220,(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R (R Z5168 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),Z5826,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6658,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4405 u117 117),(R Z7472 u116 116),(R u7 Z315 7)⟩,⟨Z1182,(R (R Z5322 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2280,(R Z6064 u28 28),Z2280,Z2280⟩,⟨Z3470,(R Z6790 u47 47),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z576 76),Z4666,(R Z7615 u47 47),(R u76 Z576 76)⟩,⟨Z1497,(R Z5427 u117 117),Z1497,Z1497⟩,⟨Z2582,Z6246,Z2582,Z2582⟩,⟨Z3733,Z6884,Z3733,Z3733⟩⟩,⟨⟨Z702,(R Z5058 u84 84),Z7781,Z702⟩,⟨Z1746,(R Z5608 u107 107),Z1746,Z1746⟩,⟨(R u63 Z2836 63),(R Z6440 u47 47),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4050 u84 84),(R Z6997 u28 28),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4282 u26 26) u90 90),Z7294,(R u65 Z68 65)⟩,⟨Z1028,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1028,Z1028⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5958,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6710 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4464,Z7508,(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R (R Z5345 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2325,Z6106,Z2325,Z2325⟩,⟨Z3524,Z6811,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z592 76),(R Z4914 u84 84),(R (R Z7650 u28 28) u116 116),(R u76 Z592 76)⟩,⟨Z1580,Z5452,Z1580,Z1580⟩,⟨Z2635,(R Z6288 u116 116),Z2635,Z2635⟩,⟨Z3782,Z6901,Z3782,Z3782⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z7820 u47 47),(R Z783 u12 12)⟩,⟨Z1790,Z5665,Z1790,Z1790⟩,⟨(R u57 Z2947 57),(R Z6488 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4099,(R Z7050 u47 47),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4314,Z7337,(R Z163 u12 12)⟩,⟨Z1088,Z5242,Z1088,Z1088⟩,⟨Z2151,(R Z5992 u28 28),Z2151,Z2151⟩,⟨Z3355,Z6732,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),Z4566,(R Z7550 u116 116),(R u65 Z421 65)⟩,⟨Z1375,(R (R Z5376 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2429,Z6148,Z2429,Z2429⟩,⟨Z3596,Z6835,Z3596,Z3596⟩⟩,⟨⟨Z632,(R (R (R Z4948 u26 26) u90 90) u117 117),(R Z7727 u47 47),Z632⟩,⟨Z1640,Z5509,Z1640,Z1640⟩,⟨Z2670,Z6334,Z2670,Z2670⟩,⟨Z3830,Z6934,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z830 1),(R Z5109 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1833,Z5693,Z1833,Z1833⟩,⟨(R u121 Z2963 121),(R Z6544 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4132 u84 84),Z7075,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4150 u84 84),Z7096,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z5118 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1846,(R Z5753 u107 107),Z1846,Z1846⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6562 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z190 u84 84),Z4322,(R Z7367 u47 47),(R Z190 u84 84)⟩,⟨(R Z1102 u30 30),Z5253,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2164,Z6002,Z2164,Z2164⟩,⟨Z3375,Z6741,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R Z4576 u117 117),(R Z7568 u28 28),(R u65 Z430 65)⟩,⟨Z1381,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1381,Z1381⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z6172,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3614,(R Z6844 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z649 u79 79),Z4956,(R (R Z7738 u28 28) u47 47),(R Z649 u79 79)⟩,⟨(R Z1654 u128 128),Z5515,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2681,Z6348,Z2681,Z2681⟩,⟨Z3854,Z6940,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4196,(R (R Z7170 u47 47) u116 116),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5150 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1919 u102 102),(R (R Z5792 u107 107) u117 117),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z3059 121),Z6614,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z294,Z4376,Z7437,Z294⟩,⟨Z1128,(R Z5303 u117 117),Z1128,Z1128⟩,⟨Z2244,Z6041,Z2244,Z2244⟩,⟨Z3430,Z6775,Z3430,Z3430⟩⟩,⟨⟨Z493,Z4630,(R (R Z7594 u28 28) u47 47),Z493⟩,⟨Z1459,(R (R Z5406 u26 26) u90 90),Z1459,Z1459⟩,⟨(R u57 Z2512 57),Z6212,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,Z6865,Z3677,Z3677⟩⟩,⟨⟨Z685,Z5016,(R (R Z7764 u28 28) u116 116),Z685⟩,⟨(R u65 Z1703 65),Z5572,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2772,Z6400,Z2772,Z2772⟩,⟨Z3879,Z6976,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4260 u26 26) u90 90),(R (R Z7254 u28 28) u47 47),(R u1 Z41 1)⟩,⟨Z974,(R Z5176 u84 84),Z974,Z974⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5841,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3198 126),(R Z6668 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4416,Z7489,(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),(R (R Z5330 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2285,Z6078,Z2285,Z2285⟩,⟨Z3498,(R Z6796 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z581 76),(R Z4680 u117 117),(R Z7627 u47 47),(R u76 Z581 76)⟩,⟨(R u126 Z1536 126),Z5435,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2607 u116 116),Z6258,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3741,Z6889,Z3741,Z3741⟩⟩,⟨⟨(R u7 Z713 7),(R Z5065 u84 84),(R (R Z7794 u47 47) u116 116),(R u7 Z713 7)⟩,⟨(R Z1759 u102 102),(R Z5618 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6452,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R (R Z4060 u26 26) u90 90),(R Z7007 u116 116),(R (R Z4060 u26 26) u90 90),(R (R Z4060 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4291 u26 26) u90 90),Z7300,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1047,Z1047⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨Z3322,Z6717,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z366 71),Z4490,Z7518,(R u71 Z366 71)⟩,⟨Z1358,(R (R Z5353 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2344,Z6116,Z2344,Z2344⟩,⟨Z3546,Z6817,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z597 76),Z4927,(R Z7683 u116 116),(R u76 Z597 76)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5479 u107 107),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2656,Z6300,Z2656,Z2656⟩,⟨Z3789,Z6920,Z3789,Z3789⟩⟩,⟨⟨Z800,(R Z5088 u84 84),Z7829,Z800⟩,⟨(R Z1815 u107 107),(R Z5673 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2952 121),Z6508,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4108 u117 117),Z7059,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4162 u84 84),(R Z7105 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z5122 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1855 104),(R (R Z5757 u107 107) u117 117),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6572,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4336 u107 107),Z7398,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5271,Z1108,Z1108⟩,⟨Z2180,Z6014,Z2180,Z2180⟩,⟨Z3384,Z6750,Z3384,Z3384⟩⟩,⟨⟨Z447,(R Z4594 u107 107),(R Z7576 u116 116),Z447⟩,⟨Z1388,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1388,Z1388⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),Z6180,(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3618,Z6849,Z3618,Z3618⟩⟩,⟨⟨Z653,Z4971,(R Z7742 u28 28),Z653⟩,⟨(R Z1658 u128 128),Z5522,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2689 u56 56),Z6360,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3861,(R Z6949 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4218 u107 107),Z7195,(R u65 Z29 65)⟩,⟨Z940,(R (R Z5157 u84 84) u107 107),Z940,Z940⟩,⟨(R Z1923 u117 117),(R Z5800 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6632,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z4390,Z7454,(R Z298 u102 102)⟩,⟨(R u7 Z1139 7),(R (R Z5314 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,Z6048,Z2250,Z2250⟩,⟨Z3447,Z6780,Z3447,Z3447⟩⟩,⟨⟨(R Z518 u12 12),Z4642,Z7598,(R Z518 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5419,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6232,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,Z6870,Z3712,Z3712⟩⟩,⟨⟨Z691,Z5031,Z7769,Z691⟩,⟨(R u38 Z1713 38),Z5588,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6412 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3883,(R Z6982 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4266 u26 26) u90 90),Z7274,(R u1 Z45 1)⟩,⟨Z982,(R (R Z5183 u84 84) u117 117),Z982,Z982⟩,⟨(R u71 Z2019 71),Z5855,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3206 126),(R Z6694 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z334,(R Z4435 u107 107),Z7494,Z334⟩,⟨(R u120 Z1224 120),(R (R Z5334 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2295,(R Z6092 u47 47),Z2295,Z2295⟩,⟨Z3505,(R Z6803 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z585 76),(R Z4696 u117 117),(R Z7633 u28 28),(R u76 Z585 76)⟩,⟨(R Z1547 u90 90),(R Z5439 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2613,Z6268,Z2613,Z2613⟩,⟨Z3760,Z6893,Z3760,Z3760⟩⟩,⟨⟨Z758,(R Z5071 u84 84),(R Z7800 u47 47),Z758⟩,⟨(R Z1763 u102 102),Z5632,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2935 57),Z6462,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4076,(R Z7024 u47 47),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4296 u26 26) u90 90),Z7309,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5217,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u121 Z2115 121),Z5976,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3333,Z6722,Z3333,Z3333⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4508,(R Z7527 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1366 u28 28),(R (R Z5357 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2377 126),Z6124,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3575,Z6825,Z3575,Z3575⟩⟩,⟨⟨Z609,(R (R Z4940 u26 26) u90 90),(R (R Z7694 u28 28) u47 47),Z609⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5488,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),(R Z6310 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3803,Z6924,Z3803,Z3803⟩⟩,⟨⟨Z811,(R Z5096 u84 84),(R Z7837 u47 47),Z811⟩,⟨Z1820,Z5681,Z1820,Z1820⟩,⟨(R u121 Z2956 121),(R Z6528 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4123 u84 84),Z7064,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4170 u84 84),(R (R Z7135 u28 28) u116 116),(R u1 Z17 1)⟩,⟨(R Z885 u26 26),(R (R Z5129 u84 84) u107 107),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1868 u116 116),Z5768,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6586,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4348,Z7412,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z5283 u107 107),Z1118,Z1118⟩,⟨Z2187,(R Z6022 u116 116),Z2187,Z2187⟩,⟨Z3390,Z6757,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4607 u107 107) u117 117),Z7584,(R u76 Z467 76)⟩,⟨Z1392,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1392,Z1392⟩,⟨Z2487,Z6188,Z2487,Z2487⟩,⟨Z3644,(R Z6854 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4987 u117 117),(R Z7750 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5528 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2731,Z6370,Z2731,Z2731⟩,⟨Z3866,Z6959,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4236,Z7204,(R u65 Z33 65)⟩,⟨Z958,(R (R (R Z5161 u84 84) u107 107) u117 117),Z958,Z958⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z5809 u107 107),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6648 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4399,(R Z7466 u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R Z5319 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,Z6056,Z2259,Z2259⟩,⟨Z3456,Z6785,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z573 76),(R Z4658 u117 117),Z7604,(R u76 Z573 76)⟩,⟨Z1487,Z5424,Z1487,Z1487⟩,⟨Z2576,Z6240,Z2576,Z2576⟩,⟨Z3722,(R Z6879 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z699,(R Z5047 u117 117),Z7778,Z699⟩,⟨(R u38 Z1729 38),Z5593,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6428,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3914,(R Z6990 u116 116),Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4276 u26 26) u90 90),(R Z7288 u116 116),(R u65 Z65 65)⟩,⟨(R Z992 u28 28),(R (R Z5195 u26 26) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u104 Z2061 104),Z5906,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z6702 u47 47) u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4452,Z7501,(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R (R Z5342 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6100,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3519,(R Z6808 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z589 76),(R Z4906 u84 84),(R Z7643 u28 28),(R u76 Z589 76)⟩,⟨(R u63 Z1560 63),Z5447,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2626,(R Z6281 u47 47),Z2626,Z2626⟩,⟨Z3776,(R Z6898 u47 47),Z3776,Z3776⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z7813 u116 116),(R Z779 u12 12)⟩,⟨Z1773,(R Z5639 u117 117),Z1773,Z1773⟩,⟨(R u57 Z2941 57),Z6478,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4087 u107 107),(R (R Z7034 u47 47) u116 116),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4306 u26 26) u90 90),Z7332,Z141⟩,⟨Z1077,Z5230,Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z5984,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R Z6728 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),Z4559,(R Z7536 u47 47),(R u1 Z398 1)⟩,⟨Z1372,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1372,Z1372⟩,⟨(R u126 Z2390 126),Z6134,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3593,Z6830,Z3593,Z3593⟩⟩,⟨⟨Z623,(R (R Z4945 u26 26) u90 90),Z7714,Z623⟩,⟨Z1635,(R Z5495 u117 117),Z1635,Z1635⟩,⟨Z2665,Z6322,Z2665,Z2665⟩,⟨Z3820,(R Z6929 u47 47),Z3820,Z3820⟩⟩,⟨⟨(R u1 Z825 1),(R Z5103 u84 84),(R (R Z7849 u47 47) u116 116),(R u1 Z825 1)⟩,⟨Z1827,Z5688,Z1827,Z1827⟩,⟨(R u121 Z2960 121),(R Z6536 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7072 u28 28),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4184 u84 84),(R Z7155 u47 47),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5133 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1879 38),Z5781,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z3033 57),(R Z6596 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u38 Z267 38),Z4364,(R Z7420 u47 47),(R u38 Z267 38)⟩,⟨Z1124,Z5290,Z1124,Z1124⟩,⟨(R Z2210 u47 47),Z6030,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3424,(R Z6762 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z479 76),Z4623,(R Z7589 u28 28),(R u76 Z479 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u104 Z2498 104),Z6198,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3651,Z6859,Z3651,Z3651⟩⟩,⟨⟨Z680,Z4997,(R Z7755 u28 28),Z680⟩,⟨(R u65 Z1695 65),Z5561,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2741 u61 61),(R Z6390 u47 47),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3875,(R Z6968 u47 47),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4255 u26 26) u90 90),(R Z7224 u47 47),(R u1 Z37 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5170 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1993 7),(R Z5828 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6660,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4406 u117 117),(R Z7483 u47 47),(R u7 Z316 7)⟩,⟨Z1187,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1187,Z1187⟩,⟨(R u76 Z2281 76),Z6068,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3471,(R Z6791 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z577 76),Z4667,(R Z7616 u116 116),(R u76 Z577 76)⟩,⟨Z1498,Z5429,Z1498,Z1498⟩,⟨Z2585,Z6248,Z2585,Z2585⟩,⟨Z3735,Z6885,Z3735,Z3735⟩⟩,⟨⟨Z703,(R Z5059 u84 84),Z7783,Z703⟩,⟨Z1752,Z5609,Z1752,Z1752⟩,⟨(R u63 Z2839 63),(R Z6442 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4052 u84 84),(R (R Z6998 u28 28) u47 47),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4283 u26 26) u90 90),Z7295,(R u65 Z69 65)⟩,⟨Z1032,(R (R Z5200 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u104 Z2074 104),Z5960,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z6712 u116 116),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4474,(R Z7510 u116 116),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R (R Z5346 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2330,Z6108,Z2330,Z2330⟩,⟨Z3528,Z6812,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z593 76),(R Z4915 u84 84),Z7654,(R u76 Z593 76)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5465,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2637,Z6292,Z2637,Z2637⟩,⟨Z3783,Z6905,Z3783,Z3783⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z7821 u116 116),(R u76 Z795 76)⟩,⟨Z1791,Z5666,Z1791,Z1791⟩,⟨(R (R u57 Z2948 57) u61 61),Z6490,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4100,Z7054,Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z164,Z4315,(R Z7341 u116 116),Z164⟩,⟨Z1089,(R Z5243 u117 117),Z1089,Z1089⟩,⟨(R Z2157 u46 46),Z5994,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3357,Z6733,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),Z4567,(R Z7554 u47 47),(R u65 Z422 65)⟩,⟨Z1376,(R (R Z5377 u26 26) u90 90),Z1376,Z1376⟩,⟨(R (R Z2449 u79 79) u107 107),Z6154,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3609,(R Z6836 u47 47),Z3609,Z3609⟩⟩,⟨⟨Z635,(R (R Z4950 u26 26) u90 90),(R Z7728 u116 116),Z635⟩,⟨Z1643,Z5511,Z1643,Z1643⟩,⟨Z2674,(R Z6338 u47 47),Z2674,Z2674⟩,⟨Z3833,(R Z6936 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z840 65),(R Z5110 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R Z5694 u117 117),Z1834,Z1834⟩,⟨(R u121 Z2964 121),(R Z6548 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4134 u84 84),Z7076,(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4152 u84 84),(R Z7097 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5119 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,(R Z5754 u107 107),Z1848,Z1848⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6564 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z194,Z4330,(R Z7381 u116 116),Z194⟩,⟨Z1103,(R Z5254 u117 117),Z1103,Z1103⟩,⟨Z2171,Z6004,Z2171,Z2171⟩,⟨Z3376,Z6744,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z431 65),Z4582,Z7569,(R u65 Z431 65)⟩,⟨Z1384,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1384,Z1384⟩,⟨Z2454,Z6174,Z2454,Z2454⟩,⟨Z3615,(R (R Z6845 u28 28) u47 47),Z3615,Z3615⟩⟩,⟨⟨Z650,Z4961,(R (R Z7739 u28 28) u116 116),Z650⟩,⟨(R Z1655 u128 128),Z5516,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2682,Z6350,Z2682,Z2682⟩,⟨Z3858,Z6942,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4199,Z7173,(R u65 Z26 65)⟩,⟨Z917,(R Z5151 u84 84),Z917,Z917⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5794 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6618 u47 47),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4383,(R Z7442 u116 116),(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z6042,Z2245,Z2245⟩,⟨Z3443,(R Z6776 u47 47),Z3443,Z3443⟩⟩,⟨⟨(R Z514 u12 12),Z4632,(R (R Z7595 u28 28) u116 116),(R Z514 u12 12)⟩,⟨Z1461,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1461,Z1461⟩,⟨(R u57 Z2518 57),Z6218,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R Z6866 u47 47),Z3707,Z3707⟩⟩,⟨⟨Z686,Z5019,(R (R (R Z7766 u28 28) u47 47) u116 116),Z686⟩,⟨(R u65 Z1704 65),(R Z5573 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2777 62),Z6404,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3880,Z6978,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4262 u26 26) u90 90),(R (R Z7255 u28 28) u116 116),(R u1 Z42 1)⟩,⟨Z976,(R Z5178 u84 84),Z976,Z976⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5845,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3199 126),Z6672,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4422,Z7490,(R u71 Z326 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2287 76),Z6080,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3500,Z6797,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z582 76),Z4686,(R Z7628 u116 116),(R u76 Z582 76)⟩,⟨(R u126 Z1541 126),Z5436,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2608 u116 116),Z6260,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3756,Z6890,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z716 7),(R Z5067 u84 84),(R Z7796 u116 116),(R u7 Z716 7)⟩,⟨(R Z1760 u102 102),Z5625,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6454 u28 28),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z4062,Z7009,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4292 u26 26) u90 90),Z7301,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R (R Z5206 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u57 Z2086 57),Z5970,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,Z6718,Z3323,Z3323⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4494,(R Z7520 u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1362 u28 28),(R (R (R Z5354 u26 26) u90 90) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2345,Z6118,Z2345,Z2345⟩,⟨Z3547,Z6818,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z598 76),(R Z4933 u117 117),(R (R Z7685 u47 47) u116 116),(R u76 Z598 76)⟩,⟨Z1606,Z5481,Z1606,Z1606⟩,⟨Z2657,Z6302,Z2657,Z2657⟩,⟨Z3799,Z6921,Z3799,Z3799⟩⟩,⟨⟨(R u76 Z801 76),(R Z5089 u84 84),(R (R Z7830 u47 47) u116 116),(R u76 Z801 76)⟩,⟨(R Z1816 u107 107),(R Z5674 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2953 121),Z6512,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4114,Z7060,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4164 u84 84),Z7109,(R u1 Z14 1)⟩,⟨Z859,(R (R Z5123 u84 84) u117 117),Z859,Z859⟩,⟨(R u104 Z1857 104),(R Z5759 u107 107),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z3020 57),Z6576,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4340,Z7399,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,Z5275,Z1113,Z1113⟩,⟨Z2183,Z6016,Z2183,Z2183⟩,⟨Z3385,Z6751,Z3385,Z3385⟩⟩,⟨⟨Z458,(R Z4596 u107 107),(R Z7578 u28 28),Z458⟩,⟨Z1389,(R (R Z5390 u26 26) u90 90),Z1389,Z1389⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6182,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3619,Z6850,Z3619,Z3619⟩⟩,⟨⟨Z654,(R Z4975 u117 117),(R Z7744 u28 28),Z654⟩,⟨Z1659,(R Z5523 u107 107),Z1659,Z1659⟩,⟨(R Z2692 u56 56),(R Z6362 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3862,Z6950,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4219 u107 107),(R Z7199 u47 47),(R u65 Z30 65)⟩,⟨Z941,(R (R Z5158 u84 84) u107 107),Z941,Z941⟩,⟨(R u38 Z1931 38),(R Z5802 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6638,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),Z4391,(R Z7459 u116 116),(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),(R (R Z5315 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,Z6050,Z2253,Z2253⟩,⟨Z3451,Z6781,Z3451,Z3451⟩⟩,⟨⟨Z519,Z4644,Z7601,Z519⟩,⟨Z1476,Z5421,Z1476,Z1476⟩,⟨(R u121 Z2547 121),Z6234,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,(R Z6871 u47 47),Z3713,Z3713⟩⟩,⟨⟨Z692,Z5034,Z7772,Z692⟩,⟨(R u38 Z1723 38),(R Z5589 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u62 Z2790 62),Z6416,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3884,Z6983,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4267 u26 26) u90 90),(R Z7275 u47 47),(R u65 Z62 65)⟩,⟨Z983,(R Z5185 u84 84),Z983,Z983⟩,⟨(R u71 Z2021 71),(R Z5858 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3207 126),Z6698,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4439,Z7497,(R u7 Z335 7)⟩,⟨(R u120 Z1228 120),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2313,(R Z6094 u116 116),Z2313,Z2313⟩,⟨Z3506,(R Z6804 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z586 76),Z4704,Z7634,(R u76 Z586 76)⟩,⟨Z1553,Z5441,Z1553,Z1553⟩,⟨Z2619,Z6272,Z2619,Z2619⟩,⟨Z3762,Z6894,Z3762,Z3762⟩⟩,⟨⟨Z761,(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z7801 u116 116),Z761⟩,⟨(R Z1764 u102 102),Z5633,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2936 57),Z6466,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4082,(R Z7025 u116 116),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4298 u26 26) u90 90) u117 117),Z7320,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u117 117),Z5220,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2117 121),Z5978,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3337,Z6723,Z3337,Z3337⟩⟩,⟨⟨Z387,(R Z4554 u107 107),(R (R Z7528 u28 28) u47 47),Z387⟩,⟨Z1368,(R (R Z5358 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u126 Z2380 126),Z6126,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3579,(R Z6826 u47 47),Z3579,Z3579⟩⟩,⟨⟨Z615,(R (R Z4942 u26 26) u90 90),(R (R Z7695 u28 28) u116 116),Z615⟩,⟨(R (R Z1630 u30 30) u64 64),Z5489,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2662 u116 116),(R Z6312 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3805,Z6925,Z3805,Z3805⟩⟩,⟨⟨(R u1 Z814 1),(R Z5097 u84 84),(R Z7838 u116 116),(R u1 Z814 1)⟩,⟨Z1821,Z5682,Z1821,Z1821⟩,⟨(R u121 Z2957 121),Z6532,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4124 u84 84),Z7068,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4172 u84 84),Z7146,(R u1 Z18 1)⟩,⟨Z887,(R Z5130 u84 84),Z887,Z887⟩,⟨Z1871,Z5772,Z1871,Z1871⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6588,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4350,(R Z7413 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,Z5286,Z1119,Z1119⟩,⟨Z2188,(R Z6024 u116 116),Z2188,Z2188⟩,⟨Z3413,Z6758,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4608 u107 107) u117 117),(R Z7585 u47 47),(R u76 Z470 76)⟩,⟨Z1393,(R (R Z5395 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u104 Z2489 104),Z6192,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3645,Z6855,Z3645,Z3645⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4992,(R (R Z7751 u28 28) u47 47),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5530,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,Z6374,Z2735,Z2735⟩,⟨Z3868,Z6960,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4240 u117 117),Z7216,(R u65 Z34 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5163 u84 84) u107 107),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R Z5812 u107 107) u117 117),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6650,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z4400,Z7470,(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R (R Z5320 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2263,Z6060,Z2263,Z2263⟩,⟨Z3458,Z6786,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z574 76),(R Z4659 u117 117),Z7612,(R u76 Z574 76)⟩,⟨Z1495,Z5425,Z1495,Z1495⟩,⟨Z2579,Z6242,Z2579,Z2579⟩,⟨Z3725,(R (R Z6881 u47 47) u116 116),Z3725,Z3725⟩⟩,⟨⟨Z700,(R Z5052 u117 117),(R Z7779 u47 47),Z700⟩,⟨Z1740,(R Z5594 u117 117),Z1740,Z1740⟩,⟨(R u126 Z2816 126),Z6434,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3935,(R Z6992 u28 28),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R (R Z7290 u47 47) u116 116),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z5196 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5942 u47 47),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u63 Z3229 63),(R (R Z6704 u47 47) u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4453 u117 117),(R Z7502 u28 28),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6102,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,Z6809,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z590 76),(R Z4909 u84 84),(R Z7646 u28 28),(R u76 Z590 76)⟩,⟨(R u63 Z1566 63),Z5448,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2631,(R Z6284 u47 47),Z2631,Z2631⟩,⟨Z3778,(R Z6899 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R Z7815 u47 47) u116 116),(R Z780 u12 12)⟩,⟨Z1787,(R Z5643 u117 117),Z1787,Z1787⟩,⟨(R u57 Z2945 57),(R Z6484 u47 47),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4088 u107 107),(R Z7036 u116 116),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4307 u26 26) u90 90),(R Z7333 u28 28),Z160⟩,⟨Z1079,(R Z5231 u117 117),Z1079,Z1079⟩,⟨(R Z2131 u107 107),Z5988,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3352,(R Z6729 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),Z4562,(R Z7544 u116 116),(R u65 Z415 65)⟩,⟨Z1373,(R (R Z5374 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u126 Z2393 126),Z6136,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3594,Z6831,Z3594,Z3594⟩⟩,⟨⟨Z625,(R (R Z4946 u26 26) u90 90),(R Z7716 u116 116),Z625⟩,⟨Z1637,Z5497,Z1637,Z1637⟩,⟨Z2668,Z6324,Z2668,Z2668⟩,⟨Z3823,Z6932,Z3823,Z3823⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5106 u84 84) u107 107),(R Z7851 u116 116),(R u1 Z827 1)⟩,⟨Z1828,(R Z5689 u117 117),Z1828,Z1828⟩,⟨(R u121 Z2961 121),(R Z6538 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4130 u84 84),Z7073,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4191 u26 26) u90 90),(R Z7156 u116 116),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5134 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1885,(R Z5784 u117 117),Z1885,Z1885⟩,⟨(R u57 Z3034 57),Z6600,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z268,Z4371,(R Z7421 u116 116),Z268⟩,⟨Z1125,Z5298,Z1125,Z1125⟩,⟨(R Z2212 u47 47),Z6032,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3425,Z6764,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z481 76),Z4624,(R Z7590 u28 28),(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),(R (R Z5401 u26 26) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2503 u128 128),Z6200,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3656,(R Z6860 u47 47),Z3656,Z3656⟩⟩,⟨⟨Z682,Z5000,(R (R Z7756 u28 28) u47 47),Z682⟩,⟨(R u65 Z1698 65),(R Z5562 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2743 u61 61),(R Z6392 u47 47),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3876,(R Z6969 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4256 u26 26) u90 90),Z7232,(R u1 Z38 1)⟩,⟨(R Z969 u87 87),(R Z5172 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1996 7),Z5830,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6661 u47 47),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4407 u117 117),(R Z7484 u116 116),(R u7 Z317 7)⟩,⟨Z1193,(R (R Z5325 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2282,Z6073,Z2282,Z2282⟩,⟨Z3472,Z6793,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z578 76),Z4668,Z7619,(R u76 Z578 76)⟩,⟨Z1499,Z5431,Z1499,Z1499⟩,⟨Z2586,Z6252,Z2586,Z2586⟩,⟨Z3737,Z6886,Z3737,Z3737⟩⟩,⟨⟨Z704,(R Z5060 u84 84),(R Z7785 u116 116),Z704⟩,⟨Z1753,Z5610,Z1753,Z1753⟩,⟨(R Z2848 u56 56),(R Z6444 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4056,(R (R Z6999 u28 28) u116 116),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4284 u26 26) u90 90),(R Z7297 u28 28),(R u65 Z70 65)⟩,⟨Z1038,(R (R Z5201 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5962,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z6713,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4478 u107 107),(R Z7512 u28 28),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R (R Z5347 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z6110,Z2334,Z2334⟩,⟨Z3531,Z6814,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z594 76),(R Z4916 u84 84),(R Z7657 u47 47),(R u76 Z594 76)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5467,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2639,Z6294,Z2639,Z2639⟩,⟨Z3784,(R Z6907 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5083 u26 26) u84 84) u90 90),Z7822,(R u76 Z796 76)⟩,⟨Z1797,Z5667,Z1797,Z1797⟩,⟨(R u121 Z2949 121),Z6492,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4102,Z7055,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4316,(R (R Z7359 u28 28) u47 47),(R Z165 u12 12)⟩,⟨(R Z1097 u30 30),Z5248,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2159 u46 46),Z5996,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3359,Z6735,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),Z4568,(R Z7561 u47 47),(R u65 Z424 65)⟩,⟨Z1377,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1377,Z1377⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z6162 u116 116),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3610,(R Z6837 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z644,Z4952,(R Z7733 u28 28),Z644⟩,⟨Z1644,(R Z5512 u107 107),Z1644,Z1644⟩,⟨Z2675,(R Z6340 u47 47),Z2675,Z2675⟩,⟨Z3835,Z6937,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5111 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1838,Z5696,Z1838,Z1838⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6554 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4136 u84 84),Z7078,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4154 u84 84) u107 107),Z7100,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z5120 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1849 104),(R Z5755 u107 107),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6566 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4332,(R Z7392 u47 47),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5256,Z1105,Z1105⟩,⟨Z2173,Z6006,Z2173,Z2173⟩,⟨Z3378,(R Z6745 u47 47),Z3378,Z3378⟩⟩,⟨⟨Z436,Z4584,Z7572,Z436⟩,⟨Z1386,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1386,Z1386⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),Z6176,(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3616,(R (R Z6846 u28 28) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z651 u79 79),Z4964,(R Z7740 u28 28),(R Z651 u79 79)⟩,⟨(R Z1656 u128 128),(R Z5517 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2686,Z6352,Z2686,Z2686⟩,⟨Z3859,Z6946,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4200,Z7176,(R u65 Z27 65)⟩,⟨Z926,(R Z5152 u84 84),Z926,Z926⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5796 u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3071,(R Z6620 u47 47),Z3071,Z3071⟩⟩,⟨⟨(R Z296 u102 102),Z4384,(R Z7446 u28 28),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),(R Z5308 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,Z6044,Z2247,Z2247⟩,⟨Z3445,(R Z6777 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z515 u12 12),(R Z4635 u117 117),(R Z7596 u28 28),(R Z515 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5410 u26 26) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z6224 u47 47),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,(R Z6867 u116 116),Z3708,Z3708⟩⟩,⟨⟨Z687,(R Z5023 u107 107),(R (R Z7767 u28 28) u47 47),Z687⟩,⟨Z1706,(R Z5577 u117 117),Z1706,Z1706⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6408,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3881,(R Z6979 u47 47),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4263 u26 26) u90 90),(R Z7262 u47 47),(R u1 Z43 1)⟩,⟨Z977,(R (R Z5179 u84 84) u117 117),Z977,Z977⟩,⟨(R u71 Z2016 71),(R Z5848 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),(R Z6689 u47 47),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4424,(R Z7491 u28 28),(R u71 Z329 71)⟩,⟨Z1222,(R (R Z5332 u26 26) u90 90),Z1222,Z1222⟩,⟨(R u76 Z2288 76),Z6086,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3501,Z6799,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z583 76),Z4688,(R (R Z7630 u47 47) u116 116),(R u76 Z583 76)⟩,⟨(R u126 Z1542 126),Z5437,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2611,Z6262,Z2611,Z2611⟩,⟨Z3758,(R Z6891 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z719 7),(R Z5068 u84 84),Z7797,(R u7 Z719 7)⟩,⟨(R Z1761 u102 102),Z5626,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6456 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z4064,Z7010,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4294 u26 26) u90 90),Z7303,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z5210,Z1054,Z1054⟩,⟨(R u57 Z2089 57),Z5972,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3324,Z6719,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z368 71),(R Z4498 u117 117),(R Z7523 u28 28),(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),(R (R Z5355 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2346,Z6120,Z2346,Z2346⟩,⟨Z3548,Z6820,Z3548,Z3548⟩⟩,⟨⟨Z599,(R (R Z4937 u26 26) u90 90),(R Z7689 u28 28),Z599⟩,⟨Z1614,Z5483,Z1614,Z1614⟩,⟨Z2658,Z6304,Z2658,Z2658⟩,⟨Z3800,(R Z6922 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5093 u84 84) u107 107),(R Z7831 u47 47),(R u76 Z803 76)⟩,⟨(R Z1817 u107 107),(R Z5675 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2954 121),Z6518,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4116,Z7061,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4166 u84 84),Z7114,(R u1 Z15 1)⟩,⟨Z864,(R Z5125 u84 84),Z864,Z864⟩,⟨Z1859,(R Z5764 u117 117),Z1859,Z1859⟩,⟨(R u57 Z3021 57),Z6577,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4342,Z7404,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z5279 u107 107),Z1114,Z1114⟩,⟨Z2185,(R Z6018 u47 47),Z2185,Z2185⟩,⟨Z3386,Z6752,Z3386,Z3386⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4598 u107 107),Z7579,(R (R Z461 u12 12) u26 26)⟩,⟨Z1390,(R (R Z5391 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u104 Z2482 104),Z6184,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3620,Z6852,Z3620,Z3620⟩⟩,⟨⟨Z657,Z4977,(R (R Z7745 u28 28) u47 47),Z657⟩,⟨(R u1 Z1663 1),Z5525,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2722,(R Z6364 u28 28),Z2722,Z2722⟩,⟨Z3863,Z6955,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4232,Z7202,(R u65 Z31 65)⟩,⟨Z942,(R (R Z5159 u84 84) u107 107),Z942,Z942⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R Z5803 u107 107) u117 117),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6644 u47 47),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4392,Z7461,(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R (R Z5317 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,Z6052,Z2254,Z2254⟩,⟨Z3452,Z6782,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z522 76),Z4650,(R Z7602 u47 47),(R u76 Z522 76)⟩,⟨Z1484,(R Z5422 u107 107),Z1484,Z1484⟩,⟨(R u121 Z2548 121),Z6236,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,(R Z6872 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z693,Z5036,(R Z7773 u47 47),Z693⟩,⟨(R u38 Z1724 38),Z5591,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6422,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3885,Z6985,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4268 u26 26) u90 90),(R Z7276 u116 116),(R u65 Z63 65)⟩,⟨Z986,(R (R Z5193 u26 26) u90 90),Z986,Z986⟩,⟨(R u71 Z2022 71),Z5878,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),Z6700,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4443,(R Z7498 u47 47),(R u7 Z336 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5338 u26 26) u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6096 u116 116),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3512,Z6806,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z587 76),(R Z4716 u117 117),Z7639,(R u76 Z587 76)⟩,⟨Z1554,Z5444,Z1554,Z1554⟩,⟨Z2620,Z6278,Z2620,Z2620⟩,⟨Z3763,Z6895,Z3763,Z3763⟩⟩,⟨⟨Z774,(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z7806 u116 116),Z774⟩,⟨Z1765,Z5636,Z1765,Z1765⟩,⟨(R u57 Z2939 57),Z6468,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4083,(R Z7031 u47 47),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7322 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5222,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u121 Z2119 121),Z5980,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3339,Z6724,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z389 1),(R Z4555 u107 107),(R (R Z7529 u28 28) u116 116),(R u1 Z389 1)⟩,⟨Z1369,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1369,Z1369⟩,⟨(R u126 Z2384 126),Z6128,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3589,(R Z6827 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z618,(R (R (R Z4943 u26 26) u90 90) u107 107),Z7701,Z618⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),Z6314,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3806,Z6926,Z3806,Z3806⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5098 u84 84) u117 117),(R (R Z7840 u47 47) u116 116),(R u1 Z817 1)⟩,⟨Z1822,Z5685,Z1822,Z1822⟩,⟨(R u121 Z2958 121),(R Z6533 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4126 u26 26) u84 84) u90 90),Z7069,(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4176 u84 84) u117 117),(R Z7150 u116 116),(R u65 Z19 65)⟩,⟨Z897,(R Z5131 u84 84),Z897,Z897⟩,⟨(R u38 Z1874 38),Z5774,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6592 u47 47),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z247,Z4352,Z7414,Z247⟩,⟨Z1121,Z5287,Z1121,Z1121⟩,⟨Z2198,Z6026,Z2198,Z2198⟩,⟨Z3415,Z6760,Z3415,Z3415⟩⟩,⟨⟨Z473,(R Z4614 u107 107),(R Z7586 u116 116),Z473⟩,⟨(R u76 Z1426 76),(R (R Z5397 u26 26) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u104 Z2491 104),(R Z6194 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3647,Z6856,Z3647,Z3647⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4995,(R (R Z7752 u28 28) u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5549,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2738,Z6380,Z2738,Z2738⟩,⟨Z3873,(R Z6961 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z35,Z4248,(R Z7217 u28 28),Z35⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5167 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨(R Z3120 u128 128),Z6652,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4404,(R Z7471 u47 47),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R Z5321 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2266 u12 12),(R Z6062 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3469,Z6789,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z575 76),(R Z4660 u117 117),Z7614,(R u76 Z575 76)⟩,⟨Z1496,Z5426,Z1496,Z1496⟩,⟨Z2581,Z6244,Z2581,Z2581⟩,⟨Z3732,(R Z6883 u116 116),Z3732,Z3732⟩⟩,⟨⟨Z701,(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z7780 u116 116),Z701⟩,⟨Z1741,Z5596,Z1741,Z1741⟩,⟨Z2825,(R Z6437 u47 47),Z2825,Z2825⟩,⟨Z3967,(R Z6993 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4279 u26 26) u90 90) u107 107),Z7293,(R u65 Z67 65)⟩,⟨Z1027,(R (R Z5198 u26 26) u90 90),Z1027,Z1027⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5954,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z6708 u47 47),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4462,Z7503,(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R Z5344 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2323,Z6104,Z2323,Z2323⟩,⟨Z3522,Z6810,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4912 u84 84) u107 107),(R (R Z7649 u28 28) u47 47),(R u76 Z591 76)⟩,⟨Z1574,(R Z5450 u117 117),Z1574,Z1574⟩,⟨Z2632,(R Z6286 u116 116),Z2632,Z2632⟩,⟨Z3780,Z6900,Z3780,Z3780⟩⟩,⟨⟨Z782,(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z7817 u116 116),Z782⟩,⟨Z1788,(R Z5663 u107 107),Z1788,Z1788⟩,⟨(R u57 Z2946 57),(R Z6486 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4092,Z7037,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4308 u26 26) u90 90),Z7334,(R Z162 u12 12)⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨Z2136,(R Z5990 u28 28),Z2136,Z2136⟩,⟨Z3353,Z6731,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),Z4564,Z7548,(R u65 Z418 65)⟩,⟨Z1374,(R (R Z5375 u26 26) u90 90),Z1374,Z1374⟩,⟨(R Z2396 u102 102),Z6138,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3595,Z6832,Z3595,Z3595⟩⟩,⟨⟨Z631,(R (R Z4947 u26 26) u90 90),Z7719,Z631⟩,⟨Z1638,(R Z5499 u117 117),Z1638,Z1638⟩,⟨Z2669,Z6328,Z2669,Z2669⟩,⟨Z3824,Z6933,Z3824,Z3824⟩⟩,⟨⟨(R u1 Z828 1),(R Z5107 u84 84),(R (R Z7852 u47 47) u116 116),(R u1 Z828 1)⟩,⟨Z1832,Z5691,Z1832,Z1832⟩,⟨(R u121 Z2962 121),(R Z6542 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4131 u84 84),Z7074,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4192 u26 26) u90 90),(R Z7167 u47 47),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5136 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1897,(R Z5789 u107 107),Z1897,Z1897⟩,⟨(R u121 Z3046 121),Z6602,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z287,Z4372,Z7427,Z287⟩,⟨Z1126,(R Z5299 u117 117),Z1126,Z1126⟩,⟨Z2242,Z6038,Z2242,Z2242⟩,⟨Z3427,Z6767,Z3427,Z3427⟩⟩,⟨⟨Z484,Z4627,(R Z7591 u28 28),Z484⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5403 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2507,Z6202,Z2507,Z2507⟩,⟨Z3663,(R Z6861 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z683,(R Z5012 u107 107),(R (R Z7757 u28 28) u116 116),Z683⟩,⟨(R u65 Z1700 65),Z5564,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2744 u61 61),(R Z6394 u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3877,(R Z6972 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4258 u26 26) u90 90),(R Z7249 u28 28),(R u1 Z39 1)⟩,⟨Z971,(R Z5173 u84 84),Z971,Z971⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5833 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6664 u47 47),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4408 u117 117),(R (R Z7486 u47 47) u116 116),(R u71 Z318 71)⟩,⟨Z1203,(R (R Z5327 u26 26) u90 90),Z1203,Z1203⟩,⟨(R u76 Z2283 76),Z6074,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3489,Z6794,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z579 76),Z4676,(R Z7621 u116 116),(R u76 Z579 76)⟩,⟨(R u126 Z1530 126),Z5433,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2596,(R Z6254 u28 28),Z2596,Z2596⟩,⟨Z3738,Z6887,Z3738,Z3738⟩⟩,⟨⟨(R u7 Z707 7),(R Z5061 u84 84),(R Z7791 u47 47),(R u7 Z707 7)⟩,⟨Z1754,Z5615,Z1754,Z1754⟩,⟨(R u120 Z2857 120),Z6446,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R (R Z4058 u26 26) u90 90),Z7002,(R (R Z4058 u26 26) u90 90),(R (R Z4058 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4286 u26 26) u90 90),Z7298,(R u65 Z71 65)⟩,⟨Z1044,(R (R Z5202 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5964,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3318,Z6715,Z3318,Z3318⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4483,Z7513,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1341,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1341,Z1341⟩,⟨Z2336,Z6112,Z2336,Z2336⟩,⟨Z3534,(R Z6815 u47 47),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z595 76),(R Z4919 u84 84),(R Z7665 u116 116),(R u76 Z595 76)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z5471,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2651,Z6296,Z2651,Z2651⟩,⟨Z3786,Z6918,Z3786,Z3786⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z7827 u47 47),(R u76 Z797 76)⟩,⟨(R Z1813 u107 107),(R Z5668 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2950 121),(R Z6496 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4104,Z7056,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4318,(R (R Z7360 u28 28) u116 116),(R Z166 u12 12)⟩,⟨(R Z1098 u30 30),(R Z5249 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2161 u46 46),Z5998,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3372,Z6737,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),Z4570,(R Z7562 u116 116),(R u65 Z427 65)⟩,⟨Z1378,(R (R Z5380 u26 26) u90 90),Z1378,Z1378⟩,⟨(R (R Z2451 u79 79) u127 127),Z6168,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3611,(R Z6839 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z646 u79 79),Z4953,(R Z7734 u28 28),(R Z646 u79 79)⟩,⟨Z1646,Z5513,Z1646,Z1646⟩,⟨Z2676,(R Z6342 u116 116),Z2676,Z2676⟩,⟨Z3837,Z6938,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z845 65),(R Z5113 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1839 u40 40),Z5700,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6558 u28 28) u47 47),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4142 u84 84),(R Z7092 u47 47),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35005 ok35005)
