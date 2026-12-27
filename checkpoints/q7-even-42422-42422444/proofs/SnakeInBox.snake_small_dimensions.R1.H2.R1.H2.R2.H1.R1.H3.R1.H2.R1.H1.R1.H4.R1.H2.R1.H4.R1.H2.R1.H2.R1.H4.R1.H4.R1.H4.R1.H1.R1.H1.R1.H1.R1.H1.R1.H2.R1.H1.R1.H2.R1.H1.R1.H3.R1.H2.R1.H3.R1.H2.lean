import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s37660 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 7969930278730879074340) (lf 90117)) (node (lf 6778429477) (lf 119858310889516) (lf 6778429477) (lf 6778429477)) (node (lf 58829040083011) (lf 8486421118188385828936) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121032807) (lf 1071978764957499486) (lf 8121032807) (lf 8121032807))) (node (node (lf 95118293082253) (lf 3473791) (lf 1071971072872398928) (lf 95118293082253)) (node (lf 4228243495) (lf 123159932829786) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556937) (lf 1117015860944044116) (lf 123709085556937) (lf 123709085556937)) (node (lf 958563) (lf 8191264172823892541452) (lf 958563) (lf 958563))) (node (node (lf 85771907383428) (lf 1008900883859898412) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 1026915279752036396) (lf 12953559197) (lf 12953559197)) (node (lf 1558295504352788506) (lf 1103472078591655956) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 7449862207) (lf 8560172037099036901396) (lf 7449862207) (lf 7449862207))) (node (node (lf 4228128799) (lf 9060401236) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 1117015860944044084) (lf 112713432342723) (lf 112713432342723)) (node (lf 6913024067) (lf 1103509463061299236) (lf 6913024067) (lf 6913024067)) (node (lf 3457321) (lf 6272640667264605274138) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204359) (lf 3391845) (lf 7305766428382346068006) (lf 1204359)) (node (lf 1035923583015338118) (lf 16643981364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162635) (lf 981894677043822664) (lf 59928820162635) (lf 59928820162635)) (node (lf 136355080093896) (lf 8191020978444014092300) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187979) (lf 13422878792) (lf 8781587032269226901566) (lf 1187979)) (node (lf 12886327468) (lf 7527172387765978988572) (lf 12886327468) (lf 12886327468)) (node (lf 6107586627) (lf 1117018059967332438) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 828747003763834900) (lf 2056403) (lf 2056403))) (node (node (lf 50029725442067) (lf 126450682724363) (lf 50029725442067) (lf 50029725442067)) (node (lf 105565935485086) (lf 8486529189186280128556) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832738461) (lf 1130493676490096662) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 8191048005539336503318) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 1008926172358901850) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 8043699252721969889338) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 1130511270018580522) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359031) (lf 7674755346455666966554) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 8560262118987189125158) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 126456722931776) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849485) (lf 1008918473160179788) (lf 121509793849485) (lf 121509793849485)) (node (lf 893029) (lf 7969687071156861091852) (lf 893029) (lf 893029))) (node (node (lf 5436088337) (lf 15436144742) (lf 8781650087062056714310) (lf 5436088337)) (node (lf 1387172460461588500) (lf 8412724189696705167388) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12617996333166656897094) (lf 9150621011627589025888) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 206716307144808) (lf 8560009907512451268628) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 8043618172539944263818) (lf 102261695397899) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17248559289) (lf 109956934729780) (lf 17248559289) (lf 17248559289)) (node (lf 53332690018337) (lf 1130494776270176282) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 7674593214670058078230) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454621) (lf 1117015861950873696) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436416071) (lf 1035930175990972474) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 134705745166440) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7674701306558673305632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 145140366835716) (lf 3473785) (lf 936856486981271620) (lf 145140366835716)) (node (lf 1351139264859242508) (lf 126457528238156) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5436465223) (lf 9150621000632472748108) (lf 5436465223) (lf 5436465223)) (node (lf 7449960527) (lf 7010510422517748121612) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161191059) (lf 1008892087498440732) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629402) (lf 8043645201829859950636) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691900407449987481672) (lf 1130491476795719692) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 25502318700) (lf 8191102047635353419796) (lf 25502318700) (lf 25502318700))) (node (node (lf 103914386186389) (lf 109960223162440) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161600707) (lf 7114227764) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 1130507970812559392) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195163) (lf 8560181045397803286550) (lf 3195163) (lf 3195163))) (node (node (lf 11476967587) (lf 109961632350236) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013063) (lf 1035933474257289280) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407143526567) (lf 1130514570432561222) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375437) (lf 855785095276511268) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 8781695104366632828964) (lf 155659)) (node (lf 125905692565637) (lf 11543593004) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 981894675970031688) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 860261) (lf 5682263784414951669772) (lf 860261) (lf 860261))) (node (node (lf 112711552835717) (lf 10469212171) (lf 1044957171689521246) (lf 112711552835717)) (node (lf 1433767) (lf 136354072559706) (lf 1433767) (lf 1433767)) (node (lf 123159329734856) (lf 1117019159478976596) (lf 123159329734856) (lf 123159329734856)) (node (lf 679987) (lf 8781650055176219508748) (lf 679987) (lf 679987))) (node (node (lf 10470203524) (lf 1116987273641295883) (lf 10470203524) (lf 10470203524)) (node (lf 35738356244527) (lf 981879282807259180) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245001371) (lf 134702523645972) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018081) (lf 8191246162823429537812) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375596059) (lf 125351037141003) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 136347495776308) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504023779) (lf 134702523793446) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 7453232287984164061210) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3539301) (lf 7305793449980110340134) (lf 1335435)) (node (lf 319525) (lf 12482953274) (lf 319525) (lf 319525)) (node (lf 59928820162573) (lf 9150593976835685220424) (lf 59928820162573) (lf 59928820162573)) (node (lf 61030076801099) (lf 7305586270103599759372) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302667) (lf 1106004) (lf 7969930296323065118788) (lf 1302667)) (node (lf 12886311056) (lf 85767679016988) (lf 12886311056) (lf 12886311056)) (node (lf 119860928987282) (lf 8486511200076538052698) (lf 119860928987282) (lf 119860928987282)) (node (lf 1728691) (lf 7969687075554907602964) (lf 1728691) (lf 1728691))) (node (node (lf 85232590831888008332066826) (lf 136348502523956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 9150620983040286703660) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510338135) (lf 1130507970141470742) (lf 6510338135) (lf 6510338135)) (node (lf 3383707) (lf 7305631311597431685142) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293663) (lf 1035947770123173978) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027736550504854511682) (lf 1035930175722389562) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108474425541) (lf 1130525563669954602) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391803) (lf 7453223284083444187168) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 855785095679164458) (lf 4630814725)) (node (lf 102816082649251) (lf 13422461000) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724033677) (lf 1117004865827684428) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 6125039685380314759180) (lf 7315693613) (lf 7315693613))) (node (node (lf 1319057) (lf 1138794) (lf 8560262142076933308496) (lf 1319057)) (node (lf 170428463464486) (lf 9150620974244193681436) (lf 170428463464486) (lf 170428463464486)) (node (lf 48934106603593) (lf 1117018059967381604) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775456441) (lf 7305649324896429572116) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888236565) (lf 918839882200645643) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1117002666804314164) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 1130511268944838682) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326223) (lf 891813891356016662) (lf 3326223) (lf 3326223))) (node (node (lf 1008911880453079196) (lf 1117018059967332363) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436416069) (lf 900825484362317888) (lf 5436416069) (lf 5436416069)) (node (lf 56631493189671) (lf 1130512370872401982) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162439) (lf 7674737335355692335136) (lf 3162439) (lf 3162439)))) (node (node (node (lf 352267) (lf 3219847) (lf 1071964475802632260) (lf 352267)) (node (lf 130303739125901) (lf 14630469716) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 125351037157460) (lf 6375989323) (lf 6375989323)) (node (lf 1958062) (lf 7453250294686092181516) (lf 1958062) (lf 1958062))) (node (node (lf 12013756563) (lf 1116978478823964700) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 8486403088396713525292) (lf 105015911276715) (lf 105015911276715)) (node (lf 16644833497) (lf 134702523580428) (lf 16644833497) (lf 16644833497)) (node (lf 2056381) (lf 891813891221798932) (lf 2056381) (lf 2056381))) (node (node (lf 121506840682637) (lf 1026930672914726923) (lf 121506840682637) (lf 121506840682637)) (node (lf 8338874188302428700867) (lf 125351037157428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 1130517866417356832) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375389) (lf 8560226081394077073430) (lf 3375389) (lf 3375389))) (node (node (lf 12013854883) (lf 119857237147676) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035269) (lf 8486484164185122619456) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266394310) (lf 1130531063107223622) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244369) (lf 972878685588357156) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3211615) (lf 882806693175001126) (lf 548899)) (node (lf 125355399856260) (lf 13690830900) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221763) (lf 1117002666804412488) (lf 120410282221763) (lf 120410282221763)) (node (lf 991337) (lf 6272559594774731063308) (lf 991337) (lf 991337))) (node (node (lf 7527046280383705464964) (lf 1105972) (lf 7674728344649111994430) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 136354475212896) (lf 12819226795) (lf 12819226795)) (node (lf 123159329702032) (lf 1035947767908483158) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007267) (lf 7305586274501646270484) (lf 2007267) (lf 2007267))) (node (node (lf 1252047977422446610) (lf 9328820276) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 4228341807) (lf 94565114232876) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029609626) (lf 1130511268542185492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 8191291198819703324692) (lf 3162371) (lf 3162371))) (node (node (lf 10805829787) (lf 136348770959444) (lf 10805829787) (lf 10805829787)) (node (lf 918844288368394372) (lf 8486367067296275890234) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15504007331) (lf 1103490771497566246) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 7969759136447480545306) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3457383) (lf 7674737338654227218470) (lf 1597603)) (node (lf 162734700544036) (lf 126456320278586) (lf 162734700544036) (lf 162734700544036)) (node (lf 12249124497688531337228) (lf 9150620998433449492552) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13355938164705535475754) (lf 6051225687487578062860) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1433759) (lf 704523) (lf 8560262135479863541828) (lf 1433759)) (node (lf 483379) (lf 981870486714236956) (lf 483379) (lf 483379)) (node (lf 12544308436063486623764) (lf 9150612001129799385178) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958549) (lf 6125039689778361270292) (lf 958549) (lf 958549))) (node (node (lf 120407194837147) (lf 918836583665713163) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389089) (lf 105558753935412) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195679) (lf 1130512368188047382) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260681) (lf 6125057705276382412822) (lf 3260681) (lf 3260681))) (node (node (lf 10625756950164884652048) (lf 1117012562409111563) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126457260597382) (lf 1035930175722405946) (lf 126457260597382) (lf 126457260597382)) (node (lf 130307766132933) (lf 134703329247300) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522875) (lf 7305658338692754096160) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 882809992917844030) (lf 11074183301)) (node (lf 837764100167843978) (lf 126457259802696) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886822541) (lf 9150566957436944203852) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 7231844329804901122060) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 774704900767711243) (lf 8781695132953935151192) (lf 1543675923)) (node (lf 16644571321) (lf 94563637559340) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882121) (lf 138002266234954) (lf 66526426882121) (lf 66526426882121)) (node (lf 136904835801273) (lf 8560027921910960783380) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1279039888305635348) (lf 1008911878707740736) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 6644359235) (lf 1026932871938015284) (lf 6644359235) (lf 6644359235)) (node (lf 123710025212121) (lf 1130525562596212762) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277077) (lf 8191210135125922136086) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 1117019159478976523) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 8412634137495366893632) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608643271) (lf 1130522266477199422) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342663) (lf 8560262115688654241824) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1400971) (lf 3441021) (lf 999907981276201030) (lf 1400971)) (node (lf 12684992653) (lf 868436) (lf 12684992653) (lf 12684992653)) (node (lf 7449862223) (lf 1008926169741606996) (lf 7449862223) (lf 7449862223)) (node (lf 7449976913) (lf 7305766414088694906892) (lf 7449976913) (lf 7449976913))) (node (node (lf 46732801122323) (lf 837764092583575563) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224227824150620029098) (lf 8265060173910305767468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 1130512367516958732) (lf 1794139) (lf 1794139)) (node (lf 2105533) (lf 1071957876316946452) (lf 2105533) (lf 2105533))) (node (node (lf 8117288054694580748428) (lf 112155958018059) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55530505183301) (lf 1008926169741606964) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746397716005191840) (lf 1130496975964553252) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490077) (lf 6051252716781923729434) (lf 3490077) (lf 3490077))) (node (node (lf 8338730055520019054755) (lf 10469851164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249747652) (lf 1008911876761583680) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 1130534361910591562) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424597) (lf 7305766427282834440228) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 972878685722574886) (lf 1204357)) (node (lf 319523) (lf 15033172020) (lf 319523) (lf 319523)) (node (lf 981896882577490058) (lf 1035937872303800392) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835915977) (lf 7305577262904345001996) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647185) (lf 12482723851) (lf 7674737351848366751806) (lf 647185)) (node (lf 16040583343) (lf 15435907174) (lf 16040583343) (lf 16040583343)) (node (lf 5704933443) (lf 1035951066443415638) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 5903651739295679725588) (lf 2023651) (lf 2023651))) (node (node (lf 86871553228934) (lf 123154362794036) (lf 86871553228934) (lf 86871553228934)) (node (lf 864796144299262110) (lf 8412724198492798189612) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832853197) (lf 1130525562193559572) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 8560289130689348747284) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 126453166162006) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878649892996) (lf 8043681238323460374586) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 59930162520133) (lf 1071947978631921702) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424565) (lf 972878684917268506) (lf 3424565) (lf 3424565)))) (node (node (node (lf 172037) (lf 3457387) (lf 7969930279830390702118) (lf 172037)) (node (lf 58827831894059) (lf 12885606464) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082829) (lf 1035940071327039564) (lf 114912724082829) (lf 114912724082829)) (node (lf 893035) (lf 7010456379322219577356) (lf 893035) (lf 893035))) (node (node (lf 2214731789) (lf 15033171979) (lf 8191327255104513048646) (lf 2214731789)) (node (lf 102266595197074) (lf 8265123215508996046876) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232775720983) (lf 8486529217773582450784) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 7231844334202947633172) (lf 16712130791) (lf 16712130791))) (node (node (lf 102815008776339) (lf 981886982677020730) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953559225) (lf 105560230330420) (lf 12953559225) (lf 12953559225)) (node (lf 15034212510) (lf 1130531059885998102) (lf 15034212510) (lf 15034212510)) (node (lf 3244301) (lf 828753600967917590) (lf 3244301) (lf 3244301))) (node (node (lf 123705863954589) (lf 1035951066443415563) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964805) (lf 9150566947541339553850) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041039229092) (lf 134704134553680) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440961) (lf 891813892027105312) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1368199) (lf 3375481) (lf 999903583229689918) (lf 1368199)) (node (lf 1351104630041640972) (lf 13690912844) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898132620) (lf 8486529206778466173004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909419) (lf 7231862344203410636812) (lf 909419) (lf 909419))) (node (node (lf 5570256915) (lf 900805696441352220) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 1116987273641361452) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 1130484879725854732) (lf 66526963769417) (lf 66526963769417)) (node (lf 9187586568371679461560) (lf 7305658332095684329492) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88521223397525) (lf 105560230330379) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 5772050484) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 1130494776672829472) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227927) (lf 8191237156723686408214) (lf 3227927) (lf 3227927))) (node (node (lf 3422871587) (lf 94568469331996) (lf 3422871587) (lf 3422871587)) (node (lf 99135754527527676485877828) (lf 1008911876090396736) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135805324288199) (lf 1103496271069052996) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195211) (lf 7305658340891777351716) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 1044946176573243466) (lf 42334217805837)) (node (lf 1433647) (lf 15301640278) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 1117012562409111636) (lf 5436448841) (lf 5436448841)) (node (lf 202317522370664) (lf 7674728317161321299980) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10182836931262867980292) (lf 94567328809004) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559227) (lf 9150503889449974857772) (lf 12953559227) (lf 12953559227)) (node (lf 50033349713947) (lf 1130534357749841932) (lf 50033349713947) (lf 50033349713947)) (node (lf 1941725) (lf 7453367392674450538516) (lf 1941725) (lf 1941725))) (node (node (lf 8117414157133615890572) (lf 1035940071326973963) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926090784102505085681668) (lf 1117012562409111604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 1130511269615927332) (lf 1859683) (lf 1859683)) (node (lf 3244321) (lf 7010483408616565243930) (lf 3244321) (lf 3244321))) (node (node (lf 29140078338083) (lf 109962706092076) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 1116998268758081600) (lf 1663051) (lf 1663051)) (node (lf 7047274597) (lf 1130534362313244752) (lf 7047274597) (lf 7047274597)) (node (lf 3424599) (lf 8560172045895129923620) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 8560226089090658467876) (lf 155653)) (node (lf 29140078338053) (lf 123156845821996) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979623499) (lf 918844282260521032) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274569) (lf 1130534363252768862) (lf 7047274569) (lf 7047274569))) (node (node (lf 112710479126669) (lf 3506559) (lf 999917876880851032) (lf 112710479126669)) (node (lf 7449468967) (lf 125358956118106) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 125351439925332) (lf 114912724066449) (lf 114912724066449)) (node (lf 958547) (lf 8781559983183671934988) (lf 958547) (lf 958547))) (node (node (lf 10470203538) (lf 1026915279751708683) (lf 10470203538) (lf 10470203538)) (node (lf 12684992669) (lf 1035922479140995116) (lf 12684992669) (lf 12684992669)) (node (lf 12765570287405265141786) (lf 1130493676355878932) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 25636487262) (lf 7453376399873705295892) (lf 25636487262) (lf 25636487262))) (node (node (lf 6375612447) (lf 119852807913483) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 125351439925300) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913024035) (lf 1130534359360454692) (lf 6913024035) (lf 6913024035)) (node (lf 3522857) (lf 828753601236353050) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335431) (lf 3424613) (lf 7969849215037097885734) (lf 1335431)) (node (lf 126455045701766) (lf 105565599039546) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921869) (lf 9150566955237920948296) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080077512) (lf 8559955859918876213260) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1187975) (lf 13691314252) (lf 7674737355146901635140) (lf 1187975)) (node (lf 11678351504) (lf 900805693153017884) (lf 11678351504) (lf 11678351504)) (node (lf 6107586579) (lf 126450951569494) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 7010456383720266088468) (lf 2056371) (lf 2056371))) (node (node (lf 50031738724379) (lf 126453166161972) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844126878) (lf 1026915280154820652) (lf 105015844126878) (lf 105015844126878)) (node (lf 1826911) (lf 1130494776001740822) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 6125039690877872898070) (lf 3416479) (lf 3416479))) (node (node (lf 14966841503) (lf 1008926169741606923) (lf 14966841503) (lf 14966841503)) (node (lf 12027664488512367419458) (lf 918836585679126586) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 107598678058756990325784612) (lf 1130512369530224682) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408183) (lf 6125057710773940551712) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 8560289140584953397286) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 12885770304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 1026932871938097228) (lf 130305886871693) (lf 130305886871693)) (node (lf 893005) (lf 8191048000041778364428) (lf 893005) (lf 893005))) (node (node (lf 10805715085) (lf 15436177510) (lf 8781695123058330501190) (lf 10805715085)) (node (lf 4228276247) (lf 1008892085552283676) (lf 4228276247) (lf 4228276247)) (node (lf 12617996333166656897046) (lf 1117015860944126048) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 206716307144792) (lf 8781370836397368541204) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 8043618171440365453450) (lf 102263910383674) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197695649) (lf 981894675969933364) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332689952801) (lf 1130496975293464602) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 8560036930209727168534) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454609) (lf 1117015860944044043) (lf 123708011454609) (lf 123708011454609)) (node (lf 5973286983) (lf 9150620990736868098106) (lf 5973286983) (lf 5973286983)) (node (lf 61029942616135) (lf 134706147819630) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178821) (lf 7305793446681575456800) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 3506553) (lf 972885284000301124) (lf 1138699)) (node (lf 11611234469) (lf 13691076684) (lf 11611234469) (lf 11611234469)) (node (lf 6376005711) (lf 1117004865827848268) (lf 6376005711) (lf 6376005711)) (node (lf 7449960495) (lf 7305658327697637818380) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403111059) (lf 1035913683047514123) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814563866) (lf 864785693569187884) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136904298930377) (lf 1130493675819008012) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105595) (lf 8560036929110215540756) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186381) (lf 109956800512011) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 136347495596084) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961569) (lf 1130511269347491872) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244315) (lf 7674755344256643710998) (lf 3244315) (lf 3244315))) (node (node (lf 12013838499) (lf 112160655638556) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035271) (lf 105560230510656) (lf 128107132035271) (lf 128107132035271)) (node (lf 135805726941383) (lf 1130517868967493702) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457357) (lf 882806693040783396) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 828755801064947750) (lf 548875)) (node (lf 94569074278532) (lf 136350985551916) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 1008916274136907848) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032805) (lf 5903624713299868942348) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552966797) (lf 10470121500) (lf 1071978769453793374) (lf 112711552966797)) (node (lf 1564847) (lf 125359358771296) (lf 1564847) (lf 1564847)) (node (lf 1008921229187940496) (lf 136347495776340) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1666395640378834994) (lf 6051207677487115059220) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1237015) (lf 105557411659787) (lf 1237015) (lf 1237015)) (node (lf 4362592315) (lf 1008900880974135340) (lf 4362592315) (lf 4362592315)) (node (lf 120410684874907) (lf 138001058529300) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 8560181044298291658772) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112407) (lf 126450682986507) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 864793388674187322) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 138001058676774) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 8560036932408750424090) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3359079) (lf 7674728331454972461094) (lf 1597579)) (node (lf 7046750245) (lf 119859250413626) (lf 7046750245) (lf 7046750245)) (node (lf 12249124497688531386436) (lf 8486529204579442917448) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61030076801067) (lf 7674521151578461880332) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433739) (lf 688139) (lf 8191291225207982391364) (lf 1433739)) (node (lf 1466419) (lf 981870486714220572) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1008926170412744794) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 8559982885914686996500) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957989897477251082) (lf 136347495333899) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 21475368992) (lf 1116987273641803820) (lf 21475368992) (lf 21475368992)) (node (lf 6510338079) (lf 1103489670912180246) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 7674566193072293806102) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293661) (lf 1035947767908483083) (lf 53330676293661) (lf 53330676293661)) (node (lf 109964519030918) (lf 102261695610938) (lf 109964519030918) (lf 109964519030918)) (node (lf 128108474425509) (lf 1130531061228175402) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440955) (lf 7969732118148251156512) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 1044936280029069354) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 13422477384) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301325) (lf 8265123241897275113548) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 6272613637970259607564) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 16644104312) (lf 8560289163674697580624) (lf 14027071633)) (node (lf 170428463464470) (lf 1116978477548781596) (lf 170428463464470) (lf 170428463464470)) (node (lf 66526426882133) (lf 1117019159479009382) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775325369) (lf 7674584206371291693076) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888236557) (lf 105558753935371) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 112155823800372) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 1130512368456482842) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178773) (lf 936849887629803542) (lf 3178773) (lf 3178773))) (node (node (lf 8265006124671624773776) (lf 1117018061242564708) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57730333745221) (lf 900825485704495168) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808136231) (lf 1130514569895690302) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 8560181050895361425440) (lf 3211591) (lf 3211591)))) (node (node (node (lf 614411) (lf 3375485) (lf 909835988728627270) (lf 614411)) (node (lf 12684992677) (lf 15033172052) (lf 12684992677) (lf 12684992677)) (node (lf 7449731147) (lf 126450683002964) (lf 7449731147) (lf 7449731147)) (node (lf 16040902830) (lf 891813890684928012) (lf 16040902830) (lf 16040902830))) (node (node (lf 14161240211) (lf 94567060111404) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 900814490588217388) (lf 105015911276699) (lf 105015911276699)) (node (lf 16644776136) (lf 138001058463756) (lf 16644776136) (lf 16644776136)) (node (lf 2105589) (lf 936849887495585812) (lf 2105589) (lf 2105589))) (node (node (lf 103914386137229) (lf 1035937874786959432) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 126450683002932) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 1130525562998865952) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391773) (lf 8781587010278994346006) (lf 3391773) (lf 3391773))) (node (node (lf 15235080355) (lf 123155772080156) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906181) (lf 981890278997311552) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266394278) (lf 1130534361642156102) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342673) (lf 999900283352629284) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 9518817198302440800260) (lf 3318163) (lf 891813892429758502) (lf 9518817198302440800260)) (node (lf 1026915284114751620) (lf 688180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 981894675970048072) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 860233) (lf 828743704692031500) (lf 860233) (lf 860233))) (node (node (lf 7527046286980976582794) (lf 425995) (lf 7969876249829001691198) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 119853881704534) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 7674521155976508391444) (lf 2007251) (lf 2007251))) (node (node (lf 86871553228934) (lf 9328836660) (lf 86871553228934) (lf 86871553228934)) (node (lf 516155) (lf 1116987273641639980) (lf 516155) (lf 516155)) (node (lf 9224362949183415074970) (lf 1103490770289606676) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 8560226080294565445652) (lf 3187075) (lf 3187075))) (node (node (lf 10805829783) (lf 123154362794070) (lf 10805829783) (lf 10805829783)) (node (lf 8412634141899923931268) (lf 9150449853951027707962) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1035953273856082082) (lf 1130512369261789222) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522861) (lf 8191120065332397817882) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7969885243834116915238) (lf 7158066364012550996100)) (node (lf 1400875) (lf 12483117114) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1117002666804592712) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164705535279146) (lf 6125012663782550487052) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 783713206245867654) (lf 14630838362) (lf 7969930297422576746566) (lf 783713206245867654)) (node (lf 417827) (lf 1008892084881113116) (lf 417827) (lf 417827)) (node (lf 12544308434414017740820) (lf 1035947768177016922) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958517) (lf 6272613642368306118676) (lf 958517) (lf 958517))) (node (node (lf 102814874558611) (lf 102260219002891) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744825) (lf 105558888153140) (lf 141300197744825) (lf 141300197744825)) (node (lf 15034212570) (lf 1130514567211335702) (lf 15034212570) (lf 15034212570)) (node (lf 3326217) (lf 7231862349700968775702) (lf 3326217) (lf 3326217))) (node (node (lf 10625756967207516225552) (lf 1117012563684425818) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 126457193447558) (lf 8265123232001670463546) (lf 126457193447558) (lf 126457193447558)) (node (lf 128108474179749) (lf 134703463465030) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 7674593220167616217120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3473779) (lf 891817192172601406) (lf 13221666949)) (node (lf 837765199679471754) (lf 13422641224) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854109071898132676) (lf 8412724216084984234060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307430383788) (lf 7305631306099873546252) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1812111379) (lf 774704907143184412) (lf 8781695136252470034526) (lf 1812111379)) (node (lf 16644571321) (lf 981879282806980652) (lf 16644571321) (lf 16644571321)) (node (lf 53332287332425) (lf 138003608412254) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445854497302812360920) (lf 6272640663966070390804) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1279039888305635340) (lf 1008911876090232843) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5570650179) (lf 1035940071326974004) (lf 5570650179) (lf 5570650179)) (node (lf 123710025212113) (lf 1071941381562155034) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326229) (lf 7305793441184017317910) (lf 3326229) (lf 3326229))) (node (node (lf 2617548835) (lf 1117019160754192486) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 918839884214009920) (lf 5973352521) (lf 5973352521)) (node (lf 128108608643239) (lf 1130525565012131902) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408201) (lf 8560289137286418513952) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1663115) (lf 3473789) (lf 1044943977549987910) (lf 1663115)) (node (lf 15906218125) (lf 16643981396) (lf 15906218125) (lf 15906218125)) (node (lf 1712209) (lf 1026940568519524436) (lf 1712209) (lf 1712209)) (node (lf 7449944145) (lf 7453340366678639755276) (lf 7449944145) (lf 7449944145))) (node (node (lf 46731190509573) (lf 864785690750451723) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150620029082) (lf 8412634126500250615852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909905995) (lf 1130514566540247052) (lf 52232909905995) (lf 52232909905995)) (node (lf 2007277) (lf 7305766418486741418004) (lf 2007277) (lf 2007277))) (node (node (lf 8117414157133615939732) (lf 981896874993221643) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042054213) (lf 1026940568519524404) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746397716005126304) (lf 134702523777060) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522845) (lf 6125039693076896153626) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 136349911810076) (lf 1351717) (lf 1351717)) (node (lf 1044953874296258756) (lf 1026926275271098432) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870067985174806694) (lf 1130522267685158992) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 7969849213937586257956) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 999900283486847014) (lf 1335429)) (node (lf 385063) (lf 15301640244) (lf 385063) (lf 385063)) (node (lf 119860392116362) (lf 109958277021768) (lf 119860392116362) (lf 119860392116362)) (node (lf 136904835899593) (lf 7453151215494289850380) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 647199) (lf 12483387450) (lf 8560181067388035842110) (lf 647199)) (node (lf 12953444525) (lf 16643981418) (lf 12953444525) (lf 12953444525)) (node (lf 5704933395) (lf 123152416637014) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 6051225691885624573972) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 123154631229492) (lf 1269787) (lf 1269787)) (node (lf 105565935583406) (lf 8486511174787770613804) (lf 105565935583406) (lf 105565935583406)) (node (lf 14832853149) (lf 1130534358286712852) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 5903651740395191353366) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 7114244107) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 8265042167208377647162) (lf 1630279) (lf 1630279)) (node (lf 59930162520101) (lf 1130534359494672422) (lf 59930162520101) (lf 59930162520101)) (node (lf 3473717) (lf 1044936278955327514) (lf 3473717) (lf 3473717)))) (node (node (node (lf 303109) (lf 3506539) (lf 8560226090190170095654) (lf 303109)) (node (lf 58827831861283) (lf 119859653066816) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793849541) (lf 112157300260940) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742821) (lf 7231817308207136849932) (lf 7315742821) (lf 7315742821))) (node (node (lf 5435957261) (lf 15033524320) (lf 8560262136579375169606) (lf 5435957261)) (node (lf 1387172460461703204) (lf 8412697168098940895260) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48934106488855) (lf 1026943867457142880) (lf 48934106488855) (lf 48934106488855)) (node (lf 16645021926) (lf 7305631310497920057364) (lf 16645021926) (lf 16645021926))) (node (node (lf 120409073868947) (lf 1008908580441292858) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171361) (lf 1116998268757737524) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967062686) (lf 1130534358420930582) (lf 14967062686) (lf 14967062686)) (node (lf 3260685) (lf 7010510428015306260502) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454623) (lf 1035951068926492768) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259987013) (lf 8486511182484352008250) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003056068993060733092) (lf 138002669437008) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473729) (lf 999900283084193824) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1630343) (lf 3408249) (lf 1044939579503476798) (lf 1630343)) (node (lf 1351139264859291684) (lf 119860458373196) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8707854107422429315212) (lf 1026932872340865100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909415) (lf 7969732107153134878732) (lf 909415) (lf 909415))) (node (node (lf 10134659219) (lf 918820090991050763) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 837764095804915756) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792317210438565960) (lf 1130485979237498892) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445854496202495295672) (lf 7453232284685629177876) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88521223397517) (lf 1116998268757737483) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 119852807913524) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490641) (lf 1130496975696117792) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277079) (lf 8560172038198548529174) (lf 3277079) (lf 3277079))) (node (node (lf 3422904355) (lf 10469408796) (lf 3422904355) (lf 3422904355)) (node (lf 114912455614661) (lf 105560230494272) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805324288167) (lf 1103500669115629636) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244363) (lf 7453232293481722200100) (lf 3244363) (lf 3244363)))) (node (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 972891881070067792) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 15435874390) (lf 3154468903) (lf 3154468903)) (node (lf 6510223437) (lf 1026943867054456916) (lf 6510223437) (lf 6510223437)) (node (lf 202317522370640) (lf 7674737324360576057356) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10182981046450943836164) (lf 94563771711499) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107373) (lf 94563772039212) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224275530) (lf 1130485979774369812) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1941693) (lf 7674728321559367811092) (lf 1941693) (lf 1941693))) (node (node (lf 1302559) (lf 112157300195339) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 1026943867054456884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 1130512369127571492) (lf 6913040483) (lf 6913040483)) (node (lf 3277089) (lf 7231844337501482516506) (lf 3277089) (lf 3277089))) (node (node (lf 55528894275619) (lf 112161729380396) (lf 55528894275619) (lf 55528894275619)) (node (lf 50033081294923) (lf 918844280784126024) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032807) (lf 1103509466550960216) (lf 8121032807) (lf 8121032807)) (node (lf 3490135) (lf 7674737337554715590692) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 8191327236412815376420) (lf 286725)) (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 9150503904843137646664) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032805) (lf 1130534363923857512) (lf 8121032805) (lf 8121032805))) (node (node (lf 95118293049477) (lf 3539327) (lf 1044953873154637912) (lf 95118293049477)) (node (lf 7449600047) (lf 126458467762266) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 1117018059967332436) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 7969930265536739541004) (lf 811091) (lf 811091))) (node (node (lf 10000416900) (lf 1035922479140667403) (lf 10000416900) (lf 10000416900)) (node (lf 1564735) (lf 94565114216492) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 1130494775867523092) (lf 122610245066955) (lf 122610245066955)) (node (lf 25636487230) (lf 7674737328758622568468) (lf 25636487230) (lf 25636487230))) (node (node (lf 2080595991) (lf 123154362794068) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 1117018059967332404) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181459523) (lf 1130496976098770982) (lf 7181459523) (lf 7181459523)) (node (lf 3162411) (lf 7010510430214329516058) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3457381) (lf 8560145025396877279270) (lf 1597575)) (node (lf 126455515504774) (lf 112162668904506) (lf 126455515504774) (lf 126455515504774)) (node (lf 42336231399437) (lf 8486511190180933402696) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030211084331) (lf 8781316788803793485836) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1302673) (lf 13690830859) (lf 7969885260326791331908) (lf 1302673)) (node (lf 105564794618000) (lf 8486421093999130017820) (lf 105564794618000) (lf 105564794618000)) (node (lf 14698569923) (lf 136347495776342) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 7231817312605183361044) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 7113965579) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 9150611975841031946284) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 1130496975025029142) (lf 53332690034775) (lf 53332690034775)) (node (lf 3449251) (lf 7010483406417541988374) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627843104918) (lf 1008926172627337306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736546106405347394) (lf 1008908577555513402) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 107598678076771388835266596) (lf 1130514568553513002) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424567) (lf 7231862355198526914592) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3441009) (lf 8781650069469870669862) (lf 2483200005)) (node (lf 102816082665643) (lf 136352327729216) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301381) (lf 1035940071327055948) (lf 121510062301381) (lf 121510062301381)) (node (lf 892973) (lf 8781343810401557757964) (lf 892973) (lf 892973))) (node (node (lf 1187981) (lf 1106026) (lf 8191291228506517274698) (lf 1187981)) (node (lf 3422871575) (lf 1026906484061798428) (lf 3422871575) (lf 3422871575)) (node (lf 1777753) (lf 1035953265735155812) (lf 1777753) (lf 1777753)) (node (lf 141303956300009) (lf 828752501322055700) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8043618172539877081226) (lf 1116994970222805003) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17248559265) (lf 1008916274136809524) (lf 17248559265) (lf 17248559265)) (node (lf 53332287299617) (lf 138001058578458) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260687) (lf 855785094336987158) (lf 3260687) (lf 3260687))) (node (node (lf 864779649745649808) (lf 1117015862219309152) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7047028807) (lf 7527172407557188288576) (lf 7047028807) (lf 7047028807)) (node (lf 61029942616103) (lf 138004682702958) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 7969876233336327274528) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106507) (lf 3539321) (lf 999906881764573252) (lf 106507)) (node (lf 11611234445) (lf 136353133035596) (lf 11611234445) (lf 11611234445)) (node (lf 7449747535) (lf 119852807929940) (lf 7449747535) (lf 7449747535)) (node (lf 1958118) (lf 7453232280287582666764) (lf 1958118) (lf 1958118))) (node (node (lf 12013723795) (lf 85769020735499) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 900814489111822380) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136354476007624) (lf 1130494775330652172) (lf 136354476007624) (lf 136354476007624)) (node (lf 2056429) (lf 855785094202769428) (lf 2056429) (lf 2056429))) (node (node (lf 88521223348365) (lf 109960223178824) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 119852807929908) (lf 14161633475) (lf 14161633475)) (node (lf 123709890896033) (lf 1130512368859136032) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277083) (lf 7969930271034297679894) (lf 3277083) (lf 3277083))) (node (node (lf 15235063971) (lf 10469670940) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906183) (lf 8265123235300205346880) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805726941351) (lf 1130525565549002822) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 891813892295540772) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 8560054953404329705510) (lf 286739)) (node (lf 125355869642914) (lf 12482723892) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385855918090) (lf 1035937872303784008) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7047258185) (lf 6051198665889813790732) (lf 7047258185) (lf 7047258185))) (node (node (lf 6346382602072256233604) (lf 11543085067) (lf 1071984267011932264) (lf 6346382602072256233604)) (node (lf 1958063) (lf 126458870415456) (lf 1958063) (lf 1958063)) (node (lf 114912656949392) (lf 1008926169741606998) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023669) (lf 828744804740546580) (lf 2023669) (lf 2023669))) (node (node (lf 47830836371475) (lf 109960223064116) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592303) (lf 1026915279752052780) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956933029675210) (lf 1130507970007253012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248821441) (lf 7674755343157132083220) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596055) (lf 7114227723) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 864793388808405050) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 1130507971215212582) (lf 15369789603) (lf 15369789603)) (node (lf 3375405) (lf 828755800259641370) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3408231) (lf 7969876236634862157862) (lf 1335443)) (node (lf 860199) (lf 123157785346106) (lf 860199) (lf 860199)) (node (lf 12249124497688531386380) (lf 9150611991234194735176) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 61030076604459) (lf 8559964867118130970636) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 1138772) (lf 8560226106682844512324) (lf 1302663)) (node (lf 434227) (lf 1026906483659014172) (lf 434227) (lf 434227)) (node (lf 48933972254741) (lf 9150593986731289870426) (lf 48933972254741) (lf 48933972254741)) (node (lf 991349) (lf 8781343814799604269076) (lf 991349) (lf 991349))) (node (node (lf 85232590957989897410068490) (lf 136348770959412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691421881) (lf 900825483422728244) (lf 106115691421881) (lf 106115691421881)) (node (lf 6376087639) (lf 1130511268676403222) (lf 6376087639) (lf 6376087639)) (node (lf 3211529) (lf 8191075027137100775446) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293649) (lf 119853881704459) (lf 53330676293649) (lf 53330676293649)) (node (lf 1035937878814244998) (lf 981886979388653626) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307497681093) (lf 1130534359763107882) (lf 130307497681093) (lf 130307497681093)) (node (lf 3473723) (lf 8560027928508030550048) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 7453340383171314171946) (lf 11074117765)) (node (lf 783720904639398026) (lf 123158724870216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 8486484170782192386124) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 828750301761896460) (lf 15906676941) (lf 15906676941))) (node (node (lf 1712273) (lf 16643981323) (lf 8781650092559614853200) (lf 1712273)) (node (lf 170427658059798) (lf 900814488306352172) (lf 170427658059798) (lf 170427658059798)) (node (lf 53332287348809) (lf 137998776573974) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956185305) (lf 7969732111551181389844) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15944730714125) (lf 105558888153099) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 981896874993221684) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738332016672) (lf 1130514567479771162) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195157) (lf 972878684648833046) (lf 3195157) (lf 3195157))) (node (node (lf 1008911880453079184) (lf 126450951569419) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5973286981) (lf 918839882871832640) (lf 5973286981) (lf 5973286981)) (node (lf 13208364209916567371846) (lf 936853183950094398) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3227975) (lf 7969930276531855818784) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155211) (lf 3391869) (lf 936857586492899398) (lf 1155211)) (node (lf 11611185293) (lf 15301640276) (lf 11611185293) (lf 11611185293)) (node (lf 6375989319) (lf 7114244180) (lf 6375989319) (lf 6375989319)) (node (lf 16040902830) (lf 936849886958714892) (lf 16040902830) (lf 16040902830))) (node (node (lf 1220629) (lf 94561490010123) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 918828887621337132) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354476007624) (lf 1130507969470382092) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105581) (lf 999900282278887444) (lf 2105581) (lf 2105581))) (node (node (lf 121506572181645) (lf 109960491778120) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021443) (lf 7114244148) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746397716005191888) (lf 1130534359092019232) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440925) (lf 8191327228716233981974) (lf 3440925) (lf 3440925))) (node (node (lf 12013887651) (lf 125354795368476) (lf 12013887651) (lf 12013887651)) (node (lf 128107668971721) (lf 9150566950839874437184) (lf 128107668971721) (lf 128107668971721)) (node (lf 8781695141208057757862) (lf 1130517869235929162) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375445) (lf 1044936279626416164) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 909828290939273254) (lf 1106053)) (node (lf 125355869642884) (lf 704564) (lf 125355869642884) (lf 125355869642884)) (node (lf 112163810721930) (lf 1008916274136924232) (lf 112163810721930) (lf 112163810721930)) (node (lf 136904835916005) (lf 7010429357724455305228) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 253969) (lf 1138740) (lf 8191237178713918963774) (lf 253969)) (node (lf 12819226791) (lf 15301689444) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1117012562409111638) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 7969669061156398088212) (lf 2007219) (lf 2007219))) (node (node (lf 10134634630) (lf 119855827861556) (lf 10134634630) (lf 10134634630)) (node (lf 106115691405487) (lf 981879283881033772) (lf 106115691405487) (lf 106115691405487)) (node (lf 9224371956382669815962) (lf 1130512368053829652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 8191327227616722354196) (lf 3195139) (lf 3195139))) (node (node (lf 12819112095) (lf 123151745466379) (lf 12819112095) (lf 12819112095)) (node (lf 1026930679425286276) (lf 900822185693216826) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1130514568285077542) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 891813891624452122) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3391851) (lf 8191246172719034187814) (lf 1089541)) (node (lf 32438747504683) (lf 136351925076026) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510062301387) (lf 1008918473160163404) (lf 121510062301387) (lf 121510062301387)) (node (lf 13355929156955920744490) (lf 6272586616372495335436) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1187857) (lf 14630469643) (lf 8191291226307494019142) (lf 1187857)) (node (lf 12550824099) (lf 1026906483659030556) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486509076) (lf 9150621008329054142554) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2040053) (lf 828750302298767380) (lf 2040053) (lf 2040053))) (node (node (lf 120407060603027) (lf 102260353220619) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575585) (lf 981890277923356724) (lf 12953575585) (lf 12953575585)) (node (lf 123160269373598) (lf 1130517865746268182) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178765) (lf 7674584207470803320854) (lf 3178765) (lf 3178765))) (node (node (lf 10625756967207516209168) (lf 1026943869403299936) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1646665) (lf 8486484160886587736122) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 138001998348358) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 8560036935707285307424) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3506547) (lf 936853188446388286) (lf 13221798021)) (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 1008918473831350348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 7969714092754625363980) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 85771235524636) (lf 1812127763) (lf 1812127763)) (node (lf 2031801) (lf 1008900880973856812) (lf 2031801) (lf 2031801)) (node (lf 66526963769429) (lf 138004682154094) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854497302812360888) (lf 828753600833699860) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1279038238836817932) (lf 1026926274868150283) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6644392003) (lf 112157300195380) (lf 6644392003) (lf 6644392003)) (node (lf 123710025179345) (lf 1130534358689366042) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162391) (lf 7674728322658879438870) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 136347495776267) (lf 2885984291) (lf 2885984291)) (node (lf 7047094345) (lf 105558888316992) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 1130531062570352702) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457353) (lf 6272640672762163413028) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1155085) (lf 3506557) (lf 1071965575314260038) (lf 1155085)) (node (lf 130303739076749) (lf 14630469718) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223439) (lf 1035947767908483156) (lf 6510223439) (lf 6510223439)) (node (lf 7315726417) (lf 8781505939988143390732) (lf 7315726417) (lf 7315726417))) (node (node (lf 46732801187861) (lf 864785695783780396) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150619963546) (lf 8486421102795223040044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909905947) (lf 1130517865075179532) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007261) (lf 8560145015501272629268) (lf 2007261) (lf 2007261))) (node (node (lf 8117414157133615939724) (lf 981896878281670732) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55531042086981) (lf 1035947767908483124) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397715736690848) (lf 138001058660388) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3178785) (lf 6272613645666841002010) (lf 3178785) (lf 3178785))) (node (node (lf 3557072931) (lf 11543150636) (lf 3557072931) (lf 3557072931)) (node (lf 1044953874766045382) (lf 1035933474525855808) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 999913474338046032) (lf 1908841) (lf 1908841)) (node (lf 3490133) (lf 7674728330355460833316) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1044936279760633894) (lf 1597573)) (node (lf 843815) (lf 15435874356) (lf 843815) (lf 843815)) (node (lf 1679437) (lf 1117002666804428872) (lf 1679437) (lf 1679437)) (node (lf 136355080093924) (lf 7674512144379207122956) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647215) (lf 12886007872) (lf 7969930293024530235454) (lf 647215)) (node (lf 12953428113) (lf 774704904928591900) (lf 12953428113) (lf 12953428113)) (node (lf 6107619411) (lf 1035953265466703958) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 6125012668180596998164) (lf 2023603) (lf 2023603))) (node (node (lf 32437673631771) (lf 125351036878859) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565935583390) (lf 1008900881645305900) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101305037) (lf 1130488178931875862) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 6125012669280108625942) (lf 3260675) (lf 3260675))) (node (node (lf 14966579355) (lf 9329000534) (lf 14966579355) (lf 14966579355)) (node (lf 56629748359235) (lf 8486403096093294919738) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731139018789) (lf 138001058709546) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 7674701303260138422298) (lf 3506485) (lf 3506485)))) (node (node (node (lf 565253) (lf 3539307) (lf 8781587019075087368230) (lf 565253)) (node (lf 90067113590792198824411146) (lf 123158187999296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 1117004865827668044) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742797) (lf 7305604284502109274124) (lf 7315742797) (lf 7315742797))) (node (node (lf 270353) (lf 15301927012) (lf 8781623065464292442182) (lf 270353)) (node (lf 1387172460461703188) (lf 981870487788011548) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 47834326425623) (lf 9150612004428334268512) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 7453205263087864905748) (lf 2039929) (lf 2039929))) (node (node (lf 6862900449933387776138) (lf 1035930177937129530) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559201) (lf 918844280247222324) (lf 12953559201) (lf 12953559201)) (node (lf 1843297) (lf 1130491477735243802) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 7231871356900223533078) (lf 3326221) (lf 3326221))) (node (node (lf 106113677893777) (lf 123154362876000) (lf 106113677893777) (lf 106113677893777)) (node (lf 4899528773) (lf 1008908578226700346) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 134704671424600) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506497) (lf 1044936279357980704) (lf 3506497) (lf 3506497)))) (node (node (node (lf 598021) (lf 3424633) (lf 1071961177267748926) (lf 598021)) (node (lf 1351139264859291660) (lf 123158993305676) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8707854109071898083468) (lf 9150611993433217990732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 6272640659568023879692) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 85767678558219) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 7379562415175108132908) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900403601495457864) (lf 693631316280950796) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056411) (lf 7674593213570546450452) (lf 2056411) (lf 2056411))) (node (node (lf 121506840682651) (lf 1116998270033264704) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235326147) (lf 123151745450036) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 134702523744288) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326231) (lf 7674737329858134196246) (lf 3326231) (lf 3326231))) (node (node (lf 6644129827) (lf 102265050841116) (lf 6644129827) (lf 6644129827)) (node (lf 119310502125765) (lf 1116998268757901376) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608413863) (lf 1130525565414785092) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293515) (lf 7969741127546529169444) (lf 3293515) (lf 3293515)))) (node (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 999913478834339920) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 868438) (lf 4228243499) (lf 4228243499)) (node (lf 6510223433) (lf 1035951066443415636) (lf 6510223433) (lf 6510223433)) (node (lf 202317522337872) (lf 8191246158425383026700) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10182981059645083369476) (lf 981879282806915083) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685107357) (lf 981879282807242796) (lf 12685107357) (lf 12685107357)) (node (lf 1558297154224275482) (lf 1130488178797658132) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1810621) (lf 7969876226739257507860) (lf 1810621) (lf 1810621))) (node (node (lf 2214846491) (lf 1117004865827602443) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 1035951066443415604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181475939) (lf 1130514568150859812) (lf 7181475939) (lf 7181475939)) (node (lf 3326241) (lf 7305631313796454940698) (lf 3326241) (lf 3326241))) (node (node (lf 3557138469) (lf 11543412780) (lf 3557138469) (lf 3557138469)) (node (lf 58829174317131) (lf 8043699260418551283784) (lf 58829174317131) (lf 58829174317131)) (node (lf 7047274569) (lf 1130534362850115672) (lf 7047274569) (lf 7047274569)) (node (lf 3178841) (lf 7969885242734605287460) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 8560289139485441769508) (lf 548869)) (node (lf 125905692565667) (lf 126455380754476) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 109956934828104) (lf 58829979607107) (lf 58829979607107)) (node (lf 7047258185) (lf 5534689831825006821388) (lf 7047258185) (lf 7047258185))) (node (node (lf 112710479093893) (lf 10470088732) (lf 1071975470918910040) (lf 112710479093893)) (node (lf 1433771) (lf 14630600794) (lf 1433771) (lf 1433771)) (node (lf 123709085524113) (lf 126450951569492) (lf 123709085524113) (lf 123709085524113)) (node (lf 811059) (lf 8560289126291302236172) (lf 811059) (lf 811059))) (node (node (lf 85771907383428) (lf 94567328989228) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362592315) (lf 1116987273641623596) (lf 4362592315) (lf 4362592315)) (node (lf 122610245066907) (lf 1130496974890811412) (lf 122610245066907) (lf 122610245066907)) (node (lf 25636356158) (lf 7969885233938512265236) (lf 25636356158) (lf 25636356158))) (node (node (lf 4228112411) (lf 123151745449995) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 1117019159478976564) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181459491) (lf 101166210785318) (lf 7181459491) (lf 7181459491)) (node (lf 3195179) (lf 7305658335394219212826) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3506533) (lf 8781505954281794551846) (lf 1204363)) (node (lf 1035923583015338118) (lf 12482936890) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1008916274808094792) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564976683) (lf 7231799293808627335180) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1433745) (lf 13691347020) (lf 8560181070686570725444) (lf 1433745)) (node (lf 12886327440) (lf 918820093004709916) (lf 12886327440) (lf 12886327440)) (node (lf 14698569875) (lf 8412724223781565628506) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 7305604288900155785236) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 9329000500) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 21475369022) (lf 1035922479409578028) (lf 21475369022) (lf 21475369022)) (node (lf 6510338139) (lf 138001058545686) (lf 6510338139) (lf 6510338139)) (node (lf 3482023) (lf 7231844335302459260950) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 1026940568519524363) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854519879) (lf 1026922976333430842) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 107598678076773038304034852) (lf 1130517867088445482) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3359035) (lf 7305649331493499338784) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 8781695105466144456742) (lf 4630683653)) (node (lf 102815948431523) (lf 112163608428616) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323589) (lf 112157300277324) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 6051252709085342334988) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 868363) (lf 8191327260602071187536) (lf 14026940557)) (node (lf 4228177943) (lf 1035913683316555804) (lf 4228177943) (lf 4228177943)) (node (lf 53332287348821) (lf 9150621013826612281444) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456473) (lf 7010501419716539875348) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1286173) (lf 1116994971498381370) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545760) (lf 109958276907060) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401457315920) (lf 1130507970409906202) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293455) (lf 882806692101259286) (lf 3293455) (lf 3293455))) (node (node (lf 1008894837821505680) (lf 125351439925259) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933703852101) (lf 900825484228100160) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273252903) (lf 1130511271360757822) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 8560172043696106668064) (lf 3342661) (lf 3342661)))) (node (node (node (lf 221195) (lf 3187075) (lf 1044942878038360132) (lf 221195)) (node (lf 95119232770189) (lf 704596) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 123151745466452) (lf 5302214727) (lf 5302214727)) (node (lf 16040902830) (lf 8191102043237306908684) (lf 16040902830) (lf 16040902830))) (node (node (lf 14161207443) (lf 1116978477548142603) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 900814489246040108) (lf 105016045559963) (lf 105016045559963)) (node (lf 15034163400) (lf 1130496974353940492) (lf 15034163400) (lf 15034163400)) (node (lf 2056413) (lf 882806691967041556) (lf 2056413) (lf 2056413))) (node (node (lf 103914654638221) (lf 1008916276754251848) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235375299) (lf 123151745466420) (lf 15235375299) (lf 15235375299)) (node (lf 141302345441489) (lf 1130514567882424352) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326235) (lf 8191291199919214952470) (lf 3326235) (lf 3326235))) (node (node (lf 11476983971) (lf 10469687324) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013061) (lf 8412697187890150195264) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407143297191) (lf 1103509465343000646) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 936849888569327652) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3162463) (lf 855785095410728998) (lf 548883)) (node (lf 1026915284114751620) (lf 13422362676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 109958277005384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032777) (lf 6124985642184786214924) (lf 8121032777) (lf 8121032777))) (node (node (lf 7526974222789667537028) (lf 11543863340) (lf 7305793463174249873470) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 15033253984) (lf 11745452199) (lf 11745452199)) (node (lf 123159329734800) (lf 1026940568519524438) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056437) (lf 7231799298206673846292) (lf 2056437) (lf 2056437))) (node (node (lf 5838659603) (lf 5637570571) (lf 5838659603) (lf 5838659603)) (node (lf 532543) (lf 1035922479141011500) (lf 532543) (lf 532543)) (node (lf 9224371956933029675162) (lf 1103489670777962516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303889002688) (lf 7969930269934786052116) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6375858207) (lf 136347495596043) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878649893058) (lf 8412580091001303466042) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15504007363) (lf 1130511269750145062) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 7674611231267590848538) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3424615) (lf 8191237165519779430438) (lf 1597587)) (node (lf 860197) (lf 125356808634426) (lf 860197) (lf 860197)) (node (lf 12249124496039062568972) (lf 1035937872572366920) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13355938164705535475786) (lf 8781325796003048243212) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433735) (lf 1106006) (lf 8191327254005001420868) (lf 1433735)) (node (lf 3959857203) (lf 85769021194268) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 1026940568922259546) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958565) (lf 6051252713483388846100) (lf 958565) (lf 958565))) (node (node (lf 102815008792731) (lf 864793387331960843) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575609) (lf 918839882200645684) (lf 12953575609) (lf 12953575609)) (node (lf 105784551419033653416149022) (lf 1103490770423824406) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227913) (lf 8560009908611962896406) (lf 3227913) (lf 3227913))) (node (node (lf 10625612834976808796176) (lf 119856096428122) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035937878814244998) (lf 1026922976333447226) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307497681061) (lf 138001461477438) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506491) (lf 828753601639006240) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 8191210146121038413866) (lf 13221601413)) (node (lf 837765199746654346) (lf 125357748158536) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121509793800333) (lf 981896876067078220) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 7010483400919983849484) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 16644137080) (lf 8560289168072744091736) (lf 1204243)) (node (lf 1573049) (lf 918828887084269612) (lf 1573049) (lf 1573049)) (node (lf 66526963769431) (lf 138001460928574) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956054201) (lf 8191093040436098662420) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143888187405) (lf 981890277923356683) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1008918473160097844) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401054597152) (lf 1130517866014703642) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227925) (lf 1044936278686892054) (lf 3227925) (lf 3227925))) (node (node (lf 1008911880453062800) (lf 126453166194790) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7047028805) (lf 8265060184905422045248) (lf 7047028805) (lf 7047028805)) (node (lf 13208364209916567371814) (lf 1130517868430622782) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3260743) (lf 8560226086891635212320) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1269899) (lf 3416479) (lf 972886383511928902) (lf 1269899)) (node (lf 15906218149) (lf 15435874388) (lf 15906218149) (lf 15906218149)) (node (lf 7449731143) (lf 136347495612500) (lf 7449731143) (lf 7449731143)) (node (lf 7449976937) (lf 972878683977744396) (lf 7449976937) (lf 7449976937))) (node (node (lf 46731190509587) (lf 94567328546860) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816351084699) (lf 8043699245025388494892) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354476007624) (lf 1130511268005314572) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105565) (lf 1044936278552674324) (lf 2105565) (lf 2105565))) (node (node (lf 6936696433977169445004) (lf 1117002667811340360) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46734412161093) (lf 136347495612468) (lf 46734412161093) (lf 46734412161093)) (node (lf 8302034753247350751392) (lf 1130494776941264932) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3473693) (lf 8781695096670051434518) (lf 3473693) (lf 3473693))) (node (node (lf 15235113123) (lf 126454307012636) (lf 15235113123) (lf 15235113123)) (node (lf 972891882211819716) (lf 8486511185782886891584) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9076843046387410583718) (lf 1130525565817438282) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391829) (lf 1071957877390688292) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 936849888703545382) (lf 1138821)) (node (lf 1368103) (lf 14630469684) (lf 1368103) (lf 1368103)) (node (lf 119860459298954) (lf 1026930672914841672) (lf 119860459298954) (lf 119860459298954)) (node (lf 128108608659657) (lf 7231790286609372577804) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 385041) (lf 12483354682) (lf 8560172060188781084734) (lf 385041)) (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1026943867054456918) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 8191029990041315360788) (lf 2056439) (lf 2056439))) (node (node (lf 10604437638) (lf 119852807651339) (lf 10604437638) (lf 10604437638)) (node (lf 106115691405471) (lf 9150566939844758159404) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305051) (lf 1130514567077117972) (lf 15101305051) (lf 15101305051)) (node (lf 3219847) (lf 8560262109091584475156) (lf 3219847) (lf 3219847))) (node (node (lf 14966595743) (lf 126450683002891) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878448541828) (lf 900822185827434554) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139264581) (lf 1130525563401519142) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391797) (lf 936849887898239002) (lf 3391797) (lf 3391797)))) (node (node (node (lf 106501) (lf 3441003) (lf 8560181054193896308774) (lf 106501)) (node (lf 58827831877675) (lf 12885590080) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323595) (lf 1026932871938080844) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 828747003226963980) (lf 1941613) (lf 1941613))) (node (node (lf 139277) (lf 15033491552) (lf 8560226107782356140102) (lf 139277)) (node (lf 12550824083) (lf 85769021210652) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1117012562409242714) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007269) (lf 7010483405318030360596) (lf 2007269) (lf 2007269))) (node (node (lf 120409073885339) (lf 981886979388424203) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197744801) (lf 1026926274868150324) (lf 141300197744801) (lf 141300197744801)) (node (lf 123160269373598) (lf 1130525562327777302) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195149) (lf 7969732112650693017622) (lf 3195149) (lf 3195149))) (node (node (lf 106113677910173) (lf 1035951068658057312) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 981886980462428218) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041039229124) (lf 138002266783818) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408193) (lf 855785095008075808) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1237127) (lf 3252619) (lf 972881985465417790) (lf 1237127)) (node (lf 24741897609229) (lf 13690896460) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 9150593979034708475980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960551) (lf 828752500785184780) (lf 7449960551) (lf 7449960551))) (node (node (lf 3422773267) (lf 864776894657298443) (lf 3422773267) (lf 3422773267)) (node (lf 16644571321) (lf 94565113954348) (lf 16644571321) (lf 16644571321)) (node (lf 66526426865737) (lf 1103463281961631756) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445854497302812229816) (lf 7010510426915794632724) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1279039888305586188) (lf 1035933474257109003) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13356277955) (lf 1117004865827602484) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490649) (lf 1130493677161185312) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211543) (lf 7969876227838769135638) (lf 3211543) (lf 3211543))) (node (node (lf 2886000675) (lf 136348770959466) (lf 2886000675) (lf 2886000675)) (node (lf 7047159881) (lf 981890277923520576) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 1130534361105285182) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 828753601907441700) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42334217707533) (lf 3539325) (lf 936859785516154954) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 15033172054) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 119853881704532) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657385143260479568) (lf 7305793435686459179020) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46732801122309) (lf 94563637493771) (lf 46732801122309) (lf 46732801122309)) (node (lf 9224218816401005428890) (lf 918828889097732140) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909840411) (lf 1130525561656688652) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007229) (lf 7305793440084505690132) (lf 2007229) (lf 2007229))) (node (node (lf 8117414155484147122316) (lf 1008918473160097803) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042021381) (lf 119853881704500) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746396616225063072) (lf 1130507971080994852) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3211553) (lf 828750302701420570) (lf 3211553) (lf 3211553))) (node (node (lf 6778298403) (lf 102266124582956) (lf 6778298403) (lf 6778298403)) (node (lf 1044953874766045380) (lf 9150620994035402981440) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7047274597) (lf 1130525566220091472) (lf 7047274597) (lf 7047274597)) (node (lf 3539285) (lf 7969876235535350530084) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 1071957877524906022) (lf 1138823)) (node (lf 95668720124038) (lf 868404) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921925) (lf 8265123239698251857992) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108541542600) (lf 7969660049559096819724) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961593105864873607178) (lf 12886040640) (lf 8560226103384309628990) (lf 9961593105864873607178)) (node (lf 105564794618000) (lf 8412553052910864777244) (lf 105564794618000) (lf 105564794618000)) (node (lf 5839151123) (lf 125351439925334) (lf 5839151123) (lf 5839151123)) (node (lf 2056419) (lf 6272586620770541846548) (lf 2056419) (lf 2056419))) (node (node (lf 32437539397651) (lf 126452897726516) (lf 32437539397651) (lf 32437539397651)) (node (lf 864796144299262110) (lf 9150593961442522431532) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101304989) (lf 1130491477466808342) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 7674539171474529533974) (lf 3293443) (lf 3293443))) (node (node (lf 12819095703) (lf 136348770959446) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 900822187169611834) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280644) (lf 1130507971483648042) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 7674737332057157451802) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 8191327237512327004198) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 125357211287616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 981896874993303628) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742765) (lf 7453178237092054122508) (lf 7315742765) (lf 7315742765))) (node (node (lf 663569) (lf 15301959780) (lf 8560289158177139441734) (lf 663569)) (node (lf 11363716796102272647188) (lf 9150566931048665137180) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232641372183) (lf 1035951066711900256) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988130267224) (lf 7969714097152671875092) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 8043492070650799079562) (lf 1035930175722176523) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526433) (lf 109956800512052) (lf 12953526433) (lf 12953526433)) (node (lf 53332690018385) (lf 1130493676758532122) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 7305658333195195957270) (lf 3162383) (lf 3162383))) (node (node (lf 123705863938193) (lf 123152416636939) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933703852103) (lf 1026922976736215098) (lf 48933703852103) (lf 48933703852103)) (node (lf 9003074085041038983332) (lf 138003608961118) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522881) (lf 7305766425083811184672) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598033) (lf 3449251) (lf 891820490707484740) (lf 598033)) (node (lf 11068532857727317475340) (lf 125358016593996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465227) (lf 1035940071595622476) (lf 5436465227) (lf 5436465227)) (node (lf 7449960551) (lf 828753600296828940) (lf 7449960551) (lf 7449960551))) (node (node (lf 12013707411) (lf 981870486713761803) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629418) (lf 864785692092792876) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691900407449987498056) (lf 1130488178260787212) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056379) (lf 7969741118750436147220) (lf 2056379) (lf 2056379))) (node (node (lf 86322065875085) (lf 918844284206678088) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 125351037141044) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490593) (lf 138001058627616) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162395) (lf 7969885235038023893014) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 105563585773596) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 981890277923536960) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407143526599) (lf 1130534361507938372) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342667) (lf 8781397866791225835556) (lf 3342667) (lf 3342667)))) (node (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 1044949475108126800) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 16643981398) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 123152416637012) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 202317388120144) (lf 8781541968785162420236) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 85771907383428) (lf 1008900880973791243) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559213) (lf 1008900880974118956) (lf 12953559213) (lf 12953559213)) (node (lf 1558297154224209946) (lf 1130491477332590612) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 9445858999802391134396) (lf 8191237155624174780436) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 2214846487) (lf 1117004867103031372) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115943860034904068) (lf 123152416636980) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181492323) (lf 1130525563267301412) (lf 7181492323) (lf 7181492323)) (node (lf 3424553) (lf 7969714100451206758426) (lf 3424553) (lf 3424553))) (node (node (lf 6778363941) (lf 11543429164) (lf 6778363941) (lf 6778363941)) (node (lf 50032947060803) (lf 8265060189303468556360) (lf 50032947060803) (lf 50032947060803)) (node (lf 860263) (lf 1130531064717836382) (lf 860263) (lf 860263)) (node (lf 3227993) (lf 8560181053094384680996) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p37660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32bc2968c9ea4a718542dc524fa49e1c1c929887ca49f1b745bb852d16d91c8e3568723249e1b0442d925390de1ea4919525187c61232927c68f0d3e1b942fa860b0b722e0a391c6ad05621c8a923c2b1248d493636e8cb70a5a3292925c6dd24932a1c2968a7ca48f45fc170517da2fa1e9a42ec85f10b91d1e3a3809ea48b1fec40e88828fdf21bc3f752438d660abc15e52418836372a91fc2531b3d45fe193917f0f4d48f62948706a4770abc15d52399b9611ac6eb523780de1b7c128824f005a02c48c351cf8322473a10ac199042948d603786dd0dbe03740af8142a4670ac418982e0a3c3030c8f0487990f621e4383474d8e9a21a439652319a8618b46a6521f88da11a490f519f83360c8a67fc0a50152467a67eccff19fa33640a48cde99fb053c0a58cfc99ff33fc69e814d19c11e164338784a45f1b746d2914b1b4548b636e84171bc61074915c03700f948a60cf9222a44f1de4912c8570e5d488e02b8116a4431b74235846f243f36548a58d92a43b0aec8b982e0a43721ec3d34de38dba01cc8a5841719e210e46f152198d660aec8c186c0a42f12e464952159b2a172c6f0521390d21cda908c6dd1a8235342e5914b1a95440634586e122022132907c6ad241b1ca4383520ba1d2207a8d8c68b2362207a904c04d0119481e4348786a40b05f40a5809f00fa1cfc4338734a4071b7c32c8bc08e9311ac2378de08e431f4404f87210e9148063a1809ea3ff215c3e651af80da1b748d751fd869e47ee25f83a8a3f31b7429d51f78b960e928fac02d04a547ce316834f09ee103a10ac06f042947c68a58de4a3df1b7c0ca8322a3db01cc05951eb90ae1d628f4c75910ae1d0a8f3c62d1a65479603380691a85478e026820aa3c301b40b2919ea3bf219c3aa51a3813e468c39551dd80b2087a3b2c83f0ec9476e14a91b89af335e41de8d7a8093075403484490872377c6f88049069a004a8ecc5c10751475e19281aea3ab1b7c197831aa3a70c9418d51d1852a0c8a8e7c15b238547364348760a34f107436e914b087e10e46f58ddf1bf20d2c1db8713234d1c6e43387c88e2711840c4809f0e7e1d0c389871b0fce1f3423f85250745472e4348740a3931d0404f51c7832a1b7c1458335063d47163ba81b08e2f035438b51c38dbe1b748e0c06f028146868d0814b00da33e28dfc6df237b0a2c19151bb81aa027c38bc73f0e821d0c38987170e361dd43b08759036204a42928110a3731b7c19151b78eaa219c39551b58eee46ce434874ca36321ec42651af8872105a8d6c073083546ae43e883590de20d28d2c28b018a0a8a10ac6df0dba4692106c20d003608528d4c06f2349469e29d8e02a34b038c0a251a390ce1cfa8d0c1470292052c68d8cf9233f012c046519d8dba11b4234919b9bd6452c6f851998dbe0c6c1978dc4a32f464c6c1519580b20a548c9c1df043d211e33c87278e4e211a8c8c705231f43ac35f43ad80b60eb28c6c01d0062082a8c5c7050e5321e4394886b90d61b828c4c47308a5461e36f86dd063b01bc0a2431b863a02c418d47a389b211f430791588e470b843d387a90e521c8c3ca88590f460aec360822b059145ce8b987a6a30b07a40f586aaa2c70c042909162a307216c3cbc86f0f2d1c9642e87250f720c9a8c0c6b1092a12c28bbc6e10a9645dc436517f8e521ed240cc5490d62125440c87f1096145f639487b5065145ee3da87a190f61e828bcc5470fde45de43788168f331e6419487250f7145d643c917390f61e528b8c2bd226f1b8489b879890a3214434547f190be1fc28b7c7ed100721ec401516d838215da8b5c68b100e217c42851698dbe0bcc17a82b50499459e42f8798a2cb148404181bf02e9458e0de808302e9442634f86912211458618086fea2bf0a3c126515d8e0619dc8adc87910f621028acc6bf0a8e217442f8818a2af0c3c16451558d62132424a84aea2a700640178390a2a3078c0f09146a29f0bcc8a3807103c20a44126514d86be104a8a5c07306be106a36dc7090db5452607f802d04210bde36f82fb05ed451e36f82f6a28b0bfc37f51438f9e450641f875a8ba317442ec86aaa27f068408c513d8c8244ee35785a722731b84411913790be21c20f2c1e303ca1aaa89ac05b075544ce02d86d30d720eca898c6d109dd44be28e84589d2f3c5474b84bb1e1144b60cb8534a2571ae436c5129805e041a407c867101d449e06d8100839f147422e41c9839e02940e4512589c61b6a891c6510dfd448635a86daa23f1574248511d81920cfc153511b90ce1f9a88cc28d0cd5104e03984128ad715ac2b286fea22f156c2a986fea22b1244889c0a50a6d443e0398359221d0eb61ab83aca223065c2ae8536a21f10cc209510d8dc20c9c436886f0f6d442e29083030dfd442618091078a421bfa882c4030c7a13ec881c6e11006440643d886aa1ff0a4c12750fd83ce092a87dc63d080618ca87cc6ad0d82168442d882190de208287bc64b04b61a863708791109221ca349c6a10d26194487ac51d0dfd43ce2018500a1e303840758172a1df121c05950ed8d821c14875c85921d321ec43c46c38d5a1b0a873c6450cfd4396158830705bd438e0f3828f044d438629290df893a13ea86ec6430855436e322825aa1b3087411846bf8d5a1afa86bc47908fa315a86ac3a107b1) (ReplayFast.packedGroup 6 0x19c0d3810b034a02f40bd80a524b604443aa88670e6a1dd493b81b10a7a122c20e8449245633b293bc0a5015205240a58d0d19da012c934c449011d496e05686dd0a6615546e884bb24d2372269cc2190dbe0c6c1638d4701aa069c08581a5017a05ec05686dd028e496c0d8877910ae1cbc3ac8d3902220ed4299928d1b9e15546e884bb079a49da946c3b5015a0f041e492779b9249a46e3525b834e086436f831b0216069436e925a9a731ba437381a7043205d436f831b0216069429180bd00c200ec69c52358dba1d844348777243f496c0d851d9864a1b7c18d830f1b1937fe01b8dfea3af17043364dff829601ea6cacdad250e360a69cc0b124ca35fc0d182c71aed1f26058846708d63794701830d8bce19b210cc30d033a08646cb92b51afe4a2c6d4811b028202c405680a90dba08bc10f8dff00624aac20d8e030e6f18b46f7430d843206440cd817b016202a436e86df0f924a346c68d5923ae476469c8d85246e094c12a802d0062050c20d81471b2a01ac18688690e6e01ec94a8ce4861b1d043bb809f061a06ba69cc21923ae066c6c6928d023605040bd80b100d209f404f874310ae1f3469c8d950c5a47f63348d9aa3b300dc01c8ce5246a34126c9c03d079e018269cc21923ae34e405486dd2296106c6c9834906b212fc1d183bd1b1d475e36e921e8f9302c43e484710cd246723e4d28b1a72066c8ec87c90f9a1f3c4338857107e1cd43a1875b23fa49dc6cf91d704fe375c11792ab1ba949de8fe91d90f9a215c3a1928b032205ec93b8d5b017a08bc9598dab00d64aac04f92b7850a36b293bd1d90f9a215c3a1811b028206440bd80b100d209f404f80bd256618b493b51fda3b21f3442b87430322066c0bd92b523fa35dc6ab806904fa02f404f4d7981521b746be914b083635ec1a48359097e35e41d151fda5164ad46b851d9a3fa4aca113c0b1015a02a436e8dcb2296106c6e48031069212fc8ec8226a5674a2c0c8819b02f602c405680a90dba1b7c10f802d0062050c20d81471ace372c6d280bd00d209f404f873f10ce1dd418781aea3fb4a2c69c811b028202c405692b30c5a4ad46b8822f044a36ac2e085dd23fa368a95ac0b1015a464a959d2b31a71465e05880ad232d4ace05880ad043e08940ef85c123fa37a46f58d830bba08bc7024de98bce4aac6bd822f1bd14ac61de83a4a55f170411052ad864a0a9a955c0b10bae19b269cc2150432348c9458d250236050405880ad01521b7459c9255044a3484018822f083634e469985d70c5a34ea954c47123394a966b3914b1ac91a3e6ad92871aad086608d8141032206740cd817b016202a436e8219058e35846e982290436087405e8d77250e367c03486691bae11c4316809f1b961d0c8a5841b10ae37241a487cd23f5100605882a6843308543478cdb006e067469b92a3033634a414081911a3e02f40bd80b1254a027c3a088690e2a1cfc43387750e6a046c0a080a501521b7436f82190802050c0a381af00f60c94953c255053d100610a81911a3e02a436e802f019e037420d801319f634cc200814f00f91a3e10a819d1a6e4a8c0cd8d290502064468f80bd02f602c4952809f0e7e219c3ba9235045234843479208a54b01a40328d25252a336a951c6dd08d211b4699914b1a61475e0cd81911ac202f40ce8dd302f61b748eb8d0d01a2044425f8dc92296372c0358469013d475e0cd81911ac202f40ce8dd302f602a436e86df246a0374676814300ca051c04f846908c611b49168dca8d1f051c0c8821502f6348468f91d70d1d4a86145919ea39747ac3b148138026027c8e587148f17204c3c5529f81b644fa94ed29d1aa94a1e0f09286a27f015c89f529d85b636b294dc05701b64a6208ac05702294a660c981128fa31ecc3e85297865e0a9a94ac06d0dbe0994127529381b60412948c1e10415446e04f847f22361cfa947c039017a0524030874d01f14a3605e80b71ab2473c672528b80e2497a944c0c5053d33ae0a3814b241233aa943c6df00e2098c128528585b6049a941c0b72505340e01b80391a06482466c528380f60184940d2250e7149fe16d823ca4fb127429284fca4f7016459c5271816249c293cc06904791b0635686c0a4bf1b7c92f52778cd235b293ac87d0f5321bc3d45273a3d61de2938c0a5054d49be0629256a4db0324153473d8fd61ecc39e526b80b649a61ab83aaa4cf01440825265818a09b414f52638192498614482a6a41301b4062826d2411497e0f3828f04a5497650f89f194e203d44f8525b8a7a14ca38fc78b0026204c38f52599a6e1c0469d525784da0a8a92ac289043d494e360924f8dc2216c437886c900b1e6c3c0c8490f01050640283130281493602b80db0229491e1468668a43b19a469d4b398512464a402c6df1465050636f814114651a3e37486e7016202940c88805053d050692386df05621a3c0f981410636333c90e8b38828305046d791bf033635120a0c32f0281492e30a85ea82831a3c6a3833f249601bc36e86df028a49340a0524b833a492c6e9524d8dd21b9c016801901ba082c402c26d02f11e9e43e872390de2012347c2b10e46493c35982e10f4e1eac3d8887b10be1f043ca87a5110a0aec1648201043a1a3c92687068d1f1c1c347869f0dca495492986dd196614b465152558dba)) (q (ReplayFast.packedGroup 6 0xc41de92af07494a5e91f839b00ba4a2c10c817b08de11b423087491aaa36b48cc8e031bf246bc6eb8197034233e416d8d6d1a76052c8ec4d3f8dba0e941a785331a7d4a368fe8dd3032a35aa943d1d51b7d49de8ea8d26a4b748943f451438222450c1d341dd83ba076c920c64b220148b613e82db001e004409684070485487620d8031043d36be2358dae9a7f02a436e8def2296106c6f2834906b234fa6d7c6dd1b5e11c490e42c385864402915c19724431c046d4521d88de065c6c74717a29637ba113c17b0e2e027c3a188570f9a089a908c05d2516367c10c91e501521b7401d81d5002608fc1a492058c5a49028f8c05d233b02c4056821e8e931d246f584671be137fe6e981a11a51377639f809e9ab346bc6e5405d816219a402e4d1d85b62eca38bc6dd08d211b46e5839fa296372202ec39f033e0174389c71305060a146c647139b360a046eb405d9a3a0e7c0c9819f244202c405486df00ba366c6b68dd71c061c4c6d6825303c208a46c1471384323554033817b233a027c3a088690f0e1d8405280a90dba0b6c0eb823d04aa4684093812b001e000c27b8df12296105c20d8deb083a0d649028ddf19f20ef48d787131bf1017668e839f033e488410c86dd00ba365c6e98d510e2e36a416d8d5908d611bc6c7d1f11bdd356638b8da903ae08646a8806702f602a436e809f0e821d0c43488570f0e1f34121862d1bde452c20d8de506920d642e58d3fa562377238bc0b101521b7c129868f83c208a46bf405d88e2347410c817b01521b7402e81411a821a3c8f28d432462027c316914b08361d0c9088d4b06920d6442b8d490f9a4ac2347c219250e08a469f405d873e064c02e87171ab208a43474d3d8452338a38bcd1d00ba0e7c0cf871708e205ec033809f0e7e219c39a80b101521b7c69c824f252a4a1c12a82291bfe338a69cc7011b3d01762388d1d02f6019c04f874310ae1f343a088690fb21e1c39f88670e6a0e7c0c9819f01521b7469c914b082e106c20e83491a7a0d6423991af243a363c02e8cf1029648b26c7c0671b1e339401e814b00f9017603385cb074a01741de920519dd48766ac8d651ac647be2e592b09a7b02a436e839f033e064c238817b00ce027c3a088690f0e1f6469c841b0692452c3a188570f9a34f46ac8d691aca0f048fb4d3d873e02a436e819f08e205ec033809f0e8221a43c387d91a72105c20e914b0e7e219c3f387011b9e37242a183c108fd34e603384710dba1b7c3808d8d2456333c6e584f71a5b18b45db823f081a103c16e925a999b1b7436f8ccd1ac1348e3168bb69a3b0e7c0c9819f2442086405886dd0dbe02f405b80bf1a7a35846b58d6d19c235a494a91af1ab633366b382db0c5a13dc5db439f873e02c405486df1a463334692825303c208a46904ccd873e02c490e839f1a4609ec9108d37254634e410c8d1d00ce33340bd80b10dba1b7c6968d3309ee18b45db870105ba34a48f78d1f017a027c3a088690f0e1f6411f840d081e496e325835306aa4402696cd3904323474033817b01521b748a5841b1a6200bc00e834906b2172c696803d077a0e943e587cd10d2215c38a87430026027c06980bd016e33ec68f8cdb02ca0402910c39f0342348c10e839f0342348c91f82191a3a068c69482291a424a1c69282db1a72019c14081971a3e02f40bd92211a761b7434f86970dbe090c5e087870be621a48a587411a6611ac04f522183420e7c91f86591a7534e605880a90dbe07440eb82531a490e7e69c82c7073d36be36e846b08de4a921cfc39f244235846d7833f24e1495e3168d9ea44302c41cf91ef014a02c494b8d5ea3fb065c0d18d60909f21bc427868a9aeb095411e4d6f8ad235161f084909a7302c48fe839f1ab2065c6cb80b123de1c5e3808d8c873f34e41cf871723aa362a682c357072133ae12a8cfe8e2f068c8ea8dbf0e2e08a46ba47178432351403380bd02f602a49438ceb1b3a06bc38b827b0ef6027c41f846308d211b439d922d1b6d0e7e0d3810b0432069469c80bd073e35046c68d6f19ca48840a38d04a47f02c433452219ade339410c8d41017a05ec05891d905b64a546c24d6f843235040338d39017a05ec05880a90dbe052c0d791d90ef60b6c41f8d850e76093c12a803700f53416033817b01624a549048d851ade09f416d81d523b205246828cff04aa08f433487871b3621a491091c8a3b303540339235024d0e7e0d38219017a05ec05880ad0dd21b9c1638d472456019c06a91d9028e05d40d787790ef64a5442b883f1b3e1c6439787590e8a09ec088809f247e018400983b5073e0d241d58dc8a47f0294058803b24ae35da8ecc2c7247d34e636f8325063647641638d39247f1d54915923f24b600dc01d8ced241235da92dc2191a8e035403381a70216069405e80ad01521b9c36e86e300c21cac433871100260d2420d85331b9615dc1a6834f1b8e37241ee83aaa47f1d5410c8d4701aa019c0d3810b034a02f405486dd24b6018439588670e22004c1a4841b0a66372c29e923ea4b702940548035006e00f467692691b8d48fe10c8d4700ce02f40bd80610e561cbc43388570e221de400981b1069a49dc6e3522b816202a436f81d103ae48fa3aac1a7021608640d286dd076a4a346e787551b8e0f346e885550a651d5610c8d4701aa) (q (ReplayFast.packedGroup 6 0x4a5c0858d551a8633f413f809e821707dc91f805d25161b7436f8227024a1d6c5db810b0346367c6eb8d21167318b46e5410b8dba089c09286df0eb62edc085923f0432069432c91988eb7089c092810b03ee05ec59c875b034647f48ec8d288eb7089c0859297247e086402e928b23ca05ec0d2919919c6027c13f875b01aa3492671cb39044e34fa59cc22702164a5c91f81211672068c3ad8ce2844f042c0fb923f00ba4a2c36e81a7032a4a346cf8dd71a4234a425f8dcb0c5a13dc6494125844e042c0fb9297247e086402e928b23ca05ec0928d49013e368436e81a51a0e46626a4c10b03ee086402e928b23ca05ec3a088690ec204a406a92771a510496113810b03ee4a5c91f821900ba4a2c8f2817b024a352404f875b1b43068c6bccd9f04fe375a3adc05d251608640bd80a90dba06948cc827f1a4a36a425f84f7022236943ad841b107e0d241ac87cf07460ef46d04d4983ee05ec36e873f10ce1dd469f921f23f934fe39f88670eea042c10c817b0dbe06948ea8d5f1a4f474c0d7410b83ee4a5c91f821900ba4a2c8f2817b0216067c6ff8d9f1bae09fc04f874110d21f6469091f31b95348610c805d2516479494b817b03ee48fc6eb8d9f04fe027c05880ad01521b7468dc41b25460d646e3422783ee48fc10c805d2516479436e8123023e346c0d38193032a4a346948d9f1bae12fc13f8c930c5a089a68dcb39034648fc59c9199033e017494586dd19c6341e13f8d251b5212fc3318c9299c72ce40cf805d23aa4a5c10c928b23ca05ec04f874310ae1d646938111097e36fa59cc14703ee4a5c91f821900ba4a2c8f2817b1b3e375c6b0827f0292052c04f8d0d19da1d049048cff10d235dc12a87150f0e48420fbd297247e086402e928b23ca05ec05692a5013e1d0443487610f0e33f46718193032e33bc0fb8d07024e340c00680d301aa08f467d825516724784690825719b5341e02e928b04324a7416d922a99df4794677812d01aa4962677d29d05b648820fbc1470432017494591e5252e05ec91f92a5013e33f46718197032607dc3a188570f9a1d0443487870ec202b40918d0319de341c59c8d1b1a7e095411e8d1103aa348269fc0a501521b9c36e86e5011a024c00e804f0836114a68dd2b90e0233e2683c075029a4ae43808d1a99df02b4058817b00ba086494591e5252e48fc952809f19fa338c0c981971a064afc0fb874310ae1f343a088690f0e02a437386dd0dca2ce468392c525964b1c688825519fe33bc95a84589a23086402e928b23ca08f412081d51b0635fc3168d789a0f02b4058805d247e086494591e5252e05ec952809f19fa338c59c80a50dd21b9403a82771a0e06ec14f4d0783ee341c1da83c30782139c6f94d078432017494591e5252e05ec91f92a5013e1d0c42b87cd016202b411285c1074e14b469f4d03a44236b267ed297247e017410c80b1015a02a436e92b708364a8c1ac8d4899c7086402e928b23ca4a5c0bd923f254a027c39f88670eea338c67e8dad24d2356a67ecce30432017494591e5252e05ec91f92a5013e1d0443487870ec2029405882db024e003411e82550545338e10c805d2516479494b817b247e4a9404f874110d21e1c3b080a5016202b4054814719c6340c67e8d0705b64afc096800d01a608f46888255009e0232683cd5b0292341a681cce3028e07dc10c805d2516479494b817b247e4a9404f874110d21e1c3b080a50152340c16d91f1025a4b24007800d258a08f412a808d257a0f0467a4d03828e07dc10c805d2516479494b817b247e4a9404f873f10ce1cac6d38d5b0782052c67392091ae233ae01d806099c7051c10c805d2516479494b817b247e4a9404f874110d21e1c09191f125924b0c002803b1a0635c46718ceb04794b0e0fb821900ba4a2c8f2929702f648fc952809f0e7e219c39592c30a7a4b346b483c100c14b3610c805d2516479494b817b247e4a9404f873f10ce1dd418781b2a5871b7429992c2a597349466d8d2119fe35d60ea8d74a593052c6ad8d5703aa095c11e52c3a47e08640a38305034a4b0c0a4814b25924b1489352c99a361c0468c52c7814a02a436e8417011e33cc27b8cf6a58b0174945923f254a4a5c10c91e502f602c4056805300964afc67752c380ba4a2c91f92a5060a4a5c10c91e502f602c405680a90dba35b46ad8d6b257e33346b192b586b2106a8f8d2b500b907de10c805d2516479494b817b247e4a9404f873f10ce1dd48f892b7258636b46d2922b1ab64abc0fb9269a55648820fbc34f0e8221a43ec87150e7e219c3e192970432017494591e5014a02a40a381492412341c6b8804b007649a40478da1083a0ef4204837b024207dc00952c3a47e47c495b821900ba4a2c8f2929702f64a9404f874110d21e1c16d92c3047a095496052c380ba02c405681d1043d4b0605280b105454af610c805d2516479494b817b247e4a9404f874310ae1f3405880ad25794afe04f874310ae1f341de834b257b0e9495dc5c104494ae669b8d1919ee03540a68126a56f01749458219256705049188d54a56318b42075269814a02a493452ab843201749458d4302f64aaa957c05d2516356c10c8d4302f6339c0a587011b524aae0d08d2523b20c1c0d752a584fa4ada8f8c0a90dba106c01891f0a5471d0c42b87cd0692) (ReplayFast.packedGroup 6 0x359c02e928b1ab648fc6b6862d0dba1b7c6b0810b05b60d345db8d6307fe11245d1410b800a02f405b8ce1017e35a48d78d6700ba4a2c6ad923f1ada18b404b821923ca358466682db1ad6068468f80d5001a355c0ef826d23c5003601d81d50e3e090a002c05d043202c436e810b000a352c8a5830d256d0016085821900ba4a2c8f2817b016200140068193032a065c66887c9013e1d0443487610f0e1f641fe830d0dba0ff48a58cd3009233f406a812d05b60b746678dcb0c5a4ac4206801106a60d54920823e809334ec0248dd687fb34c46d18dc90093035416d812c801b0014085821900ba4a2c8f2817b01621b7436f8ce303460684668923f001a10148a5804907fa1d844348741013e33cc91c82db176e47643308d6c87fb04a409580d505b634a2024c0b100ba042c0d18cd104324a2c8f2817b0c4a1d6404f400da47e338c0d081a3000a042c10c805d251647940bd86dd0dbe051c67d800d0eaa452c679923901aa0b6c5db812d0cc21d8c6b6822710ae052c22f83fd0e3233e46fc8ba10092465a3aacdeb1aca1d24232814b1bc500360a38cfb247e02c402e810b19c6068c66881a1000a086494591e502f6029436e809f0e7e1d0443388690e561d843c387d9001a33c48a58cfd01aa04b416d8d611b961d549588cff800e018267ecd291a6648b49584cf19b920b6c6784cfba47e02c402e810b19c6068c668928b0c4a33f2671c05d2516338c91f80b1021633448cc827f23aa3672671d23f00ba042c3e4800504324a2c8f2817b013e338c8ea919919fe33ec36e914b0432017494591e502f6027c3a088690fb21cfc433872b000a341c9588db69a0f02b41a480070756340e1da806099ff042c6da4cfb80ba4a2c6ce4ce38e8221a43ec87870ec247940bd86dd19c604ac094800f19a60b6c6e48dd722964ac46e54ce382f6029405486dd028e334c0068ce31b9235848a581490296372c6868ced0c5a012c206841d011d338e36e86df05b633c45db914b0e6f1c0439b400d9ada375c8d082db04aa04b4006823c99a7340c6cf472f8e0236b2002c10b0432017494591e502f602c405680a90dba00140ca819703ee334409287c9013e1d0443487610f0e1f6491f872f22961d6c0ee82418e0237ba0eec2db0c5a13dc27c922d0482090c2058cd303b91e2669b84f71a651d6e70184f7044d1cbe36e8de509ee48746f04005821601740bd80b10dba1d6c0d181a1000a33443c48ce3080a452c186923905b633cc8ec872e99e734ec2358d32880b06840d1810b0432017494591e502f6359491a840499c74a2c6d1830d0c493346668827d04fe37241868dd699a34a2c6cf8da3061a4a923c4c0050eb606840d1810b0432017494591e502f602c436e809f0e8221a43b08787080a452c18687590f12049c00680d50486479c69d47898eb600143ac873f10ce1dd40d1817b0dba0b6c90f8d608eb31cfc4338775034601749458d9f2556356a202cd311b46372406a9284800b001491f84050e5f36bc6b6440580ba4a2c0858625013a048409181470432479405280ad0292052c202846508d6378c68b8cf31bc2482467f8d7d04aa00ec0ea823d0f12215c38c872f002601841a483b5075510160a5809d0242048c36f8227234233e422f840507f609541368df9174609046c180490f12215c38c4625a45e11ac6d640058eb6068c02e928b19c60014161d2a51af100163ad81a319c6048c0a3810b0432017494591e502f6029405486dd013e1cfc3a0874310ce21a442b872b0eea1d843c387d90eb233f4678914b000a35b48fe8d67245a18b42058241083a01e412a809319c100160908123028e06840d1821900ba4a2c8f2817b0dba05240a58cfb02221274299853d0366341c00286250c5618b46e58cd10585001610c805d25164794121830f000a1d540304d07861e375a67dccfb19b648249654cf1828e35940a4814b1a2a33c49048cff1aea35ea67ec21900ba4a2c8f2817b013e1cfc4338775021602c40568d9f1b4636b495792091ae208bc11285dd1b55338e0a3810b00ba02c4336830d1aca052c67892091bd11d6e085821900ba4a2c8f2817b0dbe04943e4875b034a338c8cc827f013e1cfc433877519fa341c6938d6a9a0f33f402e928b0216049410c875b034a338c8cc827f0f9247940bd86dd09ee341c8a58d67237634ca683c10b0432017494591e502f635948dd8d3099fb086402e928b23ca042c3e4817b024a1d6c0d28ce3233209fc04f874110d21e1c36e81470246341c67e8de49a0f048c0a3821900ba4a2c8f2810b0f9205ec092875b034a338c8cc827f013e1d0c42b87590f9a1d0443487870dba13dc683914b1ace34cc0a4814b1a2e33cc9048cff04aa3442683c12102f634c4296811099c7017410c81a523aa042c058830d1b691d6e02e810b0f924a2c092821923ca05ec36e819f03ee0b6c13e809f19c61d0443487610f0e48fc093800d04861d6c6f28e0322961cda3adc10b0eb51f2605886dd0cd24aa46f287c90e2d338e0a3805d2516042c092819f03ee09f416d821923ca05ec36e809f0e8221a43c3923f19c637947018cfd9ad6452c0a4814b1bde346467b862d19fe09541204ce383ee1d6e27b8701044f1b748cd41f78dba37246e9914b09ee372a092d22f09ee36a2085c21900ba4a2c8f2817b247e)))) (q (q (ReplayFast.packedGroup 6 0x1d6c3a088690fb20f0403386dd0dbe380c6f88d9b024212dc20485c705b637f420f8e0517320fac6ef4405869e1012207c461248e1d0c42b87cd0e8221a43ec873f10ce1cac36e8cf1081e01cc20d83490cb61d6a207c3c108c20e6c085806719fe1d6c90a8657081d33c623986e30dce15cc08586dd0dbe380c6b681210a863472671c39b07460e9c1a4834f127a48546f84ce18be6337e2e586591965336e67683fd1b3d334e67f83a2999b027c8f4811097831b7c0be83231ac12e7e062875496731b7488891c71b9d24f636e91ac8eab016414480b28e3f1b7434791111ab60ff4670468f99ea0ff46d346259b5a0ff467c4419879211fa1ffc0730dba106c1ac8025082e1b941448125016603140e7430d852e0c320fbd2270365077614b86688217045c08541219b5a01c492f8d9b0452365208bc6dd000a14ea085d24703ee048408581dd0023045c033818705b6004208bc0b7017e1d52008c6dd2296380c6f2846f04fe027c3a188570f9a045c02c874110d21e1c0028289024a37dc00892bb0eb5004613f80110cb2090a08bce031bca001434f86970dbe365c2f985cb127a0b1c08b8d36821707dc0908da900e60a1c0854121a48e07dc7018def024202f405b8d6b19ee471c6e983fd1b5218b416d83ff051244746df43ff817e37dc70183ff0cb61a7c34b86df1782017c2f583e3173d0ffe6cb8e030d3e1a5c36f8de50be6172c5e043fd850e4a52090c1f71bde04840eed2871ba5048692381f71c0611ac0338187050a027c3a088690ec21e1c3ec8121251607746d44121a48e07dc701846b00ce061c142809f0e8221a43c38d97024236a431682db03ae090a090c1f7248e380c2358067030e0a14090809e843318a4880412180e21d0443487150e7e219c39a81f700ce1b7c1439295049e094c67b825503a200dc5d6807b07fe048400941f7a48e001410c83fd03ee1a3c20c80bd016e02fc312829519a5106692392a900ce06241fe821903ee1a3c3e4827f013e1d0c42b87cd0e7e219c3f3800505121062347c18900ce0a2434741f78432491c59c871f03ee02dc05f828b0c4907de923821916721c7c03986dd08360d641a4827925520624033809f0e86215c3e6828b248e1f240fb8d8d23de371a38fc0730dba106c1ac834904f2452c954818900ce333404f80b7017e1c0438f4ccd8e021d0c42b87cd255237ac6ef83bd0a5a0e8a59cc219000a2ce466680bd016e02fc3128cd3824a471c6b44ccda48e4aa4033818907fa2ce43e4827f013e1d0c42b87cd0e7e219c3f38219000a10660928ccd0dba452c00286df0832372418f832f1b69049603986dd0249333600286df0646373a59cd24704320ff40c480670d1f1c04347472f86b2031422e468f8d1e02dc05f871e8d1f09f4954809f0e7e1d0c43388570fce1f3436e914b1bd601cc9548005083237e4092c0cd024a106a20cc3c100e61b742968527074611fc1a4841d08310ff600286df0e5e0ff494591d11b3d0ff634782870d1e491c39787c90432001436f83fd16721c4c141831f065e362a59cc6dd00e61b7c1298031083210740f0824f04aa1a5c8a5869f0be64aa40c48067013e1cfc4338735175a2ce404586590cb6480c0918ac68f9346646eb468f8e5e367c347872f0516367a397c7c9050e491c39747c98432491c1fe87c925161cba112c05904490ff603980050dbe02d405b80bf07fa094c5d9c02301651f2692383050e260864954818900ce027c39f88670e6a1c043e44bad806e01fa59ccd3d19c91f260398067000a1b7436f8dad049e094c12a803103c210646c1841d234e00ec03f8cf88433491c27b821916720a2c6e5421989ee491c00286df0f92086259cc4f70f931c046f8478988be0d3c3adc3c107491a3e00291b882171b7c92f810a84330c8c6e54125804a02ca085c2530d1e365a02ec6df00e20a4c12980310dba106a006c2930cd100160588219000a02dc05f800d19be353c8d78669256d003600280bf016e02c436e86df021606540cb800d1bc60494334805d0eb6374c6f78e0305b6348a3adc05d024a001405b80bf001a378c08581950dba1b7c3ad8bb70f121c0459c4789824a1b7c36e875b0162001405f86690216064c69d8df9175a12e42948dfd0ad22eca3adc05d0162001405f800d0cd2049405b8de3021606540c986dd05b634a46eb8dcb0c5a1d6c90b8dd08eb7042c0ca8005017e003402e82db1b9e1e246e4405d81620174334810b032e06549458cd2824b001405b80bf001a378c0858197032a02c40fb86690eb60904006810b032e02c402e86690eb64a2c092819503ee0b6c36f862d14651e260528d6e8eb315a4248400d8216065c0ca8193000a02fc05b805d25161b7436f923f001a334c3c482db176e2eb43e4862d0eb210123e4ce03097e34ea3c4c6dd1ba634a46eb8dcf19da12fc8d78b391925003691f810b032e065400280bf016e18943ac800d08091d6638f87010eab33dc8d78df68e3f33e48d78df8880b09046f8400d80ba4a2c00280b7017e042c0cb83fd032a189416d8193080a035491f809704324794058834f09ee380c67b862d001a35fc90481b724c918966e98dcf19da13dc6ac44058f12336c8d78d3487fb36a46738da709ee46bc6d2410b800a02f408591d51abd042e00280bd016e338405f8d69235e) (q (ReplayFast.packedGroup 6 0x1436e821500e6106c017918704790856923801102820014120821502420a1c1618737042a0d4a090c6e90dce1b7436f812087fb00449594125802205040028d4f1aaa049491843539a760b1c6cd42c39b0a0b1c6924241802208f66aa87011aa1048603791c3028a008406e81210165089e25f8110824303140648178822f01841d1810b8e361caa06cc011000a1b7436f8d471b3e01bc8fa814481af01ac39087888023036400880bd01ad0366085801101b2491c11387c9017e00140908289016e045c0928dcb0c5a1b745434227800a042c008812101b202d436e86df05b624e43aa412181b200140858011016e02fc9238117024233b43e48d8d235e372c316822701b2491c3e480050216004405b80bf022e33b48d78dcb0c5a1b7402f822d18420f8c6ea42279b1a1f2436e869f0d2e17cc6e485cb1965048606c8233000a042c00880b7017e491c08b80bd0dba1b7c16d8bb702420e6c8a582270e0218b420691111acd089e09080d905b6491c6cd80050216004405b80bf248e045c36e86df00be08b45cc83e31c09048636f86dd0216036416d92470d3e1a5c2f98bb5248e1b7408586df176e197c10e8d9a81b3004405b80bf248e02f4312871f19b60364945922081b3004405b8ce5017a02fc38f92470c4a00140858121080a016c06c41218dba1a7c34b839b0b9617cc4d480d8822f1b7434f86970dbe373c6fc868f05b61c045db862d0cbe37b45da914b024217ca024c41d0919004608580050dba012402c928b0512004408b82270cd24aa411e87c908d6048406680b30cc226ba11ed2a90841089e08b82890736119c2368121024a491c3a441218dba37dc6f683ff0a6d045e36e846108ca117c12082270a6e0c341ff8de080230124144800506a600440c38bc1238e2ce411e401180920a2400286df064600441a9804905124a2c02c810b000a19a408b87130586048208bcdcf0f920334092811701650b0e36e86df0b91048669c8dac8023012414480050dbe0c8c1a9804905124a2c0858067000a19a4161809f0e8221a43ec83fd0022012414483530cd2016408580050dba1b7c09085c985b624e438080b3019a37e21fecd9f1b9e1f2409283fd1b950d4e0248289000a1b741a981871782471c29d823c86a70d4c024800523b50d4e02480050b920d4c0ee871323f2374a08bc1171b951c4e94584218216001436e853b081b1b7436f8de51b52380c8a582db1a4637ba1a9c06700920a242e48cd1013e1d0443487d92516042c36e86df081a10841a945c980924a2c0858067000a1b742e4840d0586027c3a088690fb200446cf87c91ba60ff429b83ff1b9500463a088690fb2012494580050dba14ec08580671c0636a400883fd1bdd172602482892516016408580670dba1034161809f0e8221a43ec84211b3e1f241fe8dcb00e6346a210c04905124a2c02c810b0236001436e86df0842032405989390e024a72210c5230e0233c2206c1dd00910ff61a792b0873f32ac1aac52919250d4e6678d9f1b921f248a58dcb0c5a0ff45db840d06a60d5416e8421220104863808120847b061c0c48dd281af001414586df063e0cbc8e38d5e80930124049c005237d012608586dd01260124923923901ae0e7a024c093000a1b74024853b1ba5012602480931b9e03346678d8d0216019c00286dd0dbe062492387130f92027c3a088690f0e1f6406b8dc900b6452c6e5811701660a1c6cf81d71a59045e36e807124ae26ba06bc7c91b1a1b7434f869707363382049c0050dba024c29d86dd248e4aa4701846f08d61c5c2024093822e491c3a1818700ce01249238713013e042c36e86df01ae0e6c8a58093047a0b6c39b8bb6847b016c00280d98e0237dc6d480cd0725024e0c38067013e1d0443487d90f0e1d8408586dd0dbe37e40908227019a0b6c0eb922d081224e4095823d083a01e40a38255012633e206bc71302161b7434f86970be6101466f874110d21e1c3b081870216019c36e86df19aa048416d81d7176e04b411e8bb501b2035c31f85c92201103e3e583ab90d21f62024c11700910e4e0388287016504660398416809311cc08580670dba046412080491ba636346e481892296372c92387130f92027c3a088690ec21f641c983fc84831b74231845f1b1d012608c92470e26101436e914b00ce061c04f874110d21f64085840f07561f34120818700ce042c3a088690ec20b6c09680cf00b60014089804887570ed402d83490755103e36e914b0e8221a43ec8761030e042c033873f19c60b6c095814704820014678840f1b89338e36e914b0f9b1d0443487d90216019c3e681208e7f1cfc433872b19fd103e064840e87fb4ac42048d9f08460ff467643938dba452c6e5810b00ce1b9c3728349001e0d340948dc7045a08a40a38dd51aee0f7c2d98055241211641c94241a56209023e6c7011bde36a420483fd084633da3a1cd970e02366a207c33f038910166f287011bd5046608586dd0d3e1a5c1cd92470be604646c68cdf0f91046692387130782118408580670236001436e8187013e1d043a1886910ae1d843e68ce3081e032420280730836009401780b3050e046467744058e86215c3e6874110d21f641cd84610216019c202875b19e648542e584092562108c672cd8507fa3392679c74310ae1f34230810b080a) (ReplayFast.packedGroup 6 0xabc90d82e49bc3493c35f4ddf9b7e262a6eec6e10d62262a6ebc2af05c9373e03580651b9d375603580691b8d374e42e88369ba3493c3614dcf88f610b20a9c06700ca06ac0a94dc99b92201a6e5c1a7068d372642e86c29b8f15f431a4dc58e1a1bfa6dfc4970a0136de14882ed233d36d63f1876e9b5f01b406180b29b5b00641054dab8a32144a6d4c35707ba44d23c3c5cf10561e1a693c1af1a4e01ea6d3c04f011d073e08c91ad06b2073a6d1c051042136860a7807a9b3f1adc1084d9d8a3e05e26cdc03d077a0e9408580609b2f038c0b84d958332038c09e45758ca2116a2b7c5750dde15ba6c7c28b0545363603d8d27036101fe05d8043084e01fa6c2c13d238203ac2864d83809604126bfc7010cf535f605282a29af703341514d7989e214d22f1c32f0641177e2ef85e30d55164e2c986aa9aef0a2c1904401880207126bac36306c21aaa6b8c569091135be145832f1ad135b60b48d6d067b0d1419e86fe9adb059c2b582a90116123a668c27319a135ae8a882109ad303341534d6787be0eba6b2c4630fad358e02b819f01652eb60288bad107d358619c86fe9abf00dc1e484271ab701846acd28100f9355e02891269aa3036c3304d4f851a0a7a6a4c28d0545351e066848c9a7f0cd4145926c9a7b06540e24d3b84fe480269cc1a3063121be138886e9a6f0cbc69ac28b054d34ce18b80b29a630a2c0d180d88e5f068c3974d2d86960e8a694c1b100fa349e90987769a4b1d3c39c4d23805a04124d4d2250e9e47ac4d480609a43109c03e4d1f8062084268ec2bb0f2e346e3db83269a3315140d84d1787be44d268ac5d5076530862d98c209a230444686d141002521be061886e9a0f16cc368862299fb202c27d416d818e05b4225808e99f7486c4354cf98da213aa67bc541097206c4939811099eb1f5c8e24cf3853219aa678c555092133be25680fa99db45441054ce58222472c0944ce38022004a670c3570765337e011820a99b71c743ca4cd586960e92668c44d0121333e32087cc98430d5c1ef839497830e1c32691090b6d2ed62d98394975b00b40834b99818e11240484b3986ae0e524d7c78b047d26a607d84c9022124e637087bf06510d761ae835b0d5509d6026827508a2024243dc1890fad21de15d82c90f421e5243ac7290e0521ce3ec88719036151a437c4910d1e1232436c01d2251035e23380d690d301a493f4419817e1062433c0d3251d217e032928290af1ad4899485580a24522429c6df229d214602d80d8909b05fc088475b88c21d6a424c065175920fe028820a90731ad489245a38d5e168a2d2c6af0b49049e033812680ff019403f423f80d208fa094c067025104b6033812c80f7019403d440b80d6102a095c06702551026035840880fb019403e483388f6437215fc6b3057d0af635982bc85831acc16044b58d6212d2259c6b1096512c635884b085771acc15d424380d2090a257c6b1095d169e35785a68b3f1abc2cf45a18d5e1682417c85f10a1208e42f882e8ff3217c3fc47a590be1e923bfc85f0efd207642f88228f9b21bc3e6478f90de1e3a3b5c86f0ed51c6642b87188fff215c3ff474f90ae1d3a3ebc8671bb91c4643387108f83219c3eb47bf8f821efa3d8c7c10f611e7e3e0879e8f271f043c947838f821e0a3b9c7c10ee5206e40e881a9017207440547fb903a1fea3fac81d0fe91f9640e87e48ee320743b84831909220e2415c84910611f8e42487e28fab21243ea48259092209238ec87b0e39200643d88328fd721ec41547b38f661faa3e3c7b30f8d1f7e41f88008ef720fc3bd471590d21c523e2c8690f891b8643b86e08fb321d437047cd90da1b823e4c8730dc11e4643886e08d172154345478790a61a2a38ec84d0d15004e38e80128e331c6400947158e2a004a388c71100251d8602880fe8e3f05f438f475f80b249523a8c6b324751d26038915e8db71ad436d47458d6a44aa3a1c0cb223d024603680908b731adc2dc441580e61052111c0590445088602c822084a701c4129424b80e2092a126c0710499093e038824e8e8301c487e425180e20942179c6df05e51b4e35a86d28a1f1b7428745118dba1442289c6dd0a25143636e850c811f01b4047408d80da0232089c057022516de35b85b68b7f1adc2df45bb8d6e16ea2dec6b70b791b5635a86d48db31ad436c46d78d6a1b5a17ac6df05e90bc636f82f0827f01bc09f413d80de04f20a1c06f0285145636e8514875f016c1d743b180b60ec239fc35f22691cde02c90e28e5f0a6405947218c9a1bfa38fc06701a60524093471788921232389c79b0dd321243c8468f889a15aa336c193244505c602b929882df05c437e816e8cc3012c07f4625832e15640e343b380b60eca2e4c1970a7513e62ac8421832e14e220dc5291611105e3d987de881b1cd4202c8670ebd087e02c802d043d0ffe13b80c5054d0ff6017839686a7080487c42c380b2464a120c1df047b0a5c8ee421580620e5a0a2c0a50a75050603890fe824b0a4c336412189f2440204fc745013d036606680b281270a341534011907e1d42002c0930022050400286dd0dbe491c0908d470f9201bc0a2802f240a048406c82871b3d048692380050dce1b74372821525160a24090812507fa11cc039841708361cbc3aa4215800a1b7429d92470022))) (q (ReplayFast.packedGroup 6 0x229c45d88ad08f60dd481549cf843a0bfc036807104ee07cc45f89bba48e1e0e414878304611e064b580ab1136223c17f8e4f00da01c44dd861d0c9e199c13b81f3015600a48ee878113a6275c10e89238cae407a3c0c6c110b621843cb87810ea2436449149bb92d6393c055807300e226ec82590790cce273c316908c937725ac72780ab005247744dd5301903a21124ddc21d203926662ff89d292d7184498785f51136393c05580a90c2617fc4e9896b0e1620e44cc83230a7226ec2949300a61f226c72780ab01524c3c35c83230c220c4c4eb86690cb24172987c6111c9e17d4985889b111e0bfc0368071056218244e5864f13ae09dc496863903e61acc824530d8d724c2e38586d4a0931e448b382ba919313646e8488f9136223c7278313209208dc4645049815602a4038832320914c2630b85b6a60f07fc2d3530588f219da981c07300de146c28853018626416297fc0ab25fb00a48ee52fb88f621ca97cd2150a914bde2408576a5eb43a438252f381da12ca978c68b25df1fd425752ed820a05da975c7f50d154ba629084589d433ad4750814b1c254b9e30290f8a5cb20943cd52e3855a0af296bc30100da01bc96b52e181da05da759c2ad1d660aea96fceaf02963832876c6ad062643b28f4d1e90dc14b7689b8750a5b7216c3cb87509d671e7c43292d89d3f15f42d04e4b80e23a7c725814b029a3aca725ce9f00da01c470881491c95493e356924f25b3184436052d78a3e07040ba52d58d5a4b4e26a8dd09c9f393c19f92c6a5a318242d052cf880613ea966c49709612256445889501ea22b2727c88b1136009c00b80ff015602a41918313067e393a965c2bd25931e7c3fb52c780da009c00b806f020a05ba962c0a9004e044a961c52309f94afe3e487270ced4af641887aca577211c3e44e9f80da01c40378e351eea053c74f529d802e00a41084f799bd218c275bc7c90e4e19ea751c6050b41393e036806f1d464a7475b814d1c9d3a8e7518f78a57309bc15152a38f3e4a8a95bc06d00de3ddc71b814f1d414ad62488458a5670abc8b852b18a4e13f2424c03700c24a0442452af8cb2422a955c82f10fd4aa639387c8a1bb43743c852a5a3a212ba951c8650d813a8e751814f1c714a760a4814b1c2939560a68e54a533013c04852978c7e197c8c541ed83da07bc35552958a724a3e052848ea51b0334247528783a61c426b3c3571acd4a162e583a6a50701ac23487d6a4ff012c93bc0c504ca0242934c0c9032a02ca21ec51d087a1bfa92fc0c924b3065c05952579dd60f247735255850e0a8a923c64113a121e643c8858a483125c27e523b8afa169291cc423083e385a91acdd30c6148c633c922f8e4e2182916c7a709f948ae16786d6a44300dc211807ca43f13dc204521d87a60f247ab5217830a0354093521590361f62677c04719dd484603882910165481625684da8e9b0f3425680610e9a03ea901c44d091d47f6074831ca3f301548fac5b3042147ce0cc80e3022547c60cd82ed1c09472e31891b9860a08cc17851a19016220c8c9c6590e0545f613982a9818a0242150c2a9014e0a826f5c521011605e26f2c41f0a8d377e32d8dcb88fa45726a9c3051b953376698857693a315ec2d049cd892a131c25849b98fd6207a4abc49512ad26ae2948997a47a262e2a489799036220a4abc4c7247a12c43f8887e82131c2c37f41038212006408149058cb21c12471d1cb10761dc4032890511c6019c6f24905920a26ac033806b00d227348af883b1016377a49fc64110d524168c989d10a36241435a86dd13161bfc4ab8979127d255e8c989d10e16255c38489b900ce01a418582e30f62221491e899692f324144bc8d5300ce019409b8cdd00d601a46f591b90f9137c6418915e92430a44190490580ce01a418182fd120a248449f82af05ca1eb437486451be125e628d86dd2326274435a806700d2262c37f870b12f2255c0bb8179026e069c49f830b22fa0b8a4c5c63700d601a44e6915f1062262c6eec6b10f9125e68c989d100d601a438489b91bba241404589790c8646826eec06500d2191412e87931bb9354e033806b00d2057c4e6863922be196441886651aa61f228f7c0c7091d47a63b98154a3cf167c8f2c81d106d46e641891b887331acc3e4438f871e00741cc51e38f921c9c33f51e1907a1e4c86d51db818e02428ecc04f087e0d641c851d58da61a642dc51d3855a1e7c15d51d18fea1f628e5c06b00d246e28e3c7e3085d471631d8dd4a3871fbc410859f0d0a12ba8dfc52d0a0546ee24a87ef095d464e03580692326216c41a91b9939a457e31c915ea34f0c2c1714dcf8c86373a8d0c9cd1b9e45248af519f8a461c0a8cdc2ad061e0b2a8ccc7c9106218d21adc6a50b7216dc02a835b0721465e400878ca3271b0c4c584cb132d1eae3d591672485457e32c8632a29f07041a351298a3644a28a4c8010fc144ce3f785292257205c2a35129826e143a892c58d0065447e3398702a213149c27f50ff8fea218c36150fd80ce01ac6df849721c7201c86ec7f109613816148831e9c0711ec6ffc643085937f62c6858b006537e6032806904b937de17d86fe9be706fc0dc80b29be30194034830304ba24126f7c0f502a937b62658dd09bd718e44e64de990621f226f2c155124203d44c54de390d6) (q (ReplayFast.packedGroup 6 0x4ea24c9c4bf13254ea61e083c52191448e9d280af0146418c6b4912309194e9e97285a6a7170ed49c553a5a722376a9d1c2291ff54e3e051938ea2470ce489182a2a7431c3499f539f9ad2431a9cec8790d814e6e01280150a3a0e429ccc2fb02794e5e19c8d68a72b008400a80fea7274a8c9715391804a005435b8394a71f111c246538da02e0f1483f8bb526e54dae1da805b00b20f049b54ecba08a3b2a84acd6f21294dde1008918a6e708a47f3536ba0260f548398bb52669426616390989e134ddc1148f08a6cb016c02c90331e330f4c8184f099ffa0f4c7fd4eff9dfe0f4c1ea90ba9dff42cc1eb90b69d973b2c02d8eff1e0a0f54785936b00b23b641da8ec9976a08a47644eff80b63b2c7848edd0aaa3c1c45784c911513b761da932e9d970ed405183c1078a0f0c7658f171e2633c478c4ecb876a3bfc99783bd07823bec76e8f7d1d953b7602c82291db93bfe1da83bd07860f0402c8eff26ca3b749b98efaa6cb155477e8059176a4d9277fc0591dc23bfc5da82291d9d4e2e051848c9ca7052c72953898f9e47fc8a09201001204429c3c57d0c7616829c2c5890b714e0e01080150a42041a9c0c6230c4216242de537f815e028c311864f05454df62bd859ea6f740e4854937726f308a480053778b66368a9bac4911e2517c63cb82c08bdb17c434c85eca6e72ed41148eca9a1f009400a86b7072a343a9b8c17f1ee54dbe8369347877a41825dac025002a2ed2999c021002a05840834f7d8b664cca729c065006e01f439a821b0fad22760a7889c9c7b38f47be814d1ca538f60a781491c7909c6138829ea17f1944045845ca1730d3c2045089815a008409f91070639349642d89238f2e0aea451c2010ea1227603e8d2501f50fc61f8933e8a9b0bf49a343f1a17213142a6847300b6227436888b711220ab449188a107e222bc454836b092a12bc3fb879f211211ec451508991220e1c45e82010575248e9b1854c913b1c2c49186d50d7242fc460889d00b2422480d536d807a01841bd87c50e594c1e324930692471534057805926da18644609343118a199c491536da6c622829b5c05b07820f2477b536987820f2482f50898b8e42229b3c2112663193c37f50b98a9a11cc02d90b926620fd44505331a1722284998861b0c324d0c9ad53659dbe08a476650b9a662153485f805b078242e29b1c47d116d4d4624a84aea6634cfc2a6847300b64cc435c8f6707ea4d0c9a853318e161b4c7b3933126a134761568d1c9b370d2c6cd496592ca259c264899292cb131c2698964a6c3336c15d535fa48e4d7697282baa6b7224402c80150046084445e82011fb94d4602d805900ae00540118f670c3608444578891117a080479884bb1fb14cc630c93429ecf22dc45084cd115d153685f854d00b2005401190b5207e08b411490cf200a084430d8f66a1a71f141bc50c1843a26da85ac8af116e131c4544f6780ae016c0518491218e3d9c85a83c30976259285fc0ad0a71411601080150209410e1168f18a06b42fc82190350b86411285fd0d3217e171486050d38b8e172c869454d815e02b42a693510b824cc41f6866b0a72196c86653318a9a02b429c86d126614d6683885cb21154d462a686d1015a028c4608619092214e483e489d80b641c22a6c4c5015a22dc9a8889d0e164c2c34e88af0a72153418293568a9b22dc05680a320b20c4c44b82f905e60d1c08d81a7038e153409b881711661c8c93e489d815e02b444e8321061e14e482c535790e21c1a9aac65b0e054d4645b86cb098a4d449a9c8710e054d4602d80590caa17c432d88c090e321c4441534f861e1c1c9a6c32726971efc4425349802a008c3268651042537ae1818deaa68f146c09b8172a68b4ce41ca5343843a23029a0c52107214cfe05780a3054d4cf628d86fea677230445083a1115d4ce602d8059266f16242f7533580b608a47f25333802a008c10845a58b4a44aa998d07d265f028c2484cd38e621f3c1e08cd2a65b1a9435481f0a6570bec17953298a3605e2993c34b07720e8a992c43f26470d6420945078a0e0c72990d18523b94c7e0468091220f0bf4883531d86620cec178531b86ce1aaa98cc50922994c5e0298396a62b0d9c20a531387f214426f9cdf320454c463e488310c5d4c3e4188808a613286c4f680f514d94b7644392c5915203d444851e79d923b3425d8e8aa387016411080290165451636f82f90dfd43663869144a0f30ecc1f9502786e640962be859ea047147c2b95021832a484279dc6390a4e3cec342900d8c5e3e2e8d587029e77149c8d0896a8b4b1904269860706e6470a255c685095616926ccc5892611273e3f28826933b1f243f1843092db190432c857d23ce18ba4b5c52709f5230e32b857f0c5d22b61c1838b00650ff600c83fc914f0c3c19447818d664b722d5c8c311360ac4727888f12d61e0435a80ab0052477417f800500da00ac0138071043a229c3278667115a09dc15c930b0b66186c2d583af0d56124c4b686570afe36643c3496d92da22fe80883bd2025229e10e8e4f111e25ac3c080ab0052477445388ad8156199c44d896b0f0200a48ee92c5015200ac1d98323115a1b1c1898f3b204e4084811865709762672456c07100de40347c582db2049229e10e870b26161b5c30f83eb07da138c4e78651117e) (ReplayFast.packedGroup 6 0x1c5a6d9c025002a113c1c84d9184e20f141e0805b00b236449b7901720fe08a47be8fe69b2309c41de83c3000a0ed405780a300b236448318db1202208a47f182a31ad209bc248856121b1364600283b51a5f4e3c9c880af014635a424684910546111486c4d2988661232113c18d044d09c61da80a300b609c46948d2f1b224da46d94d919a5e016c6948271076a028c6c8907307aa36ce3ac906c9b23016c694805920260054011822923ea3f92697c05700b634a47a48271076a4eb4837932f0aba4ebc8384d29853e09c266fccdf07920f3c85b4cdfa1460f54853432d865a0f4c1e690a2865b42941e490b2853f0cfc99f427582ce1bfa138c05b04e23ee402d80571e5201647d883b504520b1c1168fa71f7e3f2c5da8d6f1f860f247e4427184e2225c02d800501da02bc05180591d920a7c1968db320263c0c9b4851f1b3a4cd413a8dc524c90cb6196832f059d0cb61da829f07920f5476e8ec919be0f4c1968d2899bf016c00283b500b2009400a93651b2240a466f90369a53016c0028057004a00546978f531ebe3d8466fc6d126823d9a196c05b058e08a4847909b176a3fc214fcedd00b6016402b906d20623d7499f832f213109c676e889700b600141da86fb0de21bdc37e82710ae60cb414f81491a520f2466f8f0b1f2934a602d8e7b1dea3e7a66fc6fb00b6009400a8e911dea14246948e76865b225c0a7829f853e221a138cedd112e00e41388075029e0cb4714847d1e0a23861358cde84e33b747818ecb112e03b402d827102de38f473d847d11c109c637e86f70df600146b082709e0b016c02c93a320613c0e76e805b26c641b2765c6fb015a008414f813d05f63b2a14fc0af01460c0c14f4e2982fe02f405780a31b1a238412a829f86020a7a196c89700b6015c7a48f5d1c5211f41964ef5815a028c010801502c64e64046432d8df6053c47083031d950b9e19682e7063d3b2e37e86f7000a3b2a138c0af014609c276ec897258a03b41da80a3110e123405780a31bd60a8a67cc56119f13b26764888699bf005466f4ecb815e028c6b0829e9d934b1444b4e8f829e3a3a760c06903ae1c52747c0b900f934a689783909a271d3c3b14d0f829e34a244ec03f0172227267cc5670dfe028c226848c92cb48bc33b489780b6016444b8965208a3b624b2c897000a259402d8d0f19f23a3c2b085671a263ba46d986ff272a0054011830304164cd2689c561015e016c8228d691a263aae0028d609d1f3b7467cccf90792225c02d90451e09343e7478cf90792343c1da80af0146016c9b7848d1d2719441514e8f99f20f3c44b8e8f015e028c02d822925723ffa747c965076a1b449bf4e538ad24cba67cc8971a1e25941da805b1ca6428c1ea805b20be33e48534e5380b6343c44b8059205208b47294e6b8b1216da729cd0f112e016c4b2847320be131485383d90da21f5446588610d7d225e76583b512ca343c1de83c1078a394c7848005098a028c02c8057004200547a38d2b1eaa3a3c79e8f5b0da2232c24886bf0a3a159c42d879701fe2244921889705fa1bfc11493491e65394e1e083bd1a1e3b2c1da80a300ae22bc25f848d1ea9343e1da8025002a0e440108015020a10747658e6b08da343c1da939112ca148c05780ad014601640028ec91e061474749818d20d60f147898ee3271e10cc22485690ace388c76086ff1ca60b1c7558ef505ce35841528deb1b0941ae4b28d0f1e060ed49c8851d0da200147b3d37f1e153a4e28e8005076a4e4405780571d264e3c2b393970dfd3c0e7648e6b1a1e0ed44b283c51e060ed48984f0ba67e35861a08d609e07028c9ba4ec9878239ae02d8e6b208a3c1402d83d51e160ed402d80591d923b6277bc6d1076a13aa2e6c65b0b993bce18787049cd7259476583b51dba41142b0805b000a4e449c785670dfe15a401280151d7639ac1c84e91815a008418e82fd027d39ae02d80571d2202f40c680591db214f429180ad083a10cc2248f031c3211a401b8e531d4e39ac6c281471a5139ae02d80571d22016476c82e7058e3bca729c0bd1ca5343e1da939112ca3b2c051805b00ae009400a8d0f1dee4e3c1c8841d086611247b38ee91e9241ac735818d08d24ccc248536b8f3e0b02999c05b016e016480980050ad2159c7dc86ff2666394c7ca4f67a08a3b2c02b8e8d1e1312fc4574ef7876a016477b938d07823bde02d936b20d9343e02d8d0f208a3ba2687c3b5004a00541c88521088a00841e081071dd526061e183cd20bd259668783b5004a008400a89650a3a147c1c88981020e3c224c0c021002a041c02d83c3079a3bda4b2c9651a1e0ed4051848b088a26047b38f0980b63c1c1de8efc9303343c1da896501464e0c24549659a1e3b2c02d802327624ed49bd93651dfe259485983c91e1242924b2c3b500b6015c4b283d31eba12e44c0537ba76a0ed49bd8965096e26029bdd3a900b2008c1de83c126f54ed601080150a3e03fa8c1c6c123060af29d9c70d0dfe0cec2b84d0fa08a4ec400283b5015e028c9d983bd0786343c77e932f1ad24e3c86c82a2a7673b2c02d80571d224ebc78353b180b64ec478383d31e094ec61e183c11e1d4ebe25c88aea75b4eb41e183c120f54eb683783d320d942ee85d90a507ae429a85dc3cd079e42ea9d5c3bd078a0f0c85853a98786))))) (q (q (q (ReplayFast.packedGroup 6 0x4642962c05508b94ae626984c718354ab61c4845ca5171acc64f864122454a1e3fb879f25c54a1691e8b6ca4d3457c932c659248f20c491dc8810e0948be1c682090b7948567728ef10e023bb2901c85d0d8147d607a8495156d47a607a86e123321e7c34382bca37f20bc41b518f8d5a1ac45b151318cb61c12897c1910165448e3c8916725c543ae1c6845ca17f216c36050bb81ea27aa85bc4c7194942be138890c9bd3457c31c8de8a1570a1c15350a781ea429a46cc27111b1429e25a92c90581429635790269f3f181c7cf415183560542851c4d3098e2d0284dc0dd020d426626984d5098e307284ac4d3098e292a847ca732113133c533502f8c7240ba835c1910395409e31d9026a06312c434482bca05f190456250278afa46627f8c6b101ea47a27e5c64119913f2626984d516913f1e26a8a209e1700147854fc38bee4d7a7dfc6df263d363605c8d8c99ef060c67b4f1b808e3c6a4ddc5f71375334e05f8cd29f7302f40d840d7817e035a6eac6411ba93a4631d8e909c4f11cc7134fa7a75642ea79dc6591e753e7e31d90269f2b031c9014f7f88de4a12690c0bb1a413df614592689b4300fc6d04f69893a46fa6afc0bb1abd21a613e886890bf00dc42f4f678db614ca7adc51b1eb534ae22f8d2a976b06745da4f63833a3bd2747c03f1d1d3cf629090be9aab0a3488e4d4d8c7648ea6a5c6391185350e2fb92469a830c3c3834cd1818e334241cc7091071017603386dd00d635348a58d4b00d2350c9458d4100ba355434f86971e7903ae0ce80ea82db012c0b64741851e1d027b0c44304d23d467a880911ebf007420a4f5d8d0a14027adc1370a213d6609b8f578a1e1aa48a34f5580ce01a46eb4f51814e093401884149e830a4c0594f3d8b9617cc47148c7918e249279ac15501ea2632797c47b0a8d3cb6035899b21c226b24b4c69d05e1231e4b488c69e570704811496980d601a48af86370d6637a24b1c4e312d20dd44b1442d8f921f8c2164f299bd2457a6eac20125a1249649286591baa23b431b806500d23c94793c83d0f260972792c06b00d2457a6eac6370c9e24744928dd50c1220d442186789e4317e40ff864913a13c7e14482249e3712b407e4f09805a00641084f0583be088a77fc6410b3d374e6e986c29def1a9c2f74e9186ea48ea72ac6390c86190462d4e538c8a2c12720ce411caa3dfa716c0cd019215ba715c6070bfa183c6634e278782337a6ecc65b0cb230ba6e2d14704c6214a6d9d3a91dfd30b63098611185936462fb86070c0a30c2615cc2d0bf630aa283d3010cf103ae07585068b231aac1ae8591006534be8c787029a570d3420f840886470c8c19082f9228d343e2ea83ae8e93079c3a44bb58a1214da44bc65b0e0a21fc3d2882305921a1c2e74717838e43640e242e78c8e167a14fc2ad220109c602b82e7053e09c41e183b5000a0f047b283bd1a5e3d5a173c29f1b2209c41738897076a028c01280151a1e0ed41de83c10e2e02b405180570a422ed40e38f2a976b015c72984451e4d1c5e1da80a309220ed41de8717078a0f0402b80051b89225e1738057053e00146c88271112e0ed401c83bd07820f1438b8d2b1b662ed49978dc59ed21b447b34bb5876a1c5c02b80050df21bbc28c9089176a11147164bb5883a0ed402c80571b8a3d047b48e2b1e3e10ec5da80651d1e034c7b18f051e6936ce69583b51bb236cc2258dc49bb30ed40518491076a0ef438b80051b8a11447854d2b876a028c01280151a1f122c1c88dc499f314840bc42e7853e36441388897076a37641de82e70e2e00e42b085550ace15a429e8057000a028c37f8cf9271e3c9c7ac8e27017a060c0248d0e8e2f015c9c88d2a85cf15542b480af015a015c38b8e9102fa06040c18f2105ce3d42748c057015e02b47968189031e3c6c1738f248e2f0f142b48057076a1c5c7488f2e8e2f0f141de83b500ae3bdc38b8e2d9d223d6a38bc0570e2e3a447164ef7817a00e429e8d0f083a4e2a6ecc3b504e20a7c6e2805700b20f041e28f691e822ed41148f349b8b015c1de83c11ea90a7e79e829f1b2209c41de83c1078a3bdc6ec90ad0da20ed46e280051e1242ac9bf85511e513cf614f8271076a3cf26ecc29f076a394c138829f076a3cf444b8271078a0ef477b829f1b220ed405780590a7a15547ae80bd1e1237648174f099e1209c27aece911f8d3d1e0ad808e9e7b3d1c2764ef7853e364477b8f3c9ea7125c2574f479e120fc279ec29f1b2209c41da8025002a3cf4365934526753cf61da84eb053d3cce87586c29e53358416b4f058e6a0d3c9434f03a42a153a77ac509027d3b762488ec98ac23b22765c20b0b793b262b386fe9a4f02e46934e91800a02bc05186d11ad24dfc24886230546158435b90d89bb305fc0688dd923d61de473dc1b31cef0c946b44e29a3d61de495681b29bb3089c16390949b8b4e446ec429f876a371413883c107860ef471490a9273636449d0829f0aed38a66e282711e1238a42a9855b077a0f0c00283b5224609c46e288971e1238a41da83c3077a4e9400280af271e445c73b8d689c83053c0a48e409cef0c0496e4e29876a09c41e183bd274a00146c890af271e4e6c9d9827107820f0c057939e9b8b0ed4051849104e20f041e183bd2152016481c93a9076a2ed49bc47178146) (ReplayFast.packedGroup 6 0xd5626385290a8d01e657b8b0518762abc23d80790859055e9e483551b921b7c28c864d02ae394c56586451656500454e80f515c606ac58884c710312b2e72984d50c8a4e9454e41579b920d549e485190c9a30bc64386b30dbe1e443f8815705f2042456580f52821055e9e48dc906aa14646178c870d661f3442187d90ee221ac87487910fe21934a098e6b283a273455b8be30356055c03a845d194611cc32d867aa83b03d4563946d26a9504e56580f52825321e32686b3191639ac4358c8721d250749aa5439a8022f6a9e4cdc918fe2b0c3598b1d0c8a1e44871d167193703d497143559b9204641fc864d19360d5472990e30c8a2c54595852726ca39ac40593c9164d438e7298645153a03d487143558c9a326c1fc8c2f0d6650e41aa939ca8730d54645536f90d6200c9b74dc99b924e3628d8f5927f21934a0d4dc99b92046464d82fd0d6e1b7c32685210dfe50e4729938d0e1651c63228b2aa71b1c3c73583f90c8a2c549c68b26a8730fe4a38870b191650e465b547187f21c3c1aace6b0d6621ac874880328d24d94659835526a951a663b9469190d372664d8119185e394c3228dc9162930be359864d24a637442fd8c2f09aa4eac6434c9b8d660fe46558b1d0c8a326a2c8c6df00660ad42c8546f840a44eaa36c529156d51ae30290f899fb14a45884c2f8bea183c2fd85b70b1230ba64dccfd19352bde321864515ed51a62939354a8cf1fe44034cfd893a1f642968cfc964719143208b22a8cb2fac58a8caf1a3b081468e50f98d8243e442d86871245474e10291d2991f149c6475463861e48f2a30d407162d517e1878beca8bb0814a27545b861e4832a2cd14705e60a4412654578d3a0bca6f0c6ad1bc1515608d9453860a0bd2a28c6ad1ba1513e35991d2a89b0c3c8865335a66a0932a25c6b30f99512624e8afa8e4b1c943605447a1c231baa22c20528870c3c68e5441893a31ba977d0e116b1230e46191ab28613c864128f20904f40949778826a87f1ac43e65139a27240929cac6b1162a4e5458e543d8d6231549ca8c4ea8771ac4657939519754cd62c693349b930fe46e454398d6237249ce54378c8e50d61ba92a4a20f1b7c8834b7d900620045be543380aa0e52a18c65f0e0550be24b92a4a85b14b464b542b83fe43e2255c4ab22011e660d58798a1c72c548718b1ca7bf08149ef542981860232a13c70122192df64618b7526ca2df2a12c2331b8d4b2e96584b4a7fb1e448b393fca84714a438154218fd62162a0fc2ad0e3950762948c6ca24b16fc2dc838d22491fee97282c08983206c3fd87f5092a14a4260541b85fa14649f581371eb2143c35286a910a60bcc2de8291087e0e34126817525da008c81054198d4e214a943d2871399505e27386d2a54b1ac49525415840a349669286c2a5db020c97654138d62330c3c887f128232734652540f939a2c42a06c1a7065546e68dc8704a817197c5be540989aa4f9aa03c205280b0ab415d4e9186ea18f435887d90f22409c3f2881d085e095c7484f598a360bf47ac531b86ca4c6a9b5d36b0dc1500e3e488311185500617c8108a7ff132c26a8c9695e718ec5794acf8c7e18f456753f9a7f23d7c7a882fd026e4bb28e9d1d30dc14ff610282c0a7f74fec324864715ed4fee591864b18b52bce31f863d15e54fe60178414a7ef01e43ec87e5085d4fd626a93a581ea4e929f9c04d011d4fc697282bea7df13549d24799861e1e6289bc0f50fb244dc15e87f50d1212ca9f6c4730ad93b0e0f982ba9d5b3ab4761814b1c494fae253813b0a1d274610089d0a7d3273464f53e78d66374240cc52910314f9629492f8a7c70d7c20a53e1855a127488053df8afa18ec89c85a09a4b0ab469253118afa18ec9884df78dbe37da9eec1ab15154f6e296920ca7b32a2c26c8a4ea7af19642968d2e991f14a464753d585fe04229e9c6ad0d5e2e124b7c27112dd4e069c085bea7a30a1c12953cf805e46b29d8c0b127614f36148831f83360c7a9e5c72322554f264419354a78f00bc00e810497b32f745eb93c11e762f629e2c47d0c2619da241c48301654f0e01291aca7831ad438486fea77f133c6344dc78c76371a9dec2d71ae54eee4008840a17f15fc42790bea5671acc95953b98fea209a9dbd2a324850a4e14993b09ebb3d7434086830c6a4c3c2804f5d90d646644018f5ca76b07bc0f085b8a763094c01891aca7172d6c9c58b609ba7374c6a54dc989aa37249b252038bf64d54901887ea75f135426b8c26a75b132c64d53ab870e36629d4c19901c604fa9d2c6c32747216c3cb87ef20614e860f9836b0b794e7e06584908f331e64971539da72a32da871d365092e1354871539b8c2a16249bf53998a5a326a735c6151cd54e568819364a72320d49c7c8430ced4e3629393650f4e4d529c5cf3b16b94e0e2be8dd4a6ff1ae42f4537b8cb62fd29bcc65b190d4dd68b382c0a6df43846365365892e25aa260c4af09820edc2a350a3a14613245b35363892e36fc8b784aea6bf14b464c5349860a4e724efc0f513bd4d168748d4086a7182c1a95341803a084299dc68d0dfd45ce01180af04a5042635a81089baf375c8b98750a66b07842de49978a52131c18581ab132d4cce1b99154a65f17cc2f5861922694c7e24084e30ad94c0630c85eaa5a30e1c2de51918cb2)) (q (ReplayFast.packedGroup 6 0xd0c2dc46bba76a247a1a1c2fd0a42500c1c68387070a05e422483432832016c6d988a086870784178830506861644308861314a916468648fd10a86433a1a1d4890c222a42199c2fd0a42500c4c2941900424ce425486ba83e30bf42909403122a01e41c68387070a31f42d485b3116e0d0c199817302f225bc09780830b221a7417881f1123d16462d485910c4122de03c85a905fa1484a018915070e0e341c28c7d1a5e22dc19b896f0c42164434e82f3026624a22c8c985283200842548590930b00b425493a492df01643a48965a81e0bc245bc3870b6616a417e852128060e341c2817321e205e4097813301061aec2c8869d0bb607c4a0c8965116d07c601181f1049202ca2c8c6b70b22016402d80af0cd217ca35dc6bb274a50644c2896592de231445086390cb22592697d08f291924a603c838709ca04544d0491fa8ee506248ac70f18f923ae037802928b101e63268d2f1d96408403c84e90d76426402d88eb122a2464494891f07de19142938473243134be3268ecb00f2148432688b329164264a4094790d3216dc2fa8a1f1a5e28824d0cf4d20320b1c82b48b381464f0a03cc5210c9a0bf403c90211d964fe4a43808709d21aec84c93a500b626141f78473041616f43539459023622bc45988a9098e4f2a4c2c6b3138226144d089bd136e125c15685fb217d4266290864d27f2521c0368087274a506203cc0790c9a3b2a03cd48f00f2423e84c908e80f3193429093f900da021c04193c3283216342db85f5266a0bf4a07914702360bc4182948f00f2114c239919115124f2c53f51918d7e218c8c88a5314fa130453840798a660fe4216807923222a2453f8dbf0a4a4682a47c64d1d96522e290864d05fa4fe4036808701064cd49e1941929165236a088a90a7874f0c2488452a9170ad42c682f10b6e0c142fa9489952246445475335a66a02bc1249418a90f0bf435286a9095216f409988529d9700c400e858b1d9543c687884a8a90b246c48c9418a903520426c9483899a2dbaa40cb49099e2d029e5d27d0a4a4f2aa3fc52516dd51f65bb852516d951ee32c915ca8f314a42938b64a8ef02bc12654759432133c50a547385fa51640b98177003606f4048547185fa4ff4179819502e54f5e9eb8b810c1e2d129ebcb7116ce2dfc9eb8b809a5f1964697546d8c962d52a29c2f305ea01c4a07543d855a45c2a1dc06f00e20bd2a1cc4cf09b2292aa0ec0a101520734963541985fa503c019941382665162a08ca4d09a229daa07c2b5056e00caa01c06f00da05da8b8c6b322e12f36435880324fa14045e6840317c54ff60b98177018607329fcd1ad08b54fde57b910d17e14fae07d91b503614d4e32c9352a7d34bb435992fb18c54f261ac8414a757100c4b553a58d6e1b7c15a858d0d554e562018f3aa1c314949e590e0a6df14a48c9534d8c72191458a52ed8c7251c2970d2e10c7a18fc57c52e19656192c63152b98c2a1b6257bc63915ed4a2e29484cf26a5486632d85fb22b947d62948bdea277046c17950fb8cb2100c87d89050c5e08cc182868505ea046c8794bcf9de62f3a89bc5b7283216fa788d1350bdd0f461e8842a97b302c40d19168885b01e41fc938d085a2bf479d8afe885b01e45ec842d0c7e0bf435983f912d619646e48bd70e1631f408c442d80f22f6431f82fd0d660fe44b58c790cb23c442c489651812185c810842d006200741ac820b0b75408632693aa92cb11f430789650d813c4663a85fb24a531f635b864d220d2f6617e86df07f2196408c864d0a4231f408486bd17b23726779830f269931f664086590c7e1acc326940318fa4eac605860f1aff48c43604cfd83e650124b5c86b10061f244188527221225ac08d86850c6a48341199452985f14a42678d2e95c707cc90c4ab7823614020abc64d1cd501e60ab807916462adc5718c2f0d662a7407a87910fe2503a617c07902ae2adc5718b230d66474c6174c878f3620946ea4c2f8d662b1407a87910fe24fa2571cb230d662c745618cbb01ea4ff255bcb230d662c148e98c828a97146c0bb8daf02e5097e35987910f92459c37482bf0a96097a49cc07502ed206637487bb064d152e03a92e0887703b40d3817282af01e40ab843b103210b41b2912900f22c8c1fc854b28760dd4a1e48198a42055c03c843b05fa206409b8f5927d6143c35482f328b20c1400d802325da40840b980ed12ae4a2a40cc3f900f22c8c0ab843b272a1acc8e9943a8a9701e459183f9272a0fe4a1d82050c1244ea21dcb230d662c1464182050a96146c7ac843b27f1152e1fc936f18ed10ee2908b0505fa04dc7ac850f18da08cc35482f3060a48f443e878f21b5055e03c8b23163a517465d40799032055c1b586b307f210ec57b8079163a2b0c9fb8c54887720640ab836b07f2193421d838708660e34571854b12722adc9f581070c8a2a7457580f508fa33f478849398a964ae435987910fe20dac95291f50969152e35986df1ca62abc607847d0fb21f3440d88431192322ca1c86b3035624e46bf854a95c71acc63f8b1d1586191489b4acb83fa501240cc15706b210b4326941b10312ade729864515d62c5423e84d30a4e4f2c9b2481986b246b2216c4130a364fe47ac41579b921acc1fc93c902ae01e603c8af70d661e448b38c9b0fb2206c553847b156e) (q (ReplayFast.packedGroup 6 0x36fc8798b49179d16166388c3521e6127463344a38d6642fc15ac7d9101631fc65584970945080e10189690c7219642c282b492a33bcc5f242b58cb21acc09b82fd0c9a18e43e6887d17b201bc7798951211e1c142dc83050569161635987cd10862ffa216c6590a420bf42c2842d0b1226dc8474bff8bea19e25a4c629053d25a6290813717b2046c03786b319562c744de8bf1092e423c32287cd0dc21f6442187931016140427e83f9284e10b6322864d0cf619e423985f508b216e403a81f304c1080e3598c7f085a394c32c92a90a4219341014915922a2102101c67b0cf211cc22983870c26302a03cc07900262bdc38c918f04062d5c5b18b8108f63f1c57f42038406004c03c8719231e2bb42918af725aa261c5b0420380f21c645ae918f04051c6603c801315da148c38c89690d662bdc5a487cd10fa464c85b93e89693261c64549698d662bdc4c38cc28e33004c576852300f21c6417e813715ee146c4b48a570d6611ec1568b4922ed1c66009807915ee2ffc3598aed0a46261c38c4bff80261acc03c8af718fe2bb42918986969310ec8b84aff8f9a205c09b851b05fa3c0c2a381a70a4605d47ab8f510a212be6190916895e30dbc8aa4aed826e146c9c685109193148c7ad401380f2004c8c7933911922de45ad8ded16c9232600988c916c601e45ab8b81231e125c5c4947f2209232603c8013231e23245768af109aa4ce46e84af1a6722d2c20187d910164bba576d33925a62d824cec2b319c603e24c3c65910e92456874870291932d74101d3391bda2d9a093cb7f169e4ce403bc7d910d6202c874880121f5004e03c807725c2004c35984a1162d004e97086b30fb21f9409384970406232400989150806441429f842b095a50f248ac6b325c21e448b38acb15f1004e09382031192125c35992e10f22459c3ec880b028e0b6462b89c300262c7a464d0b71985080e09386b325c21f64435880121d2202c17e8203119243ac9b28bfe919343ec62b4203a85e1f6440d8cc318c64e742938de4824f1acc97087d9101632046458c3d0806511a03bc07900ee2bdc09394090405192e37685be84072bdc35984a115f9049e63886b31bda323203bc07900ee080c09343d18e221f0c1bd420387a2080a2c3c5890b75080e46490bf0d66192c6f68b0b0d661f64405849721e6019c3c89167028e0b64009c2ad22020aec8b885870406004a325c6b3217e192a464d0bf0e334eb49f3464b8f22459c5658af08b0b4a5c32f857f2395128e9cc84fc824f128c093864b0e32100c2c247198d66128458245858d660bf44b544a38c961acc57684a18f22459c56541f98a4e464a093c64b0d660ed40a3859505b2261c57f8c7f186a100c3ec87910fca202c8b382ad057a0aec10181f900261a1425084a323321c4412b87c306fa10ba009d105105e43cc0c4858501a6004a03bc07900ee4ce448a812711922d5c5a48b6316f22e2424b84030e3124a624b836f08ee1c647a984030fde51f489548c980ee01e499c8915231e3742093c915169e2d145c08b5d024e2dc203bc07900ed1c661b78477095e10ac331c7e30fe50f4626a94090c6e24a2093c36f119101de17e83d1024e1acc17e896925c21f64370886b0fca1fd440d879f1002303c6118cb713622c5c62884d306de11dc15692a5096a26742a3842b0d0a126424d80f700ee11a429582bb03f2095c38c86310cc64802607c6b310d643a43ec880b21d62ffc60784d32669303e9b28c3297ff1acc631896b0a4e0ab409086290e0525a657b94089253125c35982ad0d86216c3cb87ef109e0aec7a985792741049e17e83d1028e42fc09348c9a1fe3d4a093c6b305b21f643f287f51016232462b8c29138625a46568cc325220ab41b791052202100c21789290312161c2c2803f01e2004e093876500252326359886b100243a43ec880b27ce135c9d78bff21f6307a1e8c6b307a2192c6078c09119231e2607c64b0d66303c64593ab1879192e84c864b0c7a2c1284ccc3b0c7e2bb21e8c6b3186a32046058c7118fe42642018dd10fb2494c3f283cb07a1440e8819240a6cb100c9b25339959e51b456b533586de50ba95acb4b16b64ac65b0840327154a4662b8969195a43cc661523582e605dc0618090a433125c87951918cb219da878c01b00620e42429c98510a616e2607cdd109b22fec60493ab181d43ae24b92b0a17f42fc31e863f15e142fe62a864b1639426661a863d18fd423e2c6858b28313f4617e89850c9a16dc2dc838522a250627e4d2350d81394e31c8e529d971484326808721d52f66290864d003a021c1c693f8856b4a4410582b505e110b65da842c930b1a9c2c69458923f0bf417982f5066e0ad448f496f820a51c24b4ccad092e3202494c4b31901245648a8b4929062e0248ac9151f92136459f4915968a135c5ae407985fa01e409b84e5116f14e435dc0a917b11396326941b1eb50d0e036807301424ad2199c495254907c613888a080f314cc03c83871a5e139463e85210c9a1adc36f81f10e1e4f5ca3c8d61210507c603c833303e10cde037801f28a50cce1c682fd06660cdca2c813302090cde15b810486670e3469141f1922a01e41c68387070a31f4290864d05fa500c0f886bb06860cdc4b48332868701e40f8864d0a660e1c272838d070a0ccc697869d0d32) (ReplayFast.packedGroup 6 0x18e45914dc98c762c8a251c4a3116f04dc17e88b72251348e221817499db50149728e9e99c70ab4661c20519034d7474f40e7a1ce039c19345a588fa169263fc47308a9319e1b98607092e209a62fc523122a069c97c4c578afe195c62ac21d0b9d25be17e896f28b13106a3384c2986736fc613d30f0c5d308e02d80b2981f08148244b7d981e49025a3caeb23a62d1a5bac373285d2d7620183751ea64d8c3f9811b106250948a34b5584020ab47e14b4f86ea0cca5a2c6af27bd2cbe57993fa95df1b7ca2c9147005a00c425481ec95db0dd47a98acfa772169a494c375104d0d5600d802d06a910ae23c842a9233471c404491582e6360c0ba490d852e4c82260c4c11491214e4948a4c824f11ec5e9401380262bb417e8137116d039e39387ba80f3039c08a407787f24622009c01300f2287a009c01300f2285a009c07700f2214c0938bd9002619341c3861b0b6e16342c59484824f214c03c82fd16ba1ac4093485380ee01e4429838717b2193400982fd0c3644dc2db806f211e51e41f8485380f24ad43588acf179d01de03b8012885b19646bf42b59006046c90c4203a3661f2a03bc07900ee17d430a82a10e1631f457b8489256a080c5a78b7f16e22d14201940b08f22df4420867684070ad4a3e8b55168e080c5bb42b595ee199415a8b4d16862dd423b8659043a3c7c81e42b58cb2149c6e59395167901de03c80770a422f64326834310a60e144868b7f16ba2b5448c8b710c721ac415a940f10d61f34370811b1006200442187931b7e0fe4216490d80f224345b08b3f16b6394c23e86590a4e245433d490d80ee1934290834310a60dac03c86b1121a2ddc5a1934d08fa196475b490d892e243426984af0fda200c29390eb07e2046c15a490d8d6201e44868acd168e0ad431f85270236440a03bc07700f22d3c03b8079169601dc03c8b4d0d6201dc577807926722cbc293945a80ef01e417e80769253132453b44c1899a299a21dc4d32266455203bc41d267210ec5bf8b5d16e21ac403b443b883a4ce426092b1083a4ce4494843b168d13065ad8b430d62134c3ec84c116c92bbe03c82fd0e1631f499c8aef168a2d3c5ae8b7106de428c5bf8f530fe61fb441890e9100643ea577caef167a2d345a58b550a4e134c23e935295df4ce45778c23256224a6269892898474e545a34aef96b62d0c1b7847709a62d94a3c917922a91c6627391208877100c358896a80f30bf438c82a10e1631f403c81370a3610eca2c94730b0b006c691443b8a3604dc17e86a9056e144c20a801d06ab041491a420386de11dc26991791ea501e62c2871905421c2c63e807904062bbc57b8a710d661f3440b8355055a10ea1aacc9308f60d52607c8070fe23d4a577c58504061acc17e863d10d61b84874880310021e7c60790fb15dd303e9b28c03a6de2b2c5844aef95962bf22c2c719054201e4101870b18fa161461d8c4f055a2bdc21dc527092e1acc17e9101241a21ac2bc8305100643ac08d9457087516163858c7d0b0a2bdc359886b21d219645778c3f189a2bfe294935495df1acc43590e90a4e1c0a2c2c6b30e1631f457b86e10f3e21ac40185890d722bbc52b90eb023610ea03cc07905421c2c63e82030d6617d430d86150b0a2bb42918aff15ee11ec8f14aff8d662bdc60187cd108621f46078aff08fa50c46004aff8f9a210c57f867709a63762601cc031bbe317a425c81b109516163858c7d0c3618542fa8af70d661f34421887d0b0a308c23d919098471acc3e6887d108651a423d86771bb2134c1b7942f150d16162c28c2308fa4642611c1f917f9303e32c93c517f51616601858518bd128e09b851b05fa128a605c04f02ed2bbe5658aee97ff0dbc9524bd797ae2fc632c8dc8979f1f3443e81f8969322b42db48b38cb23bca429cbd90a421934459908f0b6d10ee35987910fe21b843cf82fd092e149c42986ed0df21b4c26284b108764be2429c8530b720aac7614921a28e2484179496f803600b44b7491f805a00c425445858cb64f12250c6b30941128e35484a728b2006c4b7420385fa01e4251870b18fa247c85f86b30f9a1f64435887d1016200432c820321f62a048cf8aec84070bf403c820309461c2c63e891f0cb21acc85f87cd10fa30d48c987050a460c1457682f5189608cc2c284f71bd1254634d8512923f42fc35984a1163913963f588408947128c85f86b309ca1f343ec886b10fa202c400891f12d22bb248fc2fd217e19645e790fb12a1139625190bf04061acc03c8c5517e21f34370879110fa1e4c3f884e5123e2bb44c2c5231a81247e58e8c7f18aa42fc17e89850d6632ac24b891f046643dc12e81f300ea16e42dd86f906d64bcc0bb491f8d660bd418293f689cb17d430d91e308f2309a251c0790d66080c25186390f9a21f448f84e512d3148c8c9491f97b201e410186b309460bf432686390f9a21f44c28ced0cb216f41c2891f060a1c12251cb1d137a0ad432285f50c2a1f3465f88430cb619e215ac5210c9a0bf489b8387071a0d0c7e8420380f2046c09b82030e1631f485f82b50946046c54085858d661f644058b4889471acc3ec880b0b090ad635982b4840704dc08d86b3040642fc3ec880b094625a42c24b49892e43cc27e852d188125a63598969289a2f924b4c6b30fb2202c3e6887d092e)))) (q (q (ReplayFast.packedGroup 6 0x20bca0a8b14905f18a40fc454ba8f22ddc3148f3323250db609086af05fa04dc45b82f3228e124c1b6854b099e13543058c6d040a15f4585454b860a152c4178b1111933ccc91e482f80262c8c1a9c57d06a5152e119854a86db04dc0098b2304660db2403c4cf1f8e2d621b6c3050a360db2314c4cf09aa3192305c4cf09aa2bea2a5c2050c92146c09b86af05fa2cdc3c88687103a3a8a1b6c6af0f9a1f24907887d1062148c94293131b8d097e1028b0a8433182ca1541f98d5a18ec6e84121824e004c17e81f9197a2c946428cc90c7e1ac409086a905561f3443e825f1962125c4b5821917a9097e6648969225104860fc8127002632f464286b119922c9431f82fd0f9a21f412f8cb112d62f5431481211941097e17e813705e60c1491e8ca083f3049c6e481f9163e51745c041f9824e37244ce86af04be2b64595857d06da1aa445b8b17092e3a440fc436d824e0bf41b68b17092e149c2a5811b21d63a44403454b85e60c1415684aba5561c1a1b6c12705fa04dc45b8b13092614a42a5425f933a097c15586a9024e37243578c0f024e1abc5c4857d116e2de424b882f03f321fc0fc425f933a049c6e486af05fa097c1b68cb70a4e1f34435887d100643ac08d82f3060a1c1a1b6c57d024e3724357836d040a1b843e4879f104a0ab425582be86db049c6e482fd028e2de4464811b06d92326293857d228e08cc6a6425f9b921abc17e813705e60c144648b89040a097a464c2fd026e451c11982f3060a372435787cd204e21f41fc88c90e0d3ade35784971d3f15f48804ddf8cb218241bb4dc98c9218ec595425f8a3604dc15682fd04be483411985231ead353632c9193235618c24cec127133a2d8a5bec2050d5e501c1568dc90f2a1c74291849322512676583820519b6513a39ec73d08fd128e3e0873486ef192435792ba86db1abc5b78b7912562e247e384950a4a49f42be8b7d0946201c1b68377021e1fc4417899d13990a7e24a857d0c761abc14f4d439a9a12b41604cdb8c9218ec5824c8d8d5e3742620c4cb14ed128e62084fc824f128c093801318f6128c09380131632323465d4c93a5ea2102646c63f0d621e448b38acb16f5128e09384a316fe2c741028649055a1abc8244c71a5d612ca5b4c63b0d5e1e4c9884b0b855a4d82251c4a30afa1abc0938b6918e22c2c56a4c71824e15f46388b67055a0814643cc87057531c609384a30c762da42968c71040a25ba638c12709462da40ff8c9296d315f431d8b71191a0ab43579101092a31c2585cb691615324e31d8b670a5a25ba601c2fd005a504a5e5c57d0c7621f444088210f1e20d43938d4d04c218bc84c867a96d312742968b5095e70ab466d44a38a3604dc35a801305fa128c3859145116e194c354916311d60bcca2c8317062a2eca3a4c81d1a85152e3e6887d0e0e44041828bca824f049c38586b500260bf45b4854b14361acc5798caf193e3a7c3a44af38026049c5b4854b14361ad43858ddf0c6e441c5794b69824e004c649854b0e161ad45b48c031d3f18dc88393fa98072da435782fd0f22459c6018a7d0e931f3443e85270e0e0c14435880324fa1d2408d8071050e45a2601d40716292da6357863b0f9a21f43c88b6922ce300a748c2ad105d324e009854b28f21abc59187cd10fa1c0c5fac659143d2f9e291920c97c7046c0b94b51855a2d422d2c4d30b492f46100896e979b07fc4b74b83a2c60a8a2a5c127116e1aa425382fd026e5164011801b05e60c5418b81050a95262e4c5870696a34aac8c9496f8cb21824381920b1d3d049e251801312de049c5978bcd17c6323c5a8945b0d664e545c14b51965e2f445a84be3991e2dcc5e8c6b328b52f365f98bd1272a2f9a090c86b10061f3443e923d24fa0484182811b17970aac179441b88063a42093c01312de2cbc25181270836149c357945a8e9349f4a2a923c8837004c251896f024e2cbc35787490836428a3a4c6af0e921964a2e8b768e931f3443e8ef2824f2cbc17e86af1fa23d443578b6917c6049c24e87cd179a483440b887d02360c142a393550e060bcc17a84cd17ea195434e86a70e924c045e54c7f88f63c0a4b7c013164625ba5eac527179f1ac443a4b698d5e2f3a3c9c3f90d5e1b843c9826100ea436c3e488251a9a18b41b58c7f1d6d25be5ea84a312de046c6498013191e42dc64f8ddf16d142de93e880b11061f6438186b30cb22e0a649c013191e32bc5b986590d6621d25eac96f0236128c5ea86af1926106ca2d50a3930e2c52649c6af1926149c3e6886b10fa200c93e90eb0e0619646364c938d5e14843e6887d1a821abc3e486e9104a14a4a3c8c93040a19641308d4d26223adc84cc07506d60fe463f4bd58d5e3f447a8886b100649f48758bd49ea31ca48c98bea9bbf1acc64789868837149c20d4dc99a8245d4a024b37840a097a4b7c0131646004c6e484a312de14847a88b369b93004c6e48ddf12de14847a8d41d1ea203b41559170a11f149c2948a749fa3149c8fa4ddf85fa25bca0e82b70a423f4425186af1bbe0bf4a0e908f01620294152508fa8f214cc57c908f059e4162847c299059e4aba7e8c30522d2029c05881cd12293d4617e817327fa02c40ca91689d8719649238de492df14844b74de58afa18c259bcb3728f24d3a6efc7292509372e1008cec9647) (q (ReplayFast.packedGroup 6 0x1c7434587ed101612c40768cf902e6113408d92c31e55209e17e81371a46144a40cc0130382147c6378c8b087a31e41a9852d103110f615b82fd026e2452169cdc9055625ac30582d3081a15f46528cb717f214b49a7440d8d5e209c1a9910085a70adc34a86a90026147c17e81470dbe0b6409b91290a2614c4039841102262be4057940f05a6245401a80870abe15642ae8e6f087a41ec7a68f9920c6348420692168c172c1c6458bdd0c1615f45be496b8d5e2cec5b18b8916de15f432c849515a5209e64a849515ad182e6378b07191631e424e8b0a86db1abc5bc8b8906a63a7a14fc29f0c150d5659880e715a10a7e009870905fa147c36f93c10c6e0adc14f83550382209c59b811b026e29c4543849714a60dcc7a987f30fda1c9c40184fd0a463cac23986070cfd0d5614f801305fa147c36f93c10c6e1a74417880706da25ac1aa896997d60c3ca32480797b62c14a228b6086ab125c1aa436d96da12541aa429f80260bf428f86df278218dc15b82ab053e07044138b37023604dc1b68807040215f4643480797c22b721b6c36d100e2bf457d852d17a10db65ac8ad116b614b45e6429f80260bf428f86df278218dc155836d12d23adc14f482f8e12138c915429f8afa1abc5708b4f053e2c24417849515dd2b865a78adc95bf039c596429f840a0a7c676860718252b762be86af16ca2d0c24a91b11f3d0db62be801305fa147c36f93c10c6e1a7415586af12d62f5c56e8ae106da2b7c577ce910cb221fc7794ae18d5e15f45eb8add0e12338c2fa86d309c6181c12f4add96b22cc432c849d15a74aac779425f8afa301c24e825e92d7004c4b4c70905fa147c36f93c10d3a1aa409b91290a26110c0ba8559245523ae410938e86ef181c32c8376905f2b846338adc86ab1abc9528373168d039e187934f01ce148c9f642498026147c17e835528b1086610c8b2f0c160bf412488eb105e0d4c357896b16ba25a24b5c121189123ae17e813728b2004c28f835484931abc17e8c6f0492048463c424999160bf409b82f3228e0c141198ec284330864124462985fa04bc35d424984922c946e486af05fa18a46528121196d20662be86af16a22d8a381cddf162d152e2a587028493372435782fd0c5232945fc8121196e2cac6e480130a3e0bf409b82f328b2451c1828249046623ac0dc817500ea206412e46299b92004c28f82fd12d62b4c5b483530cb218a45778b1296d33724009851f05fa2c5c32c8b79040a2f2c382830505e208cc8f08de495df2da4952859d06ed2b4e00982fd026e0bcc8a3830504660a4447585311eb60fe49328dc692d73724009851f18de2c1c5698c790a5a07fc4b54ad38026147c17e813705e6451c119829111d614c40dc8f5b02ea0fe403a8f271b8d1e4e35c8bd48433004c28f8b2315a61e4c0e08b37043229c45ba8a528433004c56987930382147c59b8218904f004c0e082fd0a3e245210ccb2305fa2dfc57786b9092e209c32c862915ce086460c4aef96fe13c435a82fd15de046c5f0c497104e196458f8a4a96ff0bf45bf84f10d6a0bf4577811b0cb22c7c57d8c070c0e0dda3c9cad316461e4c17e86af00262f9c5f086af16ea048460d4be7824231b23c9cb230f262b4a5f0c4f1169f1c2428f8be68f272d3c24b84f100261c2417e851f104e1e4c35c86590c522f845738be7a63e172459b4be18e121abc10c8c1917c24c7c1878be68f272d3c24b88270afa13c435a80130a3e0bf4577811b025e300c32c8c33163e2b9c3c983770b3a50ba601c7090a3e14ec98f482786e6181c4134bd58e12138c5c0c6190da52d3e17e8b4f16ff1ae432c862915f6086463546298a5a2c7c381811b10fa18a48a34b4f89e2004c38486b505fa2bbc08d8659163e2bec1bb85f50c0e1b4c2718c06963f14b424e922d0e052b4e5918b1f164a2b4a59bc70909c64bda569ca870afa1abc17e8ddf15fa2c2432c849515a63a4441b887f23723792592c2fd026e0bcc18a831711d52c7e58a8b230d5e51345f58ddf15c123ae17e88eb002604dca2c916517652c5660180130a3e0bf409b892103722452585c57d04bf1abc12f4af386e618349834ad78d5e2bcca304969991650d4631482f992a2d3c628460b85fa004c28f86df0ca64f021b6c49728910d4e24b9440843317dc32b837683f3121405941218a5a25a2009c21903f2004c0908127197a4ffc63d421983f2004c0908cbb163218fc0938cbd27ce2dea090c01303f2048410c8b2328a108669ff93be83f307e410c8ad716fd08661a9812103f2086456a41f983f2048441784d516c2336ca2e8b0483f307e4090863b06da0aac585860b27cd2c2e31d88078d5e303a0fcc121024e201c0fc496b8cb22f2c3814969893a1f649ed880b060a44ec27e436d92d20db44b58ad7963a0814324946b02412676102879122ce20746a1496b92d20d4e090863b06a525a61b68b7f06da2b5410c836d024e2e022a5d24509850db617e812106da152c41784cf12d6149c58886af0c9225a24b5c121105e152c1b682fd0a4e182c31d86af12d3081490687910fb20c148b3880b05e60aec08d88b78d1213f2417c54b0242004c59193e68c5308cc41a8de4843315f431d82188a9704842a58127100d152e09086af0a962b5c3248dd08a9718ec646812086db04841b6854b0c52) (ReplayFast.packedGroup 6 0x2cc2669c46d264d32f623084bb264d3296233834f074532861ed926a991b034c0be8128990f0f342128d5a990b15040c18fb898f7038c7b14c639ebe023a3a6c0390e99259e0638439011e007420947d38fde1f4a361c2011f850fc636183f10d7a13a2361c0ad0a72259c1f890b50d86216487488af0a52318c91e4c6f826e1aa417944c3a6962caa24fc0d1093e130a635d05d0b96414a633c13705fa0bca632c64322e1318e02c8057207e0b1c7b649c1824649f24dec2af05c10fc61f888ca936b02f40d7922700c10fc64b389b507e126de66f8e27078a0ef485649b58a5222ba4c9c2af0e39259e4b380af0cd120662c4805b00b220624b3c27112ce26f44e08c63136e17fc1f8827112ce318c4db865b00b6015c63289b50c363dbc4c990c298cb09c44b38c63136e43049bb89ba908f1904423888098c7016c02c86190bd926f63088c65136e4b64430882b18c643044db85cf0afe26f2632c27112ce016c02c85ed0c2e26d44de86110c8210b2631c6571379312628e931e986711846694575811615d259bc51d166d106e31d841a8e07146c3814c0f8c763792601c70d1e552ff6328922e97f318ec8124be787c6351a5f0c0b91b4118a628d862896ef193c5bb4bdd8d664f4a22bc0c71ad9115622b86f908a92f6e0bf8b30822f0f2401e80608007334c1e09141109a003c001811697af0a7414d80b297ab014c8a981008b1f163c89a4bd1a2a626725e6c0f524852f2e0298390974b0a3492f4b9b8c72190c631487990f21afa5ccc5270e0d2e56036807308b52e4e03780730a250cde17e80a901560c8419b4b8ba39a1cb22f2c5e50d552e2618081c11b392dfe24b84b296fb38140ca819b02e92dde2c682070b712dd60c8831c96df05e40ba8b6d81ba499a5b4c229201d2d96019813328a52d8e294887284b708dc12d4b618e023f825aec06f00e2451a5adc6f102f12d6682890650e0241a2599c073166518a609a862896a30a1c1274b4f8a7214425a3c0431a4107860f082509687066c18e4b3b805a36b2599c3590065136626c8b9b09ae2e9226cc4d509b12cc60688110965f0a44129423f8c5a08fa1b4c6a90d4e0da227ac7a9109e13d41704b2d852a0882595c30b06512c4e28d8b12964b415c58ad0830e02421a589c4a7026a105428941318262143a57cc30f15f12c4601c8060961707f46eb4b09a8725042583c1fd0461136626c8b9495fb07f43a84ae195c241f257dc04f17312be61898b9295df40641148fe895d70c2c383927505c52b86840870120a909261248a4495bf022c9744add8d66378a56cca170a5a285256bc47921a92b468478a810a5a29da260d09509812676029810492d70c4c5c549698f4a21fa490c51f278120be06f80e10d55209e16786d49033185435c85ee8aeb14842ba4807a5b61b0235dc6430dc1020604081748c53129c28745f18be2210a305c6ad1bd913ce321924e890b11f423d8bfc887b0c546994249946e132c51c4219894a1052073c21901ce004c28f84c50e1a07042b886290aee121417e853b026e09240ba8695010e11347df440d94e2132c53e429f95ae29c2090c81914e5039e07382191646048212fc4d714cd048609089fd099627fa090c25f024215f4538425f899629f450a860519c50486509820525cd039e591821901ce131400982fd0dbe048412f86ed0dd60a7c88b8b150d5244a212fc1210026147c17e86df04be2c5435486950e060db621b86fe824313cc2be82fd0242182c156840c82431abc5b78b7906da0aac090429f8026147c17e8137053e248435491290abe10f214fc01305fa1aec0dc856e84bf1314009851f0ada18a429d80130a3e0bf436f813712421aa415586950e0625ac37f844302ee03b48b840e781ce0864591825f160a1abc588829f09922baa1aac3732271097e2be86af04be0d544138ad115f64f8457e4355969e004a12fc0130e12131458a869d0da620bc2fa882715b1039e59182190d5e097c0738ad7053f004c38482fd0a3e1ad4591882f263e1a74291829f162a046c1aa910312d10d565b6812116ed039e12f80130e12131428f8add06aa0aac34e86d30bea330c56f84c901ce2cca1aac25f15ba0bf458a86af133a0d541bb812116810dde2648a1486ab2d0c2648b6484bf004c38484c50a3e201c12f82ab0d3a1b4c2fa8cc306a9097e56e8807162a2f5c12f8377167d097e1bb825e95bb004c384851f105e2cdc98f869d03722c5429d4ad99b962b4256bca7d0992294a569c12f0a75209e4ff84c913f1206652a84c914fd1fb69d382ba8e0704dc28944f397f20c3c279468b814e029419044f396562e2468e8bf8853f004c28f82fd0dbe248435d81b9053d0da61b4940e883715f43174249826e2c9412443538a46408a10cc21916463232169c65924621afa14fc68b02e9086610c829f1b921a5415586af0026147c17e86df05a6194c37f870d0e0613cc20d8353092e50bc1ba8e9f18c5106e5ab8b8915b2106c5bc470380261c34354851f05fa04dc89485130a62157c039841502ea2be400e80a7012113ce6e486af191631e42be91010cb21abc3e6931110fa13cc8c9468b8a3e1bfc226902286a72fb458b945f1a390b4e34a82ab0d52004c28f82fd0dbe0b4c0e0870d0dfe20644138a9b00261c340e086af0a3e0bf42be870306a6))) (q (ReplayFast.packedGroup 6 0x3c1d1489591163fb4114901c911708b41178fd690e708bc1168fa28f6f03a409e4627803600c41ca45ab80a64a4a2a7c30b221913ee1ed85b685bb11ec2a742a5892a132c258415181ea45c208fce411d4d007e308801e823b229c6a0401f803e233c08e807300de264408f82a502a226cc28c851082a3007c4c882dd003e0474015913502a243da16ec01f119e27143588473133e16ac263852510e50a964eb802b076625fc31e89c5014201cc015806f091e11ec15289b30a2a144489a899f09261be426392a506d60dd46cc89ca854b01cc20190c50a4a267a08fc11d0056047c1d941cb880618f461384fa82a301cc036838708a9047e00f8991119e04740a88523138a1ac42d5811f2042267c4bf84c725f5054600f90f6824f02a4039806f169d007e08e802b003e0eca08fc02b2269041e1ea83cf1df502ae03680710dda1bc413b401f803e00ac00b806f0bea02ac986811f1c9e0cbca2940ab8156233c05480a1039a01b40378017004e04140b7889500e6227c083815103960abc445893b024e250a083c89f015202840e68017004e0414036806f02de2254083889b055e246c46a81ab1c960b7474c415180da01bc00b8027020a05bc44a81cb057a1e743cb87710f6e222c45d80730356392c0a88ebd0652189c16d8942839701b4037816f00e6246c46a8927024f06ac72586271d79041e05480a1039a01b40378017004e04140b7889522e2244c48d8911139a1ac48e840ab8d72233c015807100de02ac879810705ee1a9c97f932e820f02a4050807300da009c00b806f11de23d44808127120e072c08388d311f206ac07a8e4b1d7a18b475640ab84aa02ac05082a4919f047401588cf226a24b63c983b291d3194488548778d3a1a9c2f445ab8c72275a183c6452219047e17f82f9111d047608f811c84774b7c74d42399c8e3dc40a68eae823f08e42fa811f1c9e4c342d5411f815202ac2fa807100de43fc191869d065e4c2a08ec0ab0152007c050807100de17d408e823925ae047c4a3801305ee3e6477b8998823f275c11786390f0224b208ec22d045e04744a3811f047302ac05082a6823f24b487f8305055a21da08ec9d7045e08b4055802923ba0b6447480ab015201b4031806f172a047c7328467069e397411c823b1c9e0c644ae83071cc23e1405b803702393976036802700e201bc7c08e5d1faa05343b08ed29ccb01cc036802700de3f6c7328f89029a1d8476d411f80da009c0378e631f0e3f640a687611db1047608e811f10252e56039806d00c601c403790151cbe3e0c809900b016e00dc08e811f08ce0d3c11c823b10250d0e3268343070e2e52724c14d1c913a7631c87809c7b38f474e4ef78d3a3bda88fc5170a254416189920ca207052c0d85101815214e287fc07100de43e287dc07100de0bec17a50f985f20bd287bc609139543ce0558668a1d7193489250e7806200bc15c50e58c9a16da6e5c63b1b95436e13b9173072525b622e845906d60fe44b6413b85f604ec1238964827700cc09d9452976f1b7c36e8bb6a1ab09dc860c0c5011d42fe31c9450a16b1adc85a4923952211ec532468792461a1c2d150b78a1244b20ecc64721f1074e0e981d905752dee951940495ab2dec0ff8ad49a3f015468f8394963308040fe8b18939f191c21889cf0b4d42d6136820ca1471a1c15d41b580c2489c0da50998d6e1ad431150958e361ff2085c10b1949423e0e08570a0cb14f4247505d8892369a824c0bf022d409e320864318852ce635b8b389f9328544f380f514cd0b96157823705c93d3e80e8f4f058e416a583c57f0cae17ec7e44805900a2c1a282c1ff270d0d961b2850523593fee1e18ffaa04b193c2dc4b09876a2c227e8c3d90fa63d4a7e3c6f90df605d27e1c0310052008c00d82fd12c93efe068817f27d53dee28b851f027d3dde18982b105bd3ae635886b3142538de75c8f771c6d3afe32685be9d7717dc32d915c9d73053c71b4e33829e05247194b9186262e42317c639247620c431789050d021ca2728d0e5060e45fa453d34b114d38ee71d814d0292394271dce3b029e3dea74ece9d1c313aa67268e0e9d4f387c754814b1d7d3a96752814b1d713a7675d814b1d4d393674e814b1d6138de72681491c6d3dde0a68f769f3f18447cf4b8583fa07fc5c24f9f8c1217fc6634f99a5fa02ca088c0d50221368e0f28da29edf03540944f6d860205d27adc50926453d5e27893229ea305f44da4f3382fe26d2795c34f08ce0e92793c03700c13b0e052848c9d6f067409e4ea38342488a74fc06900ce38d2020c14b008201f2737ca190a5228521b4c36905e134660608d189c4f162430a85b8851f079c14791dc9bdb0d7c1d94de58a5228e40d589e69a1b11c42328546859b34341664de3852e089221ec2f90a260d6421e9452842b015410a82129193133c4644ddf8d4a4c5428942cd85920b340c58110902314bc09491cd1021375e32d85fb21d9374632c88eb270d372641588809b5b1ab49294da1a72218ba6b6c0551665356e21c91ee9a9b205c43e911f0a8d350e27b8f829a67172c2e290729a470bf4179869505ea01c4883865122d1348612280129a3b064403780cb016509d60b4827499db19441504ce382be04fa5c5c03901a6052405e81291716018266fc3b30062088a66dc18d0972) (q (ReplayFast.packedGroup 6 0x1d5470d87891c2e0d2c3358e2508de2ce41d291ff13b207ac1538e151c160a1c05e89ca8f130fa469441eb81ae049466c8cd704520a840f58e0c8eab38644e280d70cd638942378b39069e1d5405e8e0b0f120e943e59207054e0a8414382551c22075c0cf4789876a0f0c24885691c3d1d5603589c501ae19ac71282831c3211bc4ec82a705420a1c12a88691c221d1c31681d7135d035e70c8b39024a387449d8e1b0f12384403883930eaa383c67f80571c0e244406b828112b924460bf818b19e51e2670c8b391c3a24ec70d87891aaa383c13d89bd01ae24447034d55824a01641448f988f1324ec70d8e191c3a1e2468bd2611c1d1e2659c87890f96481c0eb827b01ae024c7128869033e0a2c953493b9c3a087c09280730eaa383c49d82a7128f0a2c70a82c7128d33fe092933f072524ee09280730eaa383c70c893b1c4a0a3405980571c0e26f6709832f137924ee23083c1017e2ce414182291c1a384c19f832f1c1638540c085e71c2224ec4cc91ff19fe0e924aec95d1c29343e147927b04ed341e66c8cd71ac2384a679ccf31c29238611f88e096732ce42e08f1e98470a3461149c5845a08bc4e28e0e99e70cd47054cd59c1a179e14385e6984f0a8c12a819e972311841db8cd4939738440c089988443032c110490186ae2402335ce2319b2335c066828d223219ac2468943133f384c0668d691d263582335c5d71c1e0ed41f48e17007a384c6aa8e0b017a08fc335899e9287123428e849091c3250c70545e383064a0a057c5e300b638642338e1b00b2383c70980af0146336466b82291c1a0a8c470826f1e16445c21a848e8bc7178c09280d9851a03622f1c02b00e6007c70d8e2308ce38642ea83e3075d087e2f28e07043e383c70982c71c2a049414585e2843f0a2410f412d825a13c48d645e5824a488a2f0c5e10bc9267e1148e0c92ff0f8c89a485188ca11bc2358e1d1c32386c039885086bb02fc66c8cd7022e385c1ae8061076a0f041ea8e191c4617741d7493b9c2201a439587d710d324ec70a466b8e561c6c39683b51ade0f8c1f48e151c32385c140834b0cd638440eb8ec1019e21a41468e2508de47da434c66b1c2235bc70a87310ef61cac3c281251ad235ec88e832504aa382c93c886903020b64704899f035d19ae14389ca847f02f403041eb84de09ac2b581cc833f09fc11f412592fe38740f58e0f024a118c71081a103462e42092c1eb1c1e04940338e090332066c5c8412583d6383c335819f1c3207ac7078c271c4a1754679827b024a3842679c19f1c32309c71285d51ace385c4bf8e1d017e05ec9009225022d309e4bf8e1d017e067c70c81eb1c1e05ec1419201244a045c70b8bb386ae345a5c8c9bd1c0d2ce610e8e0e8cd708b4711419f92fe38740f58e0f02f6118459c8e07033e06640d081931c2a38247108e0b0502019c060920123fe0f043358b91096e387c10e83a5045a0d2c71183eb1c2d2e460f58e0f1672381c0cf8e15050205ec0cc8e0900ce25fc70e81931c1603041e08461240247fc5c88c270b962ecc7124c27874a08a4116834b1c1a384c7118d071c2d2ece05891d68cd707ac7078b391c0e067c70a828102f60664704806712fe38740c98e0b01820f04230920123fe02c43354b95876e34b25c8c97f1c3a2ce470381931c16068471085431c3e15bc1df84b7182919ae1d38f7f0b8219aa59cc1eb1c1e2ce425f8e21034626f259cc97f1c3a2ce47058b8f818211840014b3983d6383c0ca89bc92ff25fc70a89d99ade384a4bfc97f1c4607ac707817b014a02c414089d91c0e06640d081931c1238847058067017a39dc5c7877516712e3e0bd92830fae386c238846d1c4a38641f1835f1a1d2ce60d9853d0a8212441f68e1e93b307ac4ebc2c71c1d272e1318d7a92ff07ac1168e0e84a707b4129471587c20ec20f5c0a501620a9c709833f065e07ac705434187c21cfa110c3ed0eb107ae1108e23017a38540bd80a50162336466b82c323ba0a3c1128e131c1a006c01881eb03d238442e085dd0bb6175c3558e191c4a11bc4cc8d9b244a385c67583b5078238746b4939707220d0415186930921179e13182a28443467411781df1c1904360f38e1100d2077c7068e0704420a5425f8e21034607442e085e70e2a386c08680cd1c391c560f381e9052a068c0a285090645179e0148bb2821b0d3c01d878901ae1f2c08687148443079c70881df1c1a00c4014802304fe3894110872f1c4212fc70c85e70765088613f8e2512fe08824e2d27b1c1926f61638e1492ff175c4bf4221819a38744de82291c1e029c4e58e19138a08824e5c0c91c1605fc03480cd1c3a02d41e08ceb0e5648943eb899904fe38546798e24938b00c41d949bd88be118470d8ded1c3126ce13182a0933f051c09e499980d209f490049918aaa14e2335c66b1c4925fe1178e2292bb0cbc70949478226381a4a1c33f1c2524ee0c0818b030e382c7038d971c11249e70891f11c11246e284914a92270bf467c491182f6488a3d5c7ab1379241e1368afa92030f7c68748f9877a0f0485448f59c6e3a82477c30f06262e3a46ac30f1721234e4fe89d901ea27d2098c51b0261233e91c8efa917722ec78684251c3922ee213841f1c3513a62748dbc914f01541cb4849816e212244fc6b52779226e0278b38801f) (ReplayFast.packedGroup 6 0x2d2227dc3e309f5308602a8c209d4329a407a8a16941b3a845064ebb94e627cc07a8a20965706ac5954ead855e080460f4ea78c7230ea750c9dd01ea289a74fcba719362a7a140c6410c722a5213ec28104fa402a74cd2c9057d3a4e34e86950d461aa41294e91862648f2732c3130e0d136e0be84da9cbb191433c4b8b82fa2e2a59cc03d167126460d1899084b718fc12d4e4b8c823aea020c0b90081039e2ca80e68eab119c85c46918d221d526b2c70d1ac91a3628e868c972b11845ca4d4f819a353a5cfc06d173d390605b8f2699a712dc6694c8d8292323200bc02b002d31263848c489c6f019474f4e2b833246a2661c0c720b9320635892f0935303444d44b6585fa2d9260fc63b190124a631d892892df18ec4b74aed8c7e330a19bc64715d9097e3598e90802f005c19b412184be0482609cc130a52307a061c0c31b4d389635686b316f123e60618f4689b702e48814111830a044210dc4bf0436087426d421b84364e22196c32d078623e2711d36920d91d5634c86a70d3e1d52710c2950449387e29493569c3b004c70dc651220d38662bd858307a1385e32d92be9c2b1ab43e64e138a524412120c6b927364cdc120938484c31ba41304e1187ee33841fa4e0f8c324c32706c4911367029429c45e98c8626ca0eec589266e07742f448478cb6211c9aa4e0ba78e46b266ec70d0a3e33743ee4e098a3e45b227ec497259a13f45f1c0ed17c5381e382915b0cf53726328800527a936463228dac9adf0dac6cc4d658a3e423a6aac6511bed34de2bd8c549a2f19143c84d158ca200148854c938d6e4cc2169c63905a52fe607a84b49497196432d8cca91d714643268411070a116a43cc183030221e2429c6410cb223ac5fc44d1992619da12fc85309a2097a429ca490996292a260c4c110a629aa683c0c9039933fe8738d7499e7196c8988dc90b9d33962ff8c568ff71fec6ea42dba0160b6c8074ce38d62437266cd17b0591335e10085a099ab21144118c54992319fc393879a9357131c4d545a18d661f2437088250f3e428c2d04c418cb23e2a615c30b2479309e0bf81b08fdb0abc3f643558c760d525ffc5d71bc522de1c38ebe85c321f40a1c7a90e4622dc170413d827a050c0ce850c872b014c9e3839497cf35d489a402d805a00c487890eb07292ece59e8375167d2d6e4f78a6f01ea28723ffd20b17f1136e23691fa8133136c3fe87ff0e361de41d1809b013206c259cc3cd190a489c11f4adf9a3246d467749d981a61d324ebc469243d272e0ba804b02e518c6028804d02ed0b7e31892bd05bd2716025808e8eab35d41d740d79c56035a098c53102611a3634686970ea9168e10085a30581083e0168019041d26f66fe85ba936711ec33b49af8c8636b24cfc6b3221925764ae9047045240224aec22d045e3f7a173c37505cd251e18181728b474b942d14943a0b6412c16d8f9a9277190c5ff492788720462488c07324b123866488529195121a64288a9114e6131c53f485190a23104535485189aa42223eec70d0602453a3c5c651091913fe20191a109fd1d1e12c8713057519ae32785bc84cf0c0c099914704ce05ba165c2cb09721c1a316c0d519c917961b583f90ae9176e1878326881712541ba84ae86bb068c29c430d8ca2004a13dc65115bd090e06e8ce2843f0c3c1898a22824b1bbc5ad411781823592086c4550ca2452c28c845c81af364461540af818a099492a409d887e4a62001c0af0006383c140827b045238547088e0d1c260cbc4d94003815e027410f80af013a000a057c10d015e386406b80a7024a03344288e1d1c4a117c08b8e1b1c1e0d7c1168d151c45045e0578e1908ca0c3471240af88c211bc2368e1d1c4a02bc710410d8486045c70780038bca381c06b80b5014e477411291951c1a08bc71180cd0192177470e8e0b1c32043400141178486179470380d7016a08b47118e13019a03241978e1d1c1605fc20587d724021cac8ff811706ba385c003821d0eb62ecc70c440b80d2019c493435d81ae02d408b80611c2e0f4c1e08e1f1b523862121c5e51c0e38544eb821f9c2a49ec706803b01ae3c7c2f28e07019a38740c580b5045e1d7c1478e2303d238442ed8999244a0d720f5c559216d075e1da873e81af271471180d703ae383c2ee8f1e83af07ac70e80d700b604940eb846508be389470d828d23d9075e70980d700b604940eb8e25051a024c0598e4f065e43fa0ebc0d700b6087c09281d71c3601cc4a380b283af102c708827b03d6387405f87dd00d21d1c3c581d70cd618b41458243062638523eece131a6e21a2335c0690e8e1e2c613440b845233520f5c125138a388c06b840b1c1e07ac1f1849112862f9c67682a119b208a4706826b1c264f04168440b851217748e141eb938a388c06b83e319ae3364488866b1c4a049402d83931c2209fc4a18be7083a075c151828b1a0e385421b84471c36385c235862d069a102c3ee878b0626090a06bcb39138a388c66c8cd71c32035c3358e2503d6238424689431276267c20e846f050e38446838437088e386c70b862d077a102c20783a492770d3c1a58e1b0f12385a470c3e91c2e0d2c1f48e17007a0ed423783a50fa21ccc4704911891a250c24887558ca243620f5cd17138a388c06b8e190eaa386c3c48e17077a38644e28e2301ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37463208dd08c0318046d6413ba1f604ea124c6bd081a22cc1244cf986e60dc452b4083810633e2865c4c50aee21a27b9c1c10a3e2e2406e8f6c88170dac2054ea992d22412724c0dd02090aa613682a8994f300c1f38d64991f488c9148193068d0a9607a82a497f30c3c51f47d38d521a7499087d292cb323c6534877826600ca09cc2fb005e00644b28bf9048a04e40594515882a145234ac69510ed38ce7548e331c923dca470c8e10a4e4d7a298c497259d06ee0dd85308cc7198c21750c58f2a1e848ab50b98606324a85bc0dd1f8d42be1c290e49d4f190c75350ab8b124cdc1ab8f108e531ca4a114af58c8a190c57a50a38a3e1c348b050879b5e1432842c64f21b12c9e31c8645164d07769c286f90dda161c0ee85769693193c5a45045814e123a0eecda903b914c629885729e6347cc79850379bda11527f6c9ef03562a326a6cd4d14f13f6607a8ce29fab145c37f4ca7a85a329a125c03104953e2e18093289efb46ec43e438988260e2404493f88bdb14e40ce85128b1f17b42c785ea9eb3135c50744cb9426132c50a4f43834602ca7a0c28d016535362658a6c8cdf14a43568d4d0cde1f32798c0db023d19be33a866f25152b8e1568ae29e2f0b548424c158cb217a2170c3131732149c09182e09827304c293852d18293c1e1818edf811614840ba4cdd829248ca607c1c125ae33746b2440b8a42102a0f6c1ed04a1207e40f8801181d3b6e053848c9b1f363c1a34ec3855e2bb2726c2d50fb9008e01181769bfb0c747b64d6da5c603b4a068dea84e30c0c13849e1a1ce2f9a054c0a90162066c0ca88871ada11347e348af915e27826f9c08d08a9005600a8f4096e300545b84daf802a3e2a5a4c0151691337600a8cdc937b00544de4911802a2442016c015005935b600a8df29a6300548f64d1d802a35b206cc01501b104ee00a813a99ab00546fe4965802a25921b4c01506d12f5e00a8bd6887b005421e4c7f802a34725d2c01517492d9600a8b649667005459941f9802a07e2241c015090531be00a940e97f30054a294b75802a43aa456c01511590e4e00a8392956f005492f4961802a48424afc0151ef9236600a8dae8e5f005439748c5802a34c2059c0150165230600a90ee8067005401948bd906a20b2457c0f5141d22a61ba8a469143190c63f48919aaa039a443c0151d8637ca425c6050c8236b240cc65127a9102e181808b0aea05dc1fc8ab687e318246e542e7855a0542138c651011609da0f8c64115b903fe17e8c6f0e0502b609b82f481470bf499e405b85ce4ee4205405999aa17a202bc84b0bd1009600a8f592252091c7c5402396ea05e2010c0c9215500561f880151152016402b8891115e07c43c993430046008425d8f31040208bc45e861b1e85008645483f103e21e4c9a18021002a01649ad8fdd045e186c8204023802a22a402d80591fb2080411788bd0c3640da010c27111523f54450401587e2008c00a88a90422206446088a9000a008c00a82110416412c96e90450042016c02c80251faa186c7838edf0b8e3c5a012c015000a008c99f88a90422082c82580a30e16231428e808f208a4b7400180250a2e104c138802103e6016485788d912c2257c156821d17f2109476d402187e24cfc45484c50e161ad400280ad014601640108015004609c41058211118a0bfc40c904b0a3a3dec07f92dd011e000c443908711424d0c7f68e4ca10f22a400a80230422186c0f8503f86960de27dac49519c53eb629193489e9b41bc80c85cb210d367e8028229207d30ce8a08c3291970c4c4c54897843a17fc44b48c5802a008c105933f05fe001400a80231b3e4d9a454c2d51152232c26290bf118922a646592d910b243a402d805900ae22bc4548f4d203241bc16384bf0e0d22a645784cb115121ce4398fad04523ed2847c461074542262788412a0bb13c4094504b8606193c4904095812a0182804d1b702213fb6002805b004a00541fa83f3090215ac2da83969fbf060c0d84fdb8d721b5a7eac4e307e13a4e31c86570ced38c62bd86af1baa507c40f4e198b023862605c57b0bee167a040c1bd010124360298c0a90ef1a9c34e86a30d5217bc486887696330a44749464b870e43922ddc61b0c96186c36986990b752b56321930483bf16340ef85b88837479420d423b96322b5211cc23904752ae655c852d15652dc6037912e847308e40a781491c612d9ea3c8b6716e13f3e28b84a8985b18246164fc19fa615148654e9988ca11c423590c497f32fe407a8e989f4705fc0c58fc09c7f01940358e3e8c5f19643174f9b85f60bc27ccc41d08293d2625b8f489f17129c25280329e47447c29d41cb8afe195c0e5444f889e369a78ecf1d02fa06147914f1da6e23c727c4c6b301ea4daa7a0c0711e8121ee033887a8f6f12e408842eb83360bac3db4f87980230e41b98c589f0b02942484b678a5a2d9a7c0c2f905e13dfe7bf8fcf0a7e16427bfc5410b2134ce8468d3320393dc618d9054968705bc0bc851b16853d1e0668490881f1d542078ca49e4f06748c3802f12791f4e34e86a70bd50f6626491550fa60f6266bc64119ad3c3610086090fd93c2e321886a99af182466b4cd999b20ca277dc37319013bde96492cc9da7185c9c24ec18b1219aa62ac57f18a93afe31c8a1e9d7b190466b4b4996ee) (ReplayFast.packedGroup 6 0x14a44bc46918d220eb42db49798a8e25e49aa47218a421c828b4c6b10d662d7a566c20103fe2b322f2c8530bca368240fc659103d354e29493e51aa64832745c1ff040227d211cceaf04723ccc7454b4b86e62d2a3ffc6590e0a181c3ff51658cb621d22cfc6410b3d458e23e8e1e9efb3df4a114f878cb61ca222dc73f24d6116a23bc477087535fe2ca8f8706ea35fa802c64928dd30d61238fc280e301bc038806d1f8e09da086cf47021920b67d590011fee40142a18c348b9b20b443e85cca2c3148404392c4a2b7022c18185211bd63f840ba51558a42021c956512ba79e0c72892c447210f00148514fe181ba26727bfd3c7133a4fe27acc69726753c360189340910f06744434ea7841a2ac254eca9d22722c12716c6af199d37f62948f2e95c72b8c5584ddf81ea31a2165d0e90f420b2a6d7c65b1775191e32382e698b73cbc62d4d7f86e2303269bcda707dd17369aa84b70b9931be7ac8a12987f297c536836f149d22a667c88a8977717e469b41bb8e1a06ea10dc18d04352eae32192fa871300741c440a98dda02a25d1c6411e1928360a38a0c9667148c7bf4ab18c222ac2098d2d702612ac60558e551b59251e10e8b5a921b0c0486348ad828a38b2279c303224913665999086887b18e43218a62885b18e421643e98382147c7b98dfc868b0fac1f441278c72049a055c38b22560924191864f0d6e001485180ab0d7a13545dd8ed31a5d02ae19183450cd6162430880ab1d4e43246bf40ab8c221afc42d86ad1fc20ab419183450cd615e442785890156125c2798c4f0c0231321a2c34507173a9c927434586d602ac30886bf10b61fbc9a88f5309e630fa055c3230c9e44ac1818fe10c221af428d91250d82216c3cb87a9071609240558345087a136492180ed128e046c91944d989b23b4c5d584d5156110f67f0861122560c8c28d8303224a0e2c12486bd01560d14360885b0f524e4c0768947023648cc92790bf024f190c5d140ab8a36193c14e8303224a02ac09b8127270243c44868daf08790e2e895851b0dba193c35b90d904910c8e57b924e824f146c5898127026e377c335838b070622b4012813b18de091c0d1831506452f8e90c8be3259944e607a93a30d7d44ae308912b1d4e36b2895c6110d82216c3cb8fe11936493c553c6390c862a9a7f0d0dd143d0b4e1698a1e8c2f185c2c3426184c21e6a76bc70d1fa93b1e76b82291d8d2da65b48fe0a1af18e489c509f9ad2142c13d5097923e46125deca89080629925ddca8f0c022a3240fc81f270d164e0f2859297572eec3008bbc855301341544ba98c86314a558cba90c022eaa555c40311792aa65588aa9093a2aaa45ecd4b117a33927e5c8c10aed2ac624b849515610b762648fb480af015c16e47878afe195c3c3459f8c0e167a752c64525753a4e31c8fca8e931d243c84e3b803602326e9c36f14bd34e671d8ea50005291e4c08a46863f0c7c69c850e8fd71fac43540779d2601dc6e94a439486114a098c13101653f3684b83c9213d396e32c8a9a807700dc01d8e5a9f8b3f141e48fcc915329244548a4e87d30fa42bb5091879e0f5484850c98cb24de2863c6dd26792e36189830f171925ae187896a949b435c52650a98c86190462e509d8a7615ba7eac6dd1fa93fb67f68a40a0ab148c901502d8a72143a61ac37106e630d27a5cf4b20aa0b1c80b502ba05640b2849cd470aed37666ec866512b93be684e83c9212530a685483d71851233e10e89ee917722ec4678ef8a15330a41e683d3215902a60d180a89ecb48747b24c29a1520f241e790c8949b301423d8c28948f291c23d8a4c9c6708e41148e329fb714cc4c08ad1218d260623e847914b9171e3858fda8b8b260489545c38b8617142e390748b87404c2e1901ea0570f4c1e6902aa29f404c1e09016a163087471950a9a1620f548545147a0020f047fe51458b660cb2816d02d079240e212bcfd71cbe095c8054f1987863c6289dd033078240e289cc645141144de2ec8be6a26740b41de90328837106c9c35067807200dc00146858d0a0f541e4906689a319642684e239c464da49a3512ba256418a898c61526193bee2be8efa86ab1abc1aa512f9906131c64f512b877a41ba3e4c373159e4cca342d07f079e41822cfc6b10f9220941b9859f0d0a4a926bec347237a0a2c6be51258dba146c649511fa8421b0288ec4cf1bc1442e54e80f51609441e189913089671a14259510588f6190c33f440ba59a3d4c076840aa2072bdc6d64ad58cb22b52521cded07dd1c9631c87cc8493184439286c110b243a41244725a17e290c308830f0e4943fe1009404a1f71ab43c850f7951a43ce23d8a60a1df16cc79e50eb804209c286ec639249d28de9e8827693bf277c51b50af9e7a2ccc13d4c878afe4372443c0b1110d264e4f693dd147d04e605b8c86804f009c09c41bb8a2e06ea448c6b313250096981802481471b7c05140818a422242016c2ff010100a6014802c960f18e458346018c7218025bace3f16e938263868e08981719046054b13805e2c4a71fc58b215d2e4e0338e3e96330ba458c421b88da086a21ecb930879209e384882686d350ec1b44da18c723682643c043190d20460c48810935300e44d442418c2a0902423c609108d099e15b8266805b006c01641178306045a86ec6b3283d)) (q (ReplayFast.packedGroup 6 0x335433583850066091c0e741bf850e0c0c0118edf01961b8c42986b7026e427c12940cb804637ac1818edf01ba01bc429869917fa032c0df8b750cd61b141c28033048e079c6db824915f20b445b441cfa4e20c720dfc0cb004637ac1818edf01ba01bc0458f3f070a23ac2ba81bf27620c720dfc0231bd60c0c76f80dd00de3cfc71f86c5011623ac0658853025e219438740cb8d322ff434e80231bd60c0c76f80dd00de214c0458271040e3cfc93890af11d635a487a831c8047022c29083030c9e1adc06581bf006200bc00e88eb215e15ac36f8022837f032c181864f0d6e06fc002856a837f022c32792e901963b2c2908459037e06e4181864f0d6e073c863855f0c52009479f90da8197214c065852101160c0c35b827b0e1e387447484f3127a2f640178023820a008a13dc0cb13a638fc1a140cb84f6032c3fd43438a420d0c4e588c12359274e429861b273e43bc87549cb90a63cfc87548c1884218a2429c8c110a606dc5eb485390a60c0c6f58b6d1dbd214e29088531bd60c0c76f80dd01161484327915b1efe447409b8a3690a7193c35b8852918301cc05092d70ff5214e002833c8ff709ec2ba83870921035e5c387fb01ae0c3c5fb47fb81ae2fdc812899e8c3b19148cf41438a4e048c0a144038d62448a06bcb8701ae2b2415690251395035e594829b1f3e2f0c59482ff0cca035c052812f036e18746608edf18c2123c23d87fa81af44ec6658e4d08061aa406b8cc110a60fe48b4440381ae44ec7cf8bc316520bfc4e982f105e6319c1238133196a120c630840311821c3442944838ca2120c8aa90ae918344ec7cf8bc318ce32d459482ff05e6046c06b89d3080613fc42985230382230481140d79f3e2f0c61880d7025e18746608f8508fa199c3fdcb291f3e2f0c89d812f21f21cdc30e8cc126561aa4525903d21420b1c7b581a1225243342938cb481af332c61891851652214c0e080d70ff637aa429d13b1f3e2f0c6608f3b196a319c09b86a92059035e6188c6108f23e7c5e186df16520bfc386851f1926331c06b8d7f10a5461689d8f9f17862ca44e983f901fe332c65a840318c209ec23981f91982184c31c852728f544ee1828ccb149618e489d51699f3e2f0c59489d30e0632d49ca8c61228f120c13d513b970e1acc8c550258c72332a7cfcb870d66332c31c8f9e84c3191413044b38fea12ca130cacb03fa09827cfc3131496462a594cb29199618fc2508b869b031acc3c84c89834e22824e5c15119111fee66580ed0e1a147c3fd8d81198d1fee5c3857d04021fec5c3461d970e070428f830102e603b40ba80c500ea272c386861d165202443228f9f198e081413082c09f3f0014838461d8382147c18081750e1a09b4139861d1b03001485c461d998e3e7c30e8005040236048514f198c7251ea788c0bd19e93aa6a3d8a94836b02f40da4e49a612212c75d4d6d8b660e3a438c52910e2508a69dc5090825128e1a6842513ae128c03e4c1d89c612047084c1b898e286260cd1db1c9205e260bc6af22d1301e0348d3a97933c6489d4b978eee473406a8129168313c42994ae7837a02ca551c6451fb125a635c92b890cb09141238bd903f242ba383c6b923090b2616489690e0d0b0e0fe9442852f162430a86b91e220b0c14b91352735130e2618c2a83d307a45a0480583e62ac23bfc5ff043a201456542df86260b7a118c64310e907a660d863903d2306432b86b30bfe4aea10bc21d137507a60f48c1719ae2d020f4c1e915ce19142508b4083d3085c30a8c1d25b2216c3cb81e903e650145a041e9842e185460e92d910ca1efc42d879703d202ac5a08c0719362a8c6b68bc9053619a210bc64f0b1207a481285b716ee07cc5a08eb3183a1ae411e90aa83d307a460d86391682085c32c90dd0cf2307442186b910424e0c60b85892495085e0f4914717922d0410b828f055a306c31c865921ba3aa433c8c1d060a0c4c4218845172e20843cb877f1f024e0c56582310d4e305c57381f316bd07a68a38bc918362d042fa86110c12307460b86b90b1217ac1568217051e3aa41828313172e3e040f4875e9d533aa41645147983618e45a086b328991c4e0fe825b84b61c4c57e4d358d1634d2819c3c10d293fee8a383d31ff53cfe104820700651a5683380608bc340cc25c8f3e8baf0a5c11285e10bae1a528dbc06b08ce48028dac6091325427628b909ca3631bc437682a124e20e4c13b4b5f8c2a4092580cb0103fa2d7a8d5c013049d1166036807308b146a61d78fa683c3004c0f047498c821d2249dc495099224ea632c0f518c9467e0fe8780a33b193496851998e1a41c24f0c9e1226941c635b9070a32b282c11b8a34a12317541d84fb388be107c20c400fa3be1c6c25f846d001e089a48fc03d00c2412405e8fb283cb247c0f2436d886a0db251ec30f14793f368488fcca3270a84066878aa2ef05e48bb81769a0f341c058926ca1eb0a2c7cd50718c9a43d2238c47108de41c28c7d26b20dd40b628d902c970b2e145055189a02611b480d51878cb62d6a8c2c6150da945fe2628c0f10d145ee30d86d48043008413b4a378c9e28da88ec64f0b1a081c2de4c2fa23a30bc267867122b145e636e8519103145de0c88d06a2bb148c8ae40778d7e21843938076a2eb148c80651738c8a17fc32d92baa2db) (q (ReplayFast.packedGroup 6 0x36c0a5899d202111d60709019097211d480b475b87be4072312d09b13a627aa0fbc0c10fd248947208ceb1cbe071e9048fd68297038480c901703ee406c29f8463038e3ebc8248b390e66051c3d9814b0831071e0fb901b01c2406480b81c71e7212e423ac53f14ed071e03f8193038d07de03f81f71f5e065c80b81c792da071a0fbc91f02fe405c07090190a8a030448083b500fe00f482481f70e621ccc192877b0f66309c0a3814b08321194049901e800f40741cd91ff244a39040308e5f000e22543ad85c3051a49ba070d0170c4a0384081414b80fe107421389c51cbd038607090111f5e24041da81471abe397c0af8f8300ce05f423a40e19f5e03840a585ab1e71052e48083dd202611841f580c1076a05fc5c784bf2036052c3988e4100c2397c0008895013e09e4937414b8a6613c40bf81470eca3dbc7f08f8281c324041ee901308c20fac0298faf01820ed403f81012136033c07080db1f063c7479c8067171e12fc80d853309e2272c3b281290296397c6d3843f1b55272e398809f04f2390472f89b5a4de2252312d01712020ed403f89b52022014c1ee90131396189408091272036033c79c84bf1866089a4e5d017017e051c0b281591cbe3e0c01b8e410e561cb4202921300fa488420e9015133a16ac0678f39030a3d5c09449b5820625b60a381651abe397a23ac0c100fe00f482489b50e561cc4192877b036211d43eb8279054d24fe15690c525c5240627384c120311ce684d8f8282e311242198e5f0e72405206fc0e101be0d5c6c48d8b02e1010639d80bd00ce107403f8fd7005201044808e5f203e11248ec82a31d3209e404f4865a0921ccc3d98fb310c9247e94f8f3890cb1cfc80a47fba092107c1a690d30e591cf603f848e89bb425426e473987861982387c1111f05199e1e184bb0cc3042c72045d19b12362c19e804f08a245f2251c673203d0d963368f3882e317441d7413f82e23ce2074c46508c6407c5d2901a81cb036c4ce9011006e0ed445f873f226a47cc80a886d1f06051c251407f927e01fc80d80c91f5e033480b8543146d02d6213873d168d01fe3fd80cd202e1ce403f9011123e1cb490980b5168e24fa05ac3651cbe1ce47d780e91f06052476a80b501be039433040e980fe40443fd80cd0e72247c39587c101ca02d480b80a501d204fc7b1870e86cb01fc80887fb019a1ce448f872b0f8203947d780b5202e02940a583651f064054074813f09e234aa072c14700fe404406690171abe24fa03fc7391f5e033480b80a501ca3ce40bf807f2032151433387310e661dec3d98fb910ca405449f8365829e0d92432c0cd202e117c4b6485397163e0a03fc7391f5e36a480980c500fd039605a80a501ca044a39cc0a1014e2ada387c4f11a564052333c7fb139507de2a281f7047d02d649f80a115f2029c05a8ab71f5d04ae22f9014816b00dc095901915f21fec06690170a8a08fc39687310e66484c3bd87b309b63e0c3879011016a10742118666816b1fec0669017016a0294747807d08fe3b5422f88528e1f04ac80c80370ff608fc39987b30e5a484c06690170a8a2be40528427168e3ecc747886486cb1c3c76a412b818a0d948098af900fe13e47d7407f9cbe00dc066901708c213143fd80b515921ce43b187790fb61fa4720872b00fe4044095847f09b610742118b299f06199e7ad901482570194066901708c202d46c3853d222613c43338423085240542848f83029605f40d7812b0fae0c248864667816a0294747807d0eaa219203fce410e5a1f14395871b006e109c03f8b951d1e40fc3228fb48bbf199c80f4365927e362c6c48b29203a36a4066901716da19cc80f91192022033480b842715f21fec05a8d891b16177c1b2901508be11fc29e89b296db2b243f44b2987ca44dc1d84af9819a405c80d8af90a8603247d74af9a036031457c8e5e960f4a6c79c4af9819a405c51bc4630ff602d456487e908fe10742118427146e4052564c7fb149748947204a37a79240424e9c14b1f05272e0628e411cbd25b63fd80cd202e02d423f8423127f031472f493d9b524062475d1f31f051fee0669017076a1fec80c88c1878e0efc80888afa4d6404a432ced510a71c3c80a47fb8ff6214c6d4901090a703341e490168ff703348a746c58d8a4722390c5b31a3d0f5e1e683d70786404480e890120251c6665090128e1f051c0a58f8301ba3bd2371c1830302406c4c8900e8d8b05f40bf86299f0608f68f98f3883bf077c11e45eb8d5e24fa2f2c57d011625b423985e48aeb1adc390456b8e16186c5e0455f8cca4232277c2012885116688e8b770c3643c21a1c00d0bd50b4635c84ea83cf0014838864f0d6e1bfc01182531c7e079c2c485b7088a44d42738db284f71ae43694253915e29220f3c02316b6497432b800520e2094c332941703cd094e011800520e249745ad86570cca2d6c0f387190d9613042ff90d083cf34bc2778ebb0c2243420e7c64f16ee008c9c281cf044619948c3895c839f008c081864f270a2ddc1118dd90c263b441148ee2837f08a475840cb9d762d6c583925c80471adc68a80231bd60c0c76f80dd0196499c13840cb81961b8c0118deb06063b7c06e806f01161adc0df8f3f070a23ac2ba931b05de4ec48fe41bf804637ac1818edf01ba01bc42981bf17b2) (ReplayFast.packedGroup 6 0xf7c05f807d0fce1f5c13c89b48083040c070853d028e010c72f816502be3ebc7c1817d008240440259017018206c406ac779244a412204dc4f12295012e02090110086397c0b28faf02be3e0c0be816b01c2051c29e807f1b12362c01e80bd03621de49128061076a0f3480c848d089a3b22020c0431cbe05947d7815f1f0605f40b5804b028e03840208ca1202614f46c48d8b017a06c43bc9225120e3f5c67583c32032334476440418086397c0b28faf02be3e0c0be814701c214f480b80c103621de43be92250f6601048a7809a8083010c72f81651f5e057c7c1817d01c214f40a39017018206c43be87b30ef24894020809b99d63f5c154807d883a10fc095847e80830d5c0218e5f02ca3ebc0af8f8302fa038429e8147202e03040d8877b02d6012c03683b501aa0f541e9901d2032155c5e58c2101be3b7c0208032808703840a3853d0086404404d8faf00fa405c06d80e5876a49ac8a740db816e39044b6873120361dec7ef407d80fa3e0c0b0809b1f5e010c80880e11b12362c06d901907ce3b24223838f0b6216d444a40db80de02dc0a3853d1942404c1e18e410e621dec0d88c850302406c462900e80fb026c7d78037016e010c80880e1028e14f426d87790eee48949098e4100fa0ed420e8bd081ab147c2bb8da9229d026e0219011028e03840ac81b903823e0c5838185013615742b4901b20321edc3ab91cd1ede13c427b910f2029026e05b8065202e026c80e80d50146118422f9013202a0f7c39f40d5a02e02dc39a872b2442390480a83b50e7e453a051c185080a1f5c90b827906220b6418c900e8137061401b83d504ae390420e84230e5640542028f571edd010e05b80e1013640640518f3900860dac0a3853d00fe357c80b85691f5e309c3bc8777244a484c7208d9300fa22fc80e841d24a1028e04d901901c2051c29e80db227e406c6af90170ad23ebc0c181b10ef248940728e408137026c79c80a31f06038429e83cd1c821cc43bd84db25363eba051c23d01371314021814701c214f404d84bb0972404c80d80a302b23ebc6138777242601f420e842526324052051c04306d601d40a380e10a7a3e0c0c280d50146107403e87350e7610143bd8129184e13c47d7855d22961152051cf8301aa06140708043028e14f4051807d0e6a1cec202877b0252309c27885c91f5d028e607804300ea051c6c48d87084e109480b90150aba156c8a6873f1f5e3f1c05183b510be3ccc10f8306813703842628c0f0086051c08087cf0e76026c03e9013083a109480a914d09e2052c7c181850c59052e0a3931902b2406c59c8fae8203051c070853d22821dec0888c271f0605647d7409b86960ee4021853d197a334c1d190172036026c237855d203e3ebc6c682551a9d038648083b501c2052c808810102e2051c121841d0872397c02182579c8202dc6ac42438e7a03820b8c10101c201fc0b88439138905c64808e5f01c205c448083b501c201fc247841d109209545d64171876a397c03f848f083a212412a816da4aa095a080c0e1120205b406d817120320fb412185ab0201090e0a59011007a405448083b5028e090c72f8e41016e10946ac424382e2406480a80e112020f84809846707da40740a5901102ca3ebc05e85ff1b3505c60a59011007a24041da81710486397c207823f08ea05947d7440f8486397c03f816d0296404480a834d0e561cc43e0877b081e06840c9819920363ebc7c18c8513ae051c20e89c4881f090c72f816d1aa2052c1218e5f2022051c0b28faf167214e480d424382e240740b6814b1202404480a834d076a04e405b8425028e4db42ce8d571fad05c60b6814b202240541a680e112020ed41f1901308ce05c472f8e41084a198439584b70f82406c20481a11af105c680a890101c20f8c80984670296404403f816d007a01ac1da806d02e2051c0b2815f1f5e3e0c05e823f167205f4395901b0fae06840e3c279016505c6025912702db40540a5901101c224041da807f1e7205b41f683e32032404c25d803d038e19846528e5f0f9e1f444e291410e661074088823f081e3e0c7d784f10322090a0b6cf39202a05c480c816d0b57014444a417181c224041da83e1202616ac3308ca51cbe1f3c44a914102e248222d5c0e112020f848098467203a01ac0a59011076a12fc80d85ab028e0c242108fae861300f400f807f017a05fc7998d930e5610143eb899104f2403c0598309033a485c7c145ab81c224041f09013203a0ed423a872b0e363cac2e091190b8505b679c85ab097212ec80d901302da131443688690e8a0eca0b6c4c5202a052c80880e1028e04e472f816d02be21a47b389510db116ae79c901512020ed40e384750e56477c088873888eb390444a92091cbd071e0a59011007a24041da81470272397c0b2815f1f5e3e0c804823e8297038448083e707b616ac0a5417182be1c3a0a5d01320323ce425d81710e79038680b814b01c240642a28faf08ea108480d414b88ea406c21090171f5e052c808805312020ed448f81c70c4a397a0e3c0c100fe271420e843f202a117c23f87e9244a33ac0e3491fa02e3ebc23a901b02964044070901912020ed40a3896d1cbe057c7c1817d1a32247c5cb8f3892db030401b8e410e5a1cc4909877b00fa488426d841d165111d623a8f39123f)))) (q (q (ReplayFast.packedGroup 6 0x26480b80e5817e039204cc1711cbe01fc21c8099028e318a04cc07f02e2397c21c8c6302e2397c0c3901b087240640ad8faf082a15040208ed506920d641af9011202612b41dc84b70131061e284892682e340640208ed500fe01d401f81711f5e02e40a7819301b6406c0c38f830a1206748878d31202212b40c48f391f7e14f45da41898a1231ec11a8e2b05fa3674822418782e23ebc0c9901b00823b540a780db2032034c0be8191034206ec3a78cef037240443bb910f239a41720b8d01900e6010476a80b703ae404c1e18e4102e23e0c0a689d9030e036c0c4901082e30fe40b8901b0a1244441fc81712036142480c81d720260f0c05b901701b6051c63d912d042a3ce20ebc3f902e2406c0eb891b1f05075e1af80411daa05340eb8418867b1d0c80d421580823b5429e821520360c1e28493cf1ec5085625d80d108c2063400791430fce1ff423f84df0bf626ba0c9c3f902e302dc072416d88721cfc1f1901d0552222a072d019202a010476a803901ca405c1e9853f08c6018439587330e361ecc23f841d02da404466993e3202505b680c80e5202e14fc1e9846300823b5401c80610e661ecc23f841d0e56477c66d8f390e621f7c039807f264613c40a580b304f221ec7c180e302d60e3c878873f1a3a404c05584b709bd05ae80c901707a6010476a803900c21cac8ef8cdb1e72052c407871b0a7e118c0b5901307ea12dc2fa908f074e14bc1a8818f19e505ae0b0875a8297010476a81930332214c7d740e5a03201fc072848f00823b5401c807f1b12362c20e8439086a10cc21b8e5f20220f3412b8147029e05347d78f83067a41aa072d01900823b54072848108664044085c3cd095a2922072c07f01ca1e24694889507b60aa48098e5f02e205ac7c140e58a7a40640208ed5007240441e684ad00c21cac398871b0fbe334c270901306be25fc308901c81bf042c03040db80823b542138455202e010476a803f01b6406406f835901ca095c42f841d04aa052c0b68055042a0e442d983f48297010476a803f202e036c80c80df01ca052c12b416d84aa01d403f816c81cb0efc0eb901281bf036c80c901700823b5401f901508460f4c12b40db88aa405c0208ed5007e036c80a842301ca095a06dc4c508aa405c05d80411daa00fc03a83a32026453c81982570e561cb48ef8405236603ec06d8faf08f6037c80d822706c9037e02080bb00ea0e8c80990330e661ecc230835900e6156406f8bb5081d036e80b80411daa00fc12b842908aa0dac18380db203614f45da942f191a3e0a22ad0171abe4042025c04b09cd109e06880d30c51106603980411daa00fc7208257083a453469d840f89e2061c7c143a387ba1cfa121c56904863eba18cc433022235c47d7430780823b540a7854301b5061e0208ed5029a034c3958405030e04a216dc0411daa3e0c0a680b700fe40446af89d9202e4064125c569091d061e0c3895f201d08d69d489131c550446088901300823b5405e82350e561cc43bd824b028e053c72f89671986142445f901b047b003c11e424b80fe123c121c53d0aaa06c40c1901a846b02f40208ed5007201fc03083b5091904460208ed51f06034c0a4817d007202f408887790eee48948e680610252062445f4111a02602f40208ed500723e0c0be8149098a11cc1fc807f036214f424583b507ce01845c590110e564894870871b23be06ec0888d2d1e7206848c441b980823b540a481b92031080e7478e5e837701fc69880411daa1d8c38f839305160b6a0dcc0411daa05f468c9017017a27648088ca1221e404c27883c3171506460be80411daa034c79c80bd135227643b1901102520626278910e82e314f40b88faf032201cc06c895f203e1c04807417180ca11b40208ed500fe060c05c814f19ea06c413c87791a6247ac0cc8f39097e2cc20b5c0411daa00fc032846d0a7a034c0c4814d02ca40642b48faf0172136c6c68cf50eee095413c91cd02521c7c27882d9046a104c125900a82cb010476a80d308da12dc40884f1221e4044669820319dd04ae25f823c8097012c1ab9135202e02fc0208ed500720ed41ef83dd00c24074395873123be1dec0958161803e01fc3398c23203d04ae80c853d00823b5408b901b0ade336c0c98f38822f010476a81a1032e067479c8faf1f060524613404b8a7a405c0208ed5202204ac08b817b209202fc398877b0096118c80d8559033a3ebc7c181490361012e80b90490e661ecc29e8159202a106420e804b2299045e09590110a7a405c08b85592036118c0afd04902b21ccc80a87b30832052e20e93e2822f04ac808853d202e010476a807f1f5e03040a5904902b21cac398901523be1dec039873f0166138c1f28279203a488c79c8bdb184e05247c1891b2036045c33a860b1199052e80b8faf025640440a5901b08c6060c060853d00823b5403f904902b21cc439990150ef61ecc39f81b10832138c0a3814f083a29cc72f93f31561052e29e814b1d463ce20acd04924b63eca0a5d0171f5e03040208ed52022011c03f817f1f7e05247c192b7016609e448d9015079201ac22f841f223504ae80890170a7a4124432873307ee1ecc7d9901506be37b42ea901f08ca3e6420c4101807a08fa06fc413264a107472f80bb08fd012e0dd9270808710fc80a845f076a) (q (ReplayFast.packedGroup 6 0x3b5401c901b012208fc396921301f2397c0a7807b04aa0a2c6bd40f980da2312048c04b2032406c008901500823b5403f901701b603042a28e5f00da1cbc80f803902b20f4c11f90110e561ccc02787850f6601f40489277055209548058fd703aa067a074d019076a2302025d01b009603e48a7901b01d201fc67840f9a03603a40208ed500fe03e401c80bd00c21cb490981110aaa122c20e8449040504460208ed5203600e405e80610e56101400890150096404c233806b01b6397c0958f3902fe1f5c088819d03463e0c80783110e3d04ae80d80db1cbe012c80980411daa00e405e80610e560684088817d11d504460368011202a119c035807f038e1f5a06dc0411daa053c06d40f980fe03e40748111092103e600890150096404c233834f01d2404408880f902560e94035901701821b142e082790cba177a095c0e9002240540259013069e119c3e591ff0fd203e429e8555202e030420f847e81f30eac008901500fe035480b848b083a2d0420440d587560352074c0f901d203e4088d0110022405429e855502b2405a07cc3b5002240540259013069e119c0208ed500fe0f9c1f59017203a030401c8061003e001c39587630e360e942e1872f201e06044cc900b002a06740d08f831e72052438f8e511e6503a61da8011202a012c809846700d6010476a807f202203a41f6901d017a364c00f872b0dc61f5c13c80b3033a06847c18f3902920c22074d0110022405480b90490e561f0406acb411a55026600f807f0ce63d0480f404b8022405403f8da920220d3404c90170182107c02583b507ca4074067c60926d9026e2f68532809701fc02580998aaa3512008c0411daa00440678faf0136397c0a780db0682026c72f80cf1f5e010476a814f01b6026480880470022044420e88bf04ad026e0678faf0136406c0c180e90872405c04d80d5028e03a421c9017019e3ebc04d901b0a86118c060841d025a07dc23f409b81f2404c0678faf00823b5439f891b076a3e0c04d8b8a81ab033c7d780c1203603542a181b081f3033c7d780e90872405c20e80411daa02648088d87027e3e0c03380d302fa052407c815f025601cc03f82790166068c807827d04ca38ec126415f80823b540678faf027e3e0c0a4817d01a6019c09580e90872405c220841d01324044039807f1b0e3cf40b982fd01f209e405981a3201e0a1413e8141203d03e61db84610696030402387d72402204c3a587c323fe03e41bd8b9103f61d2209fc12b033a142429d412b81d210e480b809920220edc23080cf1f5e030420e80411daa406c06a81830a8606c423f81490fd23e0c8ff812b172903a609f80e9202e033c7d780411daa04b40af9013229a4c64278885282bf03a480b8461013240441a5812d027e148c0678faf0182010476a804707f2361c8248d9b0e561c6c2028b9502be14f45da8f8300ce034c0be814910ce04a438f871121be1274157858322d5057e07490170132404482487310ef6118409f80cf1f5e030403980411daa01fc08b80b304f2057c7c185090231057e033817d02923c4209fc0cf1f5e03a480b80c1013240440208ed52036118c0c1854301aa06c40a48f8307924124395813f047a404a09fd0170132057c80840d581320354808412d813240441da83b70e7e404a074c0cf1f5e00441a08110819f004403f81651cbe033c21c824a819f0264808807300fe405c05f90490e561014067813f20260d7c07480b312222dc40bd819520363e0c807846310f60c4409640e980e6004480b813f20261cfc1f2866d1e7202648089049244a02c480b80bf00fe05b4807818b01d20e4c4cc900a82db407480b8299094504fe1b284610022033c04c901120921cac8ef9225017e01fc113901b0ab22ed44888f8304f2019c0c29200819f010476a80cf01a204fa0b2c09902ca0ed439f88be82cb010404c8ed502ca3e0c0a69011008e095c20e82da82cb019400880411daa365c79c80d103d6406c0c6816518fe09e40b69013231212fc05b8ccc82db0d0400841658022365c79c81eb203606340208ed501a2019404c901100fe405c06d80bb028e059423190130e7e2dc41da83e504f2468c23a4165876e1184072c227097e1d743e88d2c813300440208ed50132397c1d1901301ca405c06d80bb029e05347d78f83229e1a543958d971e72003c0f5901a81cb00441d183e70631026621f93c88023004480d80991f0605c472f901907f201fc0729017087205b41549013078606440a3906502c9064625b80411daa330c5589011095a1374669401180823b5404c8f8301a605c472f901900fe36246c58191087210fc2208443202e4044008808b017e1d340a48faf032e1c5a008c04102e2397c0c8843f202201fc76a80991f06034c20e8439202e064c0468147203233bc00887312091064e0208ed5203212b402383c7009a3f5c824872d0f8a46cc1bf82011e3506467af93c92022010476a80991f06034c0b88e5f203201fc047814719de1d2c20281911f5e046458984f10252061409f419180823b5480c80991f06034c677874f02fa2b7c80b81bb034206420c3c55d091d02660c3901b0132051c18340998132405c80c81711cbe061c80d8509264a40440208ed503263ce40688cef0e961c6c65e891b2025064e0c3901b0313038c89f418787f2) (ReplayFast.packedGroup 6 0x13dc80d819711b1003e23980411daa034400890152026119c0038faf00d6089c80d8197229e00e403085d101461caa003c015001e405c2a180c100224054234818300d6010476a80072402472467a91eb240e051c0a48f8300960244808801500823b541ab803f1e72336c49e403f80fe003c06d8e5f01224044027808d04aa01b407193a91b2a00cc09d82d905da074493c900a800f02448088007007e3ce4021926b0097003c8a79225001e405c060804116223b52021c00f01b6397c0489011009e01b400a90170a8603040c185230022010476a807f0ef206c40a38149011a113c7c1826504da038c9d484d9265a143201fc279001e005480b85430182060c03f8e2900823b5406880912022001c00a8227115d001e00a800f202e150c0089015000e05648084007800e404c1da800f01b6397c00a90170a86060c008901500d6010476a807f0096010c01f4007876a003c06d8e5f002a405c2a180c10306004480a807f069e02448088007203212dc84787cf23fe1dec3f4807d1a3102460089015002a003c80b854302b1001e1da800f01b6397c00a90170a8603040c1807f07d6001c3bc87e900fa06c201fc1471b4d003e00a8183002240540208ed5007e4044023800f012e02441da83e101b2404a048c00f007e404400a8011202a010476a80911cbe02e42128e8f0bc61cd2048c03f0122404c45f80de81230244069809681bf003c0208ed5007e404402380150306004480a80d9817a46dc912806081a7004403f8d891b1644d41b0801d005e027c246844b1dba1bc40b1813d1bee023204fc44d0f16476a048c0910022405401f9011069a00540208ed51f0613dc6468767082e275c1b78b8a8123010476a803f2022011c00a8011202a027c7c180d3029213dc04880fa813f02f404f80d91e72025c2b0853d001e010476a803f2022011c0089015002a11a40c1852300d63c449008147244a4ea4030850d117e129489a40d9812e027c2b085670a7a003c0208ed5007e40440238011202a0054234818300d601fc6c480d11f7e044466681471cbe12fc8099135005e00741b0813d011e3554046409f80fe124204bd01900224054035803f202200542348183001e0402048cd131919003e04f809704f2010476a803f2022011c0089015002a11a404880e9076a0184395810b2026366c25b800f20323ce41f680df203a007c06c85c282170ed40208ed500fe0f841f19019203a336c00f8f3901be02ca074c03f202236246c580e9079e22fc80e83b10baa176480f8be7050a09fc8078b19201503a601f810b012e010476a9011008e0184398877b09ce090c0a3825281bf004480a81991a86052a04fc09700823b5401f9011008e004480a809f1e7203a408b9013117e037a08bc27900fe44d41d881e900560f3c6b1901d201e1754142901e821740440208ed502164062074c0411daa00fc80880470022405400a8469076a018439587310e361f7c696901307c240642a09204813f010476a8bdb0123450439891eb0ef2025c13c80411daa00fc8088047002a060c03f8061076a124429e8e7a807f00540c180411daa00fc0488f39013e2f6c8f58779022e09e404b80e8822f00540488f39013e010476a80d100224054234818300d602f4666409f897e1c62048c091076a00fc0089015002a11a40c1806b1b1202f404f8f8300de066408b901d02be4064650813f202613c41a793a91c5604b478891b70a7a14948ff83a90b8218843668e1d0911057e0089015002a11a40c1806b00fe15040e38f10827f3284809809f1f0604fc0089015012202f41da803f002a11a40c1806b1e22472429e83ab0eaa1074244413f833204b6037807f038d045e1e28718813f02f40208ed5007e004480a801508d2060c03584f7191a1d94202809f0eea09e4074ce77035d02460488f8300de03a40cc8011202a00540208ed500fe00e405e80610e56071c2f140e9802a010476a8f39007202f4030872b001e1c62048c015002240540208ed509ee2e2a025c039047e489c7dc403f80823b540a3814f1986397a00ac011202a0054233845f2026405c01f8ca1202100fe80d804b0022405400a84672026117c80b846b203e00fc80c80411daa00e411f872d0f8a12b41a68379084a0fec72f8b8b00da3e0c0ce80d8807f40641da926b20220f2c0484015807e407c025901907ae0052048d0912039005601f901f0122403c0c0804b2032406c008901500d6010476a807f007202f411f813f0e5a1cc413e92130ef600540748117033a397c2a28f8304ca405c0a489d915f64042095c7c70ea503a60c080411daa053c06d8be1035e09541928d4e807f024480781810022405403580411daa0a140748e5f007e02e409f812b2022012c80c83b5078622ba074c12b2022012c80d807f1b12362c0af83b501d2405c57d8cc3089204b20afc091201e0a140c08011202a01ac0208ed5007202f409fd1a3047d04b6181878b222e122a03ec14700fa369a095c091201e0a140c0804b2032004480a806b02010446212889c82030f3405e91a30201024602590192036004480a80411daa01fc0d18961201602448088047095a0d341e680bd02021cb491287c506f2109472f806d0e5e407c603817d02fe3e0c0c48f3881f3034c7c140918122012c80c80f907861c6207cc0bd0082))) (q (ReplayFast.packedGroup 6 0x3c4c1e48f00827f1904304820127e2169a094ceeb0da23c3a08bc3710c1a080489e40bb8f2e43fa05ac0bb0169044632c8870821f080454b410b990e27ba080ca8b14f237f452f40cb89ca19da03bc10f0216286c4258a211426040450883750c86182403b8793143a196c065410f941e04a4085c10b022231bc0878a20822304440808a110c8604fc30d811700ed044603b814b02223ae40a489f5021e1e4c50e865b1d49043e088810e8293193c0ac8a0f0c2605220acca130d6e052c38582ff0c9e3f5450b8497020228443c98ad9143a072c50f41498296040402a81491439052e0808a110c8604fe9278a20825b38246b2847322b9042e09f812d0216043e08781498202284450784790c863ae470b413f825a042c30d80770f26138c50e865b21a2087409ecde3208104b608581118c26283c2ff80770f262872085ca210c220b4c510410182162884265810105a5042e03b8111141e042c094ca1b14260ddc2cf410b942601dc0888a0f06ee28540858a1d0cb60e8409483b1025a1b4433290bc825b283c50a83b1143a0e8432d866520e904a650a8111141e042c50e83a10bfa196c32686910cca430a088c51d0f26120462484e3143a148c4238a1b0c9a0e1c52140779426285460d8e6f143204a450d8077141e11f43d189791442043e0858a1c80ef04a450d810f0222186c20e8077144104a67378a131432212c2d28a21141e043c30c88471439043e0888a13142a306c7378eb91432043c667887d26de287a087c41d076a12544498a1b2042192c50e85790cb62bfc50f8f7d0a9621f431c88c3021e1fbc427834d139a0acc02383d08223284c50a8c1b1432284423d8110822f0b3c41c405b86ea15ec2fb8c0b00b620842e6410b941e28540858a111d72284c32191d115e104465fa88708217185471f864d052e389a079c61504f503be28e8d5481972eec4dc937c80ef2844326810120420e1c50e810b019601dc50f40cb942204048108a1d02161afc42d88350fde0ed42ca86bd0d5a224c28c8521142e284c4ed8497259a3d4c07980ef1c32213c50f80cb1a96101c0ed83d0821713141c390210c9a51d428e84811485040630785fb0c0a283c50e9021143503ee28f8eb90a2e147407a89e313ce27a407d851d0a3e1bf437386f90d6a13142718ec904a60dbc57887f30faa0404984835b0c2611e456b907f1fa242b45ad86cb0736162485585d726fd04063068201066d03ee28f87090da61ae42969187046103e61298b5b07423f22074cbbd153503969398c2681c709ac0028c9281bf162c2de40db96c23faa06cc2290bc103562e18d3280873a2c02140d38cb2148432885e4819f125463840c38e3a165c25740c18d6e421205fc2f9048a0c5417a40a38c9a1b7435b80230026428c124409f843a003a04ccecf04523b8204bc0f51581025624b840a8123447c2e7407f8a3a4f0203ec64f00ab39ac713824100aa3412036ce6b00c30f74120404b824648ca024c645094100fe2bf865f007d010e50281fd1435010631c8645163900fe31f823705620b7a01cc6fb0dda363a008cb331f821642007c00f0082406a007c0492022003c01f83db202e004480a80390846397c027841d000e3ebc47c8f83017e010c27b816a8083001c7d780492022003c01f83db202e0f7c80e819702c100e601f83b500823b5401c800f009240441ed9017017e018439987b30022405422f83df203a010c80c80071f5e11fc29f901b032e0262024c043203200fc1da80411daa00e400780071f5e004480a8d891b1612b43fd901707c640741178fd700921cb472084751cbe059c22b82a90d1e3e52024c0411daa010c80c84ad002240541a6800f007e00e41da87fb202e0f8c80e822f1fae001c7d7807f0f8a46cc1bc841d084a397c9f9814702b603e46774043807e0ed40078011202a0f841f283dd202e407480880bf083e0d34067403f800e3ebc0219017007e012419e403f8086405c01f9011000e3ebc03f83cd0eb24062024c043202e003c89a801d000e3ebc03f8d891b1601247208e5f013e115c4379428809307a4008901508d2012401f9011069a1cac3e0852d08110126021901700fe0122021c011202a00fc808904902b21cac396853d0f8203546958527203500fe935800f800e3ebc336800e802b0bb4597400f9e72404c008901500823b5401c800f002a00fc6524015a026001c7d7914f07860f1480c82212039003e021800f1e72404c0038faf097e12ec80d9019002a0ed43a1914e802b001c7d78559032e010476a8039002240548098015202e02fc030872b0f8235e43aa4015a026001c7d78011202a444400a84f108921d5472f8a4b0fb5010e0208ed51e72034400890152026119c0038faf202222fc0728043203612ec0cb90190ab214e200ac0071f5e156439e400f80823b5479c80d1002240548098467000e3ebc03f841d001e405c00a9011117e03940c3901a8087011c696803f8f9e1f448a08733012a2cc200acf39001e405c20e9013002a397c0089015007e199c80c403f800e00fc7d740159e72003c80b80071f5e36246c58014807f0f9c6b840159986013c6688456801f10740089015000e3ebc211841f1cbe404402780c311f2051c0b48f83017e06140208ed501a2404c0038faf00224054007875723d647348db812904f2) (q (ReplayFast.packedGroup 6 0x9042e38b5b181e09345378a8d21ee131c294907b252a420a0c4ca6f151a0624528424d8b8e090453d424b81ea279a0b1c21d02c5090e30d8a788483171c11fc21d1e3e003a101c10326123c520ebc65920d1055e0fe8b0c8287437420641258ac60302091ca93216227b204dc09b0c86384c04d841d08f614f4091929506ba0c4c6e641238136107423d85291bea14f4946409b8136055c092809b02861904657912f02464f2c3388b1e8287305c7094125824a1abc320852910ea196466b8a1e824b026c092817f0a52050c0ab8c83225e12544cb8bf322f22c8c7ec8a1e82af14a431c8659182e21d20a1ccc91d262f744c3409b824a050c81081d70c36199432586a5040608fc57f887d11061ea43f7881b02ae29c432d85190a5214f431c88c301363e1a11fc5190c36192c2bc86a520421994294853d047e508c43e8a990c7240343e6809b87f2026c700423fa042196486486b1132e4dec8bc823d964e384a101c143024a4084294820305c232cc63a86390cb22f3a101c53d0a6604940a190210cca14a432d8aff1c0221f444190e910d61ea43f78723103618e44e0815718ed075e0928143204205fc06b8aff10fa220c3d487ef1036055c810817f01ae2bfc43f882319ca322a0a1c1250626050c70f816788fa071a0a1d23d110a1efc43e814302fe131c2668b2b178e2cfc6048c11289645e43228ae4824b075c0b3812483af14a4732887d1c5a297a0cac4cd16c504960eb8147032a04945e2847d099a04445e94125824a1ae430a853d0e16505a0cac19514c208f452b41d782fe075c101819501ae30f411ec529098e08f443e8e64847b1fbca1f93510c6e35ba101c17f0a5214f46028a4d099a151c40b879716ae2f3461e41d782fe317485486af1c2505fe294817f185d065657f887d0f521fbc441881b14ae055e29484c7092a12c466e8548824b055c0928c0115fe21f43cb8b3d179a2fea092c1570a5211f409284cd0a8e205c3cb8b53179a30e20abcaa5154204962668124827b39e41e68e8481f738fc786404780ee011c66b8a2e808f03ec5168047144a11ec32180770d6604f42628b631451011e0ab802313ee011c51386b12042071c07d8a2d0c8a4aa41014157808e085430a8a27027a13144ee864d270a07cc2c4819521c9011e51880fb145a08f432d813d098a03ec516815711324d5443e887f11021fbc3fc88230e4e17a40eb8a2714521ac44e6849526a2127c023854b1c32213c16285ce83af11f44bc413d944e08540eb8a230e1603ec5168157047e1b4c35c8a311452196c10e84c7027a434211fc23f046228bc07d8a2d042a186c30a81c7146211f42698978847f03ec516823d8a5228a211ac6b9170108c666b807683af28a407d8a2d02ae14a411881d7038e11f478c8a3283af085430d81d7145d08c607d8231145a14a41928157046a0c94150826d24e2341c12a8539219e3f4c74384cd0356217a11ad00724e214e2118c07701f628b40ab821503e608040fe8a2f13ee061c518865b15fe220439382310cf1075e10a8619108e28c207dc215046a1e4c518821d01f6186c51781d7137503ee10a8235047a1e4c51884e3043a1c240ab86b50da61a5c03b82ad0efe1b0c4fb8a2f0c9e43645bb904b144e040c11180fb1dc508f610a82350f2628c411e8a2f0af601dc0ab86410cb6141c6ea423d842a138c384861b059e448211ac2150e1228cc11a823d048208fc27989f6847f196411f4241946618e451381c713ba283416e8a28847f3ae40ab8ea4847b28cc51381c702ae0d545174235846a277403b8a2b1466071c75c8157144e283424b86390cb21e447ec92bf0fe20f1c5bf4235846a28cc0e38eb902ae289c1aa8a2f004627dc32c8ea4846b071c5128eb902ae28cc31e865908f24afa118c6391465089e81583ad1791080e23e867f02af01dc5198639144e28a424a86b10bea08541018a2d0e12055c1b58231098a1b4c35c8a31044e1e42118c6390665055e5198639144e28a424a86b1042a1e440ab81c70f2628c4113c57f04bd055e5148609145e289c10a85fd127628c40ab8a24840728cc3048a2f0c2617fc0e38a312042080a110c4c71ef9085651990dd1469080e03b86b3144a196431e8729145107ee356872483bf07dc28e86b50e1235540e3800511d2190430381df1746228c1e48c9083bf181c0ef41f79d16071c3038595164607dc2d3837313f907de2ca8b23103a36020efca2713ba0dcc07a81d584020b042d184b30f39071e52981c703aa27e20e3c07703be1acc31c81c703d629443f58ce483d701f40c341df80ee0fc452741db90521e7c87f41d7840201da0eac63f03a3128403b41c7a1ba29520ddc3130e0906e641082010d0d06be98483b51151067e32487808333147c85c418d8c3606320cbc6990c9506561b590a700ed049623e916c80431bb4010812483273bdc9714191806e095a0c6c7931839062e5ff81de83130dbc23b41878b122d7a0c2c6df280101c6181807082ff133c33740598bfe01620bec643085505ee322825c82e318e4268416d8c2a161a0b5c4ab10fa16648dd407d8c2a0a5c71f807d231905a617e8b5d10ee51620b3c1ab098505963598d1703fa4dd20b1ce21001d05863329046812b1fbc391809482bf0e0c6cc415b8c822ea20acc6450fb1052e102825a8293) (ReplayFast.packedGroup 6 0x1ad40968e09023e44d400293c7214611345c4411f8e16030c04680fb025a359470486b5224a047c35c86d30bea2c8c2398523000a428c02181c71d520b8404081f7053e3b0c023411f9e3e187c1d88fa71bb104363368ea30ae103ee07080c30c9a147435a8eaa811b1ad41068b3b0c9a001485180e10ec203ec2d9851d0c9a06140c6870b01e60ec478286b523324ecc19d8eb70aee02340e3811f027d03ee070864d0a3a1c2c35a86d30d2e3582061c70b01f6030c08681970419043638580c3046a03ec08680e11e3e0cbc00880432582488c0f38ff31fba0b1c79b41e784ba5014263879b14da27f47908a6e821b193430d91d481870b7406180fb021a13040f385f503d2185459180431d9a168498441e981f6043478f81c71e8e0ec47fd82291791079e38586d30d72071c7a3827c821b038438586b5231a0834079864d000a0ebc6b081c7021a46a4222827c821b3d1c8a240fb85ba37240f48309021a45e438586d30a661ae407d84c105fe080ca19844503ce09f46098f14840703ec8d481c6821b0c2416e8dc903d21b9c8bc82ff0186038438586b5040603cc10485b31e0a0cfc197826d04c604340e385b3228a04fc7c2836d06d2470408f420381860c248bc85f5098214cc5688ebd04050c26184861903d2372437391790d6a038436481e50c363c248fc8211009a0ccc08a82dd01860c62199c3e3206d0c66008853307de11cc56883159d2e0c469848e4b16b50c266e481e90e161b4c07d86b920f211147084307a06a2d6c74b41e98ca245e406182dd0a6607a213fd0970ebd07a638581e901e6475430d84c11e3e2b446cf41e984fe1ae40f49309033e17e45ad41e98d7207a41008f1f12ca026213fc70b0da617d40cf81e90402259478a80990982186478f41e995a23b3a0cfd3091b964972061c2dd01c2030c19f8dea818707a400886b50e1638743598043008e0abc3a887950f3a1fd41838495033e280c5028a09098e030c60f419f808e067c13f430794da27f40a58a7085c33fec7fe8447077a3fda16fc3b30c32215a16ec10303d20b6c0768b2328790b6e38586b51a290b6608192671a2a2cea13fc713152900f67fb80e1249a3cdc0a38325007a3ccc19f8faa84bb2a343bf8a0283d30c0438580050ae90046008870b0d721b4c30c85f503d201dc12e8201055a190415d879b104a169c1b98a6684bb004438586b90da6185453c401184ba004403b89e714b2299c1568c6484bb09fc385825d032f186c0cb86d284bb29ec53c85f904b90b1608a80192181097603b8a7b04ba29e2159c0770402297a14cceaf1d36419c7a84239800600dc11c42858626225a10bcb5b042e4c22046c0c7009a4fcc046844b27a9047e0e388cf1a720f3408f427f80ee09fc971879b105629ec0f4860318ae29f213fc0111f9109ee1898046844f083424481c71302010c7fa83cd200104b60e08b36802300443858227025a08d45b5412d844e004413f827b0bea186c30c8c9d040204b462280d3194509ee008870b04f504b665186430cb23744096847b193109fe008870b04fe1b4c35c8049161d09fe11380110bea186c30c8c9d161e0ab45768ca2844f0044385822704f71b4c35c8a7a844f17d4113827b04fd055e100815684ff0c042908005021109ee328864d00ee27fc53c8b4514f9089e385827f0bea004453d861500ee29e45238a7d04023742008c6b50b8200440f4827b050a187c011864f000a428c22c8223044d0a1638586b50da61a5c474827d091209fe28f81c1212509f66d983ad1851089e244821d038e17041134011802209ee03b877f13fd09ae9e39079262e267485b85b884a750ec727401180ee00442fa861b04ba094c2bf8c9e84a701dc32d870b0d6a225c12e8313175e386c8138c43025a094a12ec21d0af608043c18dd484a7016464b401180ee00443278b5514f1004638586b50da61a5c474830101c224344908533067e17fc53b928d0021090678688a720f1038612080e0849b3c2493341718be239720b2c4c9230104fe89983cd078640a2070c70b2242171c12980e104ba186c09f8c250762171209fc13f0e1644842e3824d01c2097430d86d70d321a740f48171060a0c4c0b28b9c82e3255c606413f8e1644842e380e104ba17d436b86990d3a11f409f826b02e2328a135c30506262ec40b2c2f91f020d1c14380c90546179c335413f88fa1c2c890825304ba186c09f84cd10e20c1432a907b1c1a2c9209fc4cd22c503860708077049a1c2c89085c704d6186c1b5816516420ab409f426b81c2094c03b870b2242171c1d6861f0b6609ac612827b163509ae38591210b8e187c2e383ad01c201dc126826b02ca2ba2135c70b224216cc070836b00ee1acc2e3826b161e09ee0fe8fe507863fa2135c47d099a10ec5b1864516050386070825d80ee171c66b8a9281c31c2c89085c71e3e094c126861b0b66038412e91790a66238404c425d891213045238f0e81c3097429988e101c1097638584f322f22f52070c0e104af08a47f5425380ee09342e3870b22421b5c35a82530c6e190c322864104ae097462c8c4515ea186c17f8c011dae13240c98c4c84bb171c38586d70d1a281a12bcc390d1a2c0a129c077287a093603b86b3049a090438586d70d2e171c35a8b5b181e094c70e88e9164e2a347098a3084a7))))) (q (q (q (ReplayFast.packedGroup 6 0x342468586fe80230b54001c0b90e161ae436980110bba02340018235091203cc1c780328023023400c82a901c21c2c05c82350d721b4c2fa808d002203cc027833f0e1602e411a808d0006122401b84c11f163f6c0e34019803200dc00880e100061c2c05c82350982023419f803b00f247cc08a8ea302de38cc0178d9f0a2a026201dc0e10006004405c832f067e1c2c11a84c1003203cc046838f00761ae436985f509120c9411381c7148e013c12a8f651f8a04f40a38fa31a4d006638580b9011a000c11a848901e60e3c07084c1065e006408a803c8033038400180b9067e02343858235091203cc1c784c10d6a0064860917d121a14cc6cf8b6712ca304c100882c806f038438580b901e608d4926808d000612241c784c1006e0cbc01ec1c71df23d94163902a806f1c2c05c80f3049a08d400184c1020600140468489071e1ae436986b5006e174c196882f149e00f40828acd00360a6c8ee40c78bfe182454940b98e16004404680030172031c30d84c10912071c52380d90312298206cc21d074240e401b90b2818f01dc06c8b5501b200440468003017217d40638a5f14da11ec263916c81b32a4c0468003017217d430f83b5040229bc53090f706ea191c4e7900510bd031e03b8a8d02b62a2c0ed89d08173031c05c40cb8a5229aa063c003011a4a3470840b980060234244827d038d02662948ab8806f337c35c85dd0da5000e00180370a3e1c2c0e0808d212500de001808d00221c2c01b86b901e61b4c2fa804f871e040c03b81c71caa013c04c84c91dfa33e46e9409994ae045c536404f80ee4c2410087c9022e295a01bc0030762000c0468011006e2d6c03b81c714c229bc156836f09924b2a01bc0e10206000c0468011006e11cc02781c701320e84301836b21e20f64111821d13ca3b64731814f067e3ec204cc003011a071c10e813f1db60892027c08d018e330c047801b0446071c10e813e806f000c0468037006603146d3403781c2040c001808d0e1600dc8a990f10446071c13e8bc91ada233c19f90931c6602e42b74037800600ce19681c680070384027851f0206145c3738793011a004435a8325006603ec0018553028a38442fa86c90c3609fc01b8d3707de0ff404c80b9833a3dea04cce330246278c4f7805b13c900de03b81451d46040c1da8ded0766338400e853b011e067c0ce88bb056608e2001c0fb0066013c28f86f90f2603842b78487065e040c0468f1f2232000c9288197230e3b1c380809880071c2c88c8f1f020602340088003032e047c8ea83f3230e02e41fe811480073c7c2398103076a17d430d800326122d6c8c38641019636ba001c08d00220c947638099031e02e48f99223058a38cc96080030532095401b8d27037d02e68f380d9097e12dc74a403381c2013c28f85170f26023405c856500660fdc1fa824107060eca019c1f302061b9c1da86b50d92186c0f28f0d041a3c2494e88a700660954209804d042e000c45d884881731c2c0708011011a013c08680b9021504363c985531c22186c78688a705be0fba085c517115a0aa40f9851f02061bf437386f90f261ad42b784730bce44640858f0d1e1209041d981151f9e17d436483150b2601dc92482ab033e0afc3cd87270cb219f2085c56f0f263c140f9861b0da61a7434c82f109f6042c086411f820640d45ad90431dc1042e0818077008e1d443ca8803021640d45308a6f153214c4542410b822a47cc924811f1552042a08fcf31096e38f2086c103060e01dc0238e9d249102e619780e0809f00140c6804f041a09bc9ea404f831a059405c870b01f615c42bb800501c21e4c1da853d0d6a013c2fa8345021a0ce41978d6104a618dc096811f17ae06747b68102823f038419c808d064a040c0a38175183234ec01a81b50086051c723803d1f4a04e47d4410d81c20634002808d0d6a35841398652809f06340b280b901f61e4c83c870b0ae2148c2bb8473002204340468397262e013c5c48e55023e44640c08196831b001430d816501c21e4c35a9079031a16d46b0418d811a1c2c07d8577090e0014060861b02ca1e4c83c92990da61a648ea86370cca065c0c6826b020506365c4818c832f3c7c4ae418d80ee461c20190c882cb02e40b2861b07060fca0b2c70b01f615dc070801d0f2600c411180b90ae2148c2398011000a043435a8f0d1ac218dc6688165068a4f1c88c8b8912ba047c0c0d187045e479a0b2c01d0e1603ec2bb80e101721e4c78686b5000a3584668863707e617d49e3812d8e1615c4291857708e604345c4811f8022047c18891e6823f01dc1008ea881731c2c07d8577090e00140708793076a14f404686b5064a24b466f9251005e0074082811f1e1a21cc1978d61223233444ae8b89230e000c76380b9030206cc3bc92250d29047e38580fb0aee32844968005018246342dd40fb867e0382061c8d303fe4c22046c077018614746e4870b0022030c28e810d011a03ec08f812d0f262cdc24081c3008605946f683b3003a0e046f9416582060fd48f385f5033d04b60618165023e03ec046870b0022147408681030086479c0e39309055a184c09641658022047c07d870b0d6a0ec489a86b9000a35d436982ab0bea071c02182bb0f3a1fd4096930902ca29b2096c2bb0f3620940e381f7183e2bcc538411f8186) (ReplayFast.packedGroup 6 0x18e431790a510d60c14358813b17fa2622027c04f0a4600f428c800505f619449e0801500d601a40318c4122bd013e01e8519002a001417d865127821434027806391ca26fc0d581530ee21ef4195404f8822146403580690c72457c9348659106a2004182884302761944044804f08ba0e3460b886a809f11cc33d403d93aa01ac03486391e521acc49540258c723d7200ac03d0dd2005401289090c8a37744c7403d802a00940918908804b0054033806500d2013c01e813713aa009471a800d0cb23912012c015009e01e401e89d51e4a20c4440895b010a2614012403d802a26c401e80f31011013e00a894501c21eb4418806312fa008c0274063802a038490d898f00a71ac4785403d802a019c03580b8802b01e404c801480430c3c033806b22121e9c5cc4015802a004c010801500d60194034831b007a0c3c8268e73050e4a2201ec067125e254c91987b1110a3a444a6402180ce0084291803d125e48cc93a8e64807b00540108523007a018c08b403d80ce01a404e402180d200f40298021125e0c6c187904e80430054029806901ba019c575802080c70c2c03140dd80ce01a4479809d95d623c2029c01500a623fc29488fa80a7014c51685291269014e029806380ce01a417187ad0dd201940bd405d8c6a1a043704053802a056c2948052807b00f400a86b500ca48dc3a08141279a46ac08f80b1026a142c0f686b9022637b4471805d0272018c3808e610b9639c2031ce751cfe38bc25f8b8c80bb00548d5825103de029c0f0806b00d23d8404e85bd025a42940c0403d802a2d4400a806700ca01a471b8f931ab63e3c02e80631f2214fc01e405d802a1ad40298e3700ba019c03485431eea231c13a406380ce01a43678f8c80a7019c0328069007b254c51688ff0216469a010cb0b12150056086814f002a04f408680211c6e00f4938831d005e03749368deb082500f6058912a8043005409e829300a6381408f8021021a019c0328e43007a3912029c015027a4ec2010c13d0a65005609e810d0232005429a8020802b0c0c00a8521025e382c0bb4021821a019c0328069004238d47218245001a3914190803d8e0238e2010cd77186a04cc086813d023200540118521061a00840538d2104e23474108838900790086099810d02320c0c35a8e1d061a018c79e90af22c2014c010406380c604cc2418f46802b0c34031806b00ca01a49748e691726091c122812f002a19a48a38e731d0644540c44119827a0464086806500d62e4c0348e6905da39cc097813d00ca01ac0348e69001a14dc74181898e023a020a7c13d00d601942998ad11d0104f6086813d00c6146c181813702ea108428d8303026e05d428786a912be4caa09ec13d0046305c09e8023029e06060338069138e25040f88a1e829f01ac0348de8827b146c086830300ce019403481890302053c71a8b7d1c7204f40cf414f8312053c0c0c06700d225dc5168a6b0c86469c3588cfa82cb0c0c13b926722ed056e4a6830b126905164978f5512150436086808b028a268c0b2852d13290516035815b12e63cec4bd410d821a022c28d8145031a146c042808b00ce01ac03481810312063c0d98fa11f1e3e741488219063d06ce033806908f624c48d387b1110a30ac4b8418f8116063c23d819f861624c20c7c06700d209947c7418d9ab64a3c5a7418980ce01a44a4892f0c862b744854181804a148c0c08949011a25620c0c06b00d2060409f897a8303373c9a287e082cb019c4bb89bf09fe268a086c08b028a04340a7815b80d60194701808d0fc2200c796414f821a04dc09e414580d601a44a989bf027f457c4188881116504f6033806b00ca01a470187e1243602344a091a712b10436033806b00d225244bd915f1e7620f44b987b1026e469c498409981320014181810c8273399c74485cb1cf9047e9d8912a81331c24035806500d2026402e923719ce36948e791af1e4e408a04cc09911da047c487412d80d601940348903138e05ec8cb915e81330264086412380ca01a40bd4117a69e24ba04cc2fd022e0bf404c4117822e23b408fc6b100ca01a40bd86450d41045e0328069111a22647aa810b8f5a1ba40bd409980ce01a447b8b0b126501e604c80791156000c262810b11120c04002810d918e2482085c10b0eda459c3f8807701ea40c2085c06700ca03ee6f7807680f303ec03c88e681f7275407d830500d601a493440fb9256026428f806901f6251436f810b018227243048201103e2752085c0fb128a02640e0870d00ce01ac0328069121207f412c87470f1a1a2415588031f02319c14389b11af60d4c28140fb9eaa1eb4079c83100d201ac8af89d4817336fc4c74099813222e405c88cc81c33d5449540b9916a02e445540d989ce000a05cc07700d6019c6df880d0f6220243f18003098a43f438586b500ca03d47aa88991112387470188a48133026445c870b0d6a02e4463890d111102e603b88ab00ce019407a8def0eda1fc44e688b0813301ac034892b13aa02644a28f551be21eb204cc9d500f2239c18089c3002604dc033806b00ca01a432c808d24d225f4182808b05ea0034722408d80d601940348e032292457a03cc92b131e019c0328ff10c722752027c9c9238a275201ec4911e7900ee1608ebe806f30d400940339d262e6c01192ec8033)) (q (ReplayFast.packedGroup 6 0x31ca00ac30101620c5c097817302ea348c93f90f88017009402e8a9b009e004c8ca8047141618fc03b8015148a0c0402983f914e62a44359815915ba1fd4405811b001614840338a8909ee01a40d3886909f901a603b804f15360174505863f0026011c8ca8a9115ba014c35983f9002a2914180811b001614840338a8909ee056440d88690a91019e289851110d2129c62f400b80ee013c02e8a0b1522014c3598a6501d2146c589800b10d2322202ec05d1cb6013c54880770d661ca453f4065a896210c33d405d953618ec31e8a9700462992029c05d0466014c5398a9b00ee1acc31c806523d227ca032c077153608cc0338a9700460192033cdc723ca4e0a032ca9b0c7208cc0278a9114ca248c03280d71cb618cc033883b0c12184c3f28a9714aa20cc3278d6e80cf18e431993bb0bd101962bf86570bfe368202ec07700ba043c0278a91002a2914029805d03e62a6c31c82ff14e6193c13b807500ca008c5328e030fc63772032ca7300ee27cc75d81511fe24acc155811b05ee085202ec05314e62a6c03b805d00ca27cc31c8f8880cb2a6c0118a650c7a005452282ff009e2a4403b8781042a248c72d8e071e760c140568a8880bb2a6c54b86091cb6106a029ca0b00ee07f403b8053008e2a6c12d8a0a80a72a6c505863f00ee013c35980131d764daa027c03d004b27cc03b8a7321c6009201ec04f14ca0054522870d0a3e0704029803d09e62c4c505800b80ee00545228301153618f453989150016046c09b87b105ca011a01ec053009e299401e8a9b002a291403b8a8901d229cc02e806501ae185c76081c714160dbc23c81fd1a8e3fd2032c4970382147c1808d4b039620dc41d85230fe2202c6b284c517c501765448a73009e03a400a8a450382147c1808a65153601746538523234214c202ec36b038e454c0be8915056a1f82029c05301da2a5c00a8a450382147c0278a65153629cc1ba805d00ea3db408d806515122dfc8b7921880cb005452281c10a3e017403a8f6d152e013c5328a7306ea014c0768a9b0afa01dc3598137008e0abc0678a7e80bb014c02793c7262e2a5c5328a7306ea03b401e807700ba2c4c6c182011cb101765328a9b0c7a2a24074866316fd014e54d8a970afa0054522804f14ca2e2403a805314e60dd4023804f14ca29cc03b82af002a29140e0851f153618f43868a7f092a320444890cb0fc211cc2184053802a2914180851f038205cc08d8b8900ea013c5328a9b0a9a2a240748a730c7a0dd448c9218809f00545228a9b00ee01740318a0b009e2a5c0738052809f2a6c00a8a45007a01740318a0b0c7e0c0438686b70aea1934863869f151216f4539836b224a013ca17406383820c0428e870d0ca21a4c045829d1bd60a6c7b981311efd017628e803d002a291438680771d76018c10a86df05f2466454b80651aaa040c02e40659536018c10a86df002a291417c9199152e18ec03b89f3170a3e2453940639d76018c5058a9b0c7e4acc03b40639d7614743288103002a291401e8077000a030486c8a9700bb080468040538296011a027c4c51c1100f601e9167004900f667e8076804b01dc54d86391b01008632281d0802b2fc454d400b8d621b82004c6fb08a23f1c7f081788003000496c885b0016000442589c70012216c0058a1f10b600843b5806700ca190c00a8f3511c9008642e90fb00010056011897a801718e470a80008013019c000884b10b61c8c3d4876b00d601940048903001602ac47688f71eaa37bc6df88f111a2028c47e400b90b61e5c0f9940511d90026322885b0f1e37e2000c00900f2242c00088f300ca0982004c00900022232004c03d001207cc0fe81ff00d6249448e8e2711c622f450f400980ca01a412c86e90f76176a000c00b000200540048a6b1346019c03580651b7e20343b980fa80030024033806b00d2008441d880b009e0004012800900d601a485289a68003002400a803d0e12008441d880b009e1f9441e87b10ee620c4002807900ce01a4029894f234e000449b897305f641c2029c009004220ec405804f1002019c03585010d0618e44354021801201ac034802122be013e033806b135a3da44cd402180d601a4401802122be17ac4e34021901a1ec4401803d0e12001403c806700d23c944ac91a712820bec838897b00a6263200ac01500d601a401088091062457c47240218012005446f806700d63da446e400b8012005403c800b11ae008446f400b8012019c035800b02a61da44019109122e260c07a87988017002403c806700d60194485894f221220343b98def12950026005804f00d601a48af883d0f62002403c8144809f01e4005801500ce019403488e5128225648d387af0ee23cd450f400b807a005400282fb009e018c02e8009137e145c46393c0801301ac034813e800318e400580090002019c035806500d210bc6ee8dff073242940aa847906fa04ac07e405d810a18e4046805d11b50216472897b02a636d46e7405d80d601a40a9876f0ee620c402e4063809e0bec03c8959129201e431e803d000a01ac032806922be1964046883b12a61f9438485171bfe10bc649847308f2258c4aa856d0afa45d2027c07900d601a402789590c72457c41883991215013e01e8519002a001417d86512782013c35284a500c601ac034915f1002) (q (ReplayFast.packedGroup 6 0xcc00184c5004a019c0e3851f00ee29a453a82ad15e212543fb879f159628045438efb015a2a0a034c06914b6006401980670e1602140408c7d1505021618081c10e16021c0428d7c810f147c6e440858032147c96083e9000a14ec0438d6119a2300a035ce23038d01a6019800309ce00960198067004a01a42b58003098a138c5408a7514b611ec0888a8680d3000451d402580660094271800300022cd43c98be916aa2a0a012c07700d22a0c53a8a810066000c262870b004a01ac046804680d7006424a8067010250dc52d40699506000459a800117be2f942948001040225bc5f54001800201da022c5fd038d000600082c31401000603382550002296c011806a8003280420e8a8714b601a431e80670066011402380f3000101a6327806a808b0c2c4cf4001861e2a045348d1b061e1acc03381470f2e1f34971800101e20c9c0d681a9055a1ee43da87bd0f4a43a440d919b22ae3bcc6a0946319ee3434141809880034b8c0789405008a07cc31b830f055a00cc08e8cd913560ca429581d30f721e948cd80010932097c2cd85811506389c542403380d2092401940698066212c03480330c221b0442e80850d5a4d343c840858066019c01180ab03e6184403b8807006618443278067010a0064851842d176d021601986110d82216487488610e4e019c01180ab0412081c327808518962e844ba8c4f0c0218e44829191189a0c140448484810b00cc30886c110b243a4430872700ce008c0558209040e193c04289a5195628b4300890515aa32a418281c70113057c5b240858066184436088610e4e11ec60a839f10a24562034c0330c2200cc2168cae80672de4034801901a6019c09d8cb7010a314432786df027a428c656847b006602248c8884121d24dbc64a40898032034c033813b196e196432786df027a428c65685ff0c26035c0e38d99192a022463c413d97da2fc465b413b810a31443218019177232dc5bc8e2501a6193c033808518a2153c5f6865900ca32b428f800521b1034e58b804916f102160428cb101a60e1c0e3861300ce0214658802318f21ac465b86591d4a2c5a069ccb70cb2019c0428cb117b2008c58b864501a615e4353858b0b1a05a463c8bb90d6208dc7bc40d380320214658864d0b6e17d465b865900ce008c58b80d30dbe004c8518bed1cba210487488b281a72ee403380851962008c58b8cb70e262de2042c60900ce034c58b808516f1034e0698cb6826711e40e3406793d23a845348067147601dc0988a7482430dcc0e340ef8c72039a05ac4c501cd01d600c80ee80d7335c541406780d6019c03a8cb119ae2de203ac06700d62de455f8075162e19141738c7880eb019c0358b79157e01d4033806b016a3144321943d16f102d6033806b16f22afc03a80b9195a31e49438c9480eb03d463c406b80ee01ac308812080d702d403a80b90c2236b431c806a82432ac40f98dad0c862dec5a640b58c22280432280671c4a494a03ac84b0c222dcc156807480cf000c03381c7098a01dc53a80b5004a167c54140b594d202d403381c71276125400184c500ee296c05c89e91546280205ac0d900cf000c271807714ea2a04033928714d1018632780031cd601840f540918b020242049ca6b217601da00cc093003202d484c8ca1024102d600c80930e7e1bd437980b50266116a05ac0b500321adc1c78120812700640e386b52132024c6f383c309d637ea090c019038e1ad409084eb1bb60f3c6fd41339136114a05ac0192131024e00c86b70d6a30b200cc019012602d419f8132816b03242004093803204ec09e814701921ad493882d7039a024c6e180b519d242d444f822924c6003a05ac6b505ae17d41da86b7016a36f400580770322217c6a681fd03b102d629e83b507ca0fb41f5855908e236e405a8db0827b1ad419f813c8033006409d813f028e17d41da86b505aa1adc35a8d5d017a002c03b8d7319d608043988d4d14da1dec43c8281281206c209fc6f50dee42d45b7401982061bd437b86eb0d6a1bcc09f82d5003104fe35b86b51c9104f60e0917f09d104ee09e813b0d6a0b5209ec6b5001504ee3088dc082671bd435b86f70dd61ad43798103026504e632c8cc48267392400c40f38a3e03ca098c30f055a125415e87950f3a0b2c3fa84b081e71b7c07940db81b63fba097c70d000a0662096c3010ae904ae0818fe3035e3b12093cc9b1585048e30884d527ea0b4a08fc63104250466322863915b5045e75f8751024d01e603c89b68083010426a8e5282273afc31c81fd1539043e3088b231b5904361368ab080e301c45eb410b8c222b8a07ecd251d7d03ee35e8f1681e70bf49e04085840a0212074c6150d72209a073d1710d12338a070c6392215037689c90bf18d9033e1808005233102e628e80ad800a0302000c0011a21028e0008f10813b0004166409980023332032c64308f60192038d29d00e1023618982b10d5e1254294923d098e05ac709408b97660dc45a5408986d60882042c6490b4101e63688e2280eb31cc55d80f5230501ae6558abd27ea31da034ccb10c12372c65b40679d4227a202ec35f06ce17ca003c007261a3c7c116800e80a73c7c44a400785fe1c2c647930d1e3e01749868f1f1f7a001c10e930d00a5017619a8f4e80a72a6432c855e809f4674055402599ae) (ReplayFast.packedGroup 6 0x2062d7820c80531b442aa8029008633542d681508053400c0938ffe8037030c0868637007a4b5c04082b90036078c01489bd032e01c4864803b00ee010c02381210fd904ee0ce80fd019d00460088c0e807302140628273007104e683e84f71f2d04de093907e826b13ac16886d4825f0e740e3412b877a071a093c3c1038d048e1e181c6823b0f240e3405f80be071a08cc3d5038d045e1e281c6822b0f340e341138776071a087c3cf038d041e1e981c681ff0e840e340fd89e214ea07bc4f1095103c6278831c8003143c00040e18a22000206fc5130001033e09b80008157146c00040a98a2e000204ec6dd000100560db8014812b165445440918d460472034c36b285d017629388ca809f06540e3404b826a0002006c00d1d75002e006800a808319341c280de8077196c09c4025851e088c7108fc28047377c55a400d801a008c01290dd0c9e0104769804a804b0034011802521ba00ec2c4804f0083050c0f98d25143d00ee02581f30c2202a46d640238c2201040118b271b59008e020803b004a003430886ad00460174360885b0e4a2b1c0918cbe808300ec0208025001a1844034802300ba1b0442d81fb143e02446eb8a2c80d301a43008dd715b501a63088d908077010400686110d82216c3568797007501060068611008201a401180ab03e6493c5bd8ebe80d3184401286c110b61e5c03486ad0e4a287c09380918c221b0442c87a121d213549f793f501ee03c4563865b1a4a08741568aff03ea024404e4041804a1844360885b0026184435687cd0082044c05440698c221ab4360885b00d2184401286c110c21c9c4158a6b001a432402e80230bd230e462a8c3a80bb184436088611056199486486110d7a040c16a8ef116b6315c92e403b815607cc08b87cc806f1e5ca024025849200dc01286110d82216c3cb803b1b5a046475f8afd01c24eda01dc037001a184436f82f92332440a01bc0250c221b0442d8797001a092405c80ab03e60e2c6d6803b1d7e03d45534025804a00f41244025864600340678248801b003430886c110b643744258ac51096320c50f87ef10960a9464f400d8492184435e8025001a00f4753848105aa300c7d687dc801b043c42586110d82218c40d885b21ba32ec00680010a4e320c42584d5012a316a006c84b21ba092465d80fd177e00dc1828c67001a1aa46629055225100de42588c9193d003609b80bf18ce03fc01b90f90d521a7400691dd225201742108f07082903f630886c110b243a44258e91193d02a602080fc812b135404a408d8276000203cc50d0001002600181c70df21b940e092d700121f740548079051607e2038c613038d018e1b781c6807b04bc00280710a3e023413780c300c600f2061c4e3000501c6038851f000a09cc046407180c6147c18092d70e1a07040ba888700e100f6558803c814b13240e3408f8a9a0002043c6510a3a023203cc079010e1b4438481410ae6147481183b5011e18541d8408f876a424404740878e1205042b986e7014a26dc04380c3136e0ed489a40c3828a26da052c6c70d961a12043c3b5010e44d2047c10324ae49740d781d6810f1c240a085730a3a1bf437386f9204621b41b18087011e0c1417480a5020e16dc92e9309035e1ffa052c86d003a1b440528e6b1e1a495c09590d5018502961da83b0811f00bc3848141204621b400e802b006215cc28e86fd0df20ed41d88e6b011e3dec05281071f9a01dc18789df17ae054a052c6d10bba0d1c6b5807716d204ac1008bf8811f1be40178115003a1bf405281a5011e0bbc0aa86d1068e49c20aace6b003a00c40a98f0d04ed05061da855102b21a144db86cb07621cfc89a8361278e00c4015801d020e01dc0028141027a05540ad8fcd061e277c0a9875f17ae48fc2c7415b83460bac79141598da20ed40ac8079076244d430a886d24ae3c3403b930904023f8c1e48fe682b31b1c2a883b500f21cfc89a8361000a0504873815585fa1c0c9e38ad302e5054e0a9820b02d9054e1068103020e4c24061860d20060f247fc4149865a0fbc0e34107820e05220a8c4e3038e007489a8078829f01dc27181df2611052e0ef8a048033006416c4145803233fa0a0c01917cd04fe00c836c827b00644f0413b8032243208ec0190fa5043600c90a28217006470e40fb8032355206ec0191b45035e00c88e881a7006441740ad80323b2204cc0191ac1023600c90d8811300649904087803235d2042c0190dfd020600c86aa80cf0804580404b804a02ac02580230c22071c0338b0921ae3782034ce530f99019e00c824901561934843404b804a071c35e80ab0c9a4e041b590dd049202ac3088a1f0d82216c3cb804b155e2b2c58280b9161229ac0bf80dc8097184436088590f42216c3f784d7055a4d4425784b51d66126c24c80f703ea08a404e40338a320002012c0250491002600c90a303820022012c10f004a212c35e93d9185a188c27680fa804b009403181c105fe00cc076810d1b3900ce01286110d82216c3cb806300ee201416040258032184438682ff00ee212c012810b0ca201d476b80010d82216c3cb87a900963a7a012c61110962b1415686c110b621648748ae300321ea438682ff0d5a194403a8ed7153e00048768e6506263ddc31584f48003000451d802500ce0364019406780d2)))) (q (q (ReplayFast.packedGroup 6 0x40c7628d1f005217547788659152900de005930d0bea44c4707800700ee000c262800d006e29ac07a8ac1156619040908acf26a100de0059131000e01dc01b8cd70047008c03b40378016383c0b38077000613142948547006e205a004c0090016000c2b4939e8073001c00681030021002600580031e8e001c081800d1a16002401487150d7204f2004c00b1e8e001c081800d1a16000c2b080091db60e3c0608d7a80133d1c00680070206342c04392c10016001c081800d1a16021c4478433000615547768ca11dd211b46618eb50306158429e81f91b0a09e447a80a2800f002c00481c10006139c00481c1007229dc00580090382001c7078039007600fc2918a6b0e1614b454680ab019e016c0008a8b0d3645ea01fc007007200ec00586430012070470780770d664594546403b801600240e0870b0216297201cc00b1c1e001c38580090382042c01c81bd034e0c0403b86b300061314156803b0a4614a42938a7b0156033c000808b0cb6124c34d83f90daa03ac2fa8057188d00ee0d385491316205418290e926aa00ec879907c807704dc5a080ab019e0bcc35480de800f002c00481c1034e01dc3598003098a001c32a803b1142190c51687cd10fa06ea01dc0070caa00ec00481c1034e297400580770d66000c262870b008e0c4c02e809d231500ee0038009037a054c6a440078016001c01c800903820c04001870b0076186c0028575148e0cd427c8ae08077002c03b80090382069c3598003098a0a040028cd7007e2a2c70793e5007500fe00580770d66000c2628cd71516059c781403b801601dc0238003098a1c2c53d803f00ba0512003c00b261a00141808077000e00ec53d803f0c6e04242908af6807f1acc3e6887d220e011a01dc00b000e00240e080770d6600ec02390d71c26280c01f8a8e8077002c003930d0012070402380770d6608f4546403980120704946800b000600e41f680070012014c0ae930b0d3606dc0e08539000a383c18080770e16042c2b5813f00f203c4107803a80a7002c001803907ce0fb4985869900a61be42db8521060200240e0869d011a0bcc8228e0f000e093c04a8047128617dc03e40958016000c01c80090382148470780770d66131409d40538016000c01c83ed261600240e08e0f06021c2c7ac928d02a615ac22681770b0a047c029408d9a7e002201cc00b0012070406c4009801600e40018009007a139a004c00b00720024046838f06021c2c6a38347234a000c03584e7226a4f1c6ce408d80161c2c1808347001200e48d2808d22a62f446ce8013168502360059131001200e46a381188107012c8304039801600e404183011c1e030c004870b068e0a2c0a3800325820a8c94680c51eda05bc05593c70b0a35e4844883f165a0254007889504520fac72b8d5f1fc500e6005808306021c2c002808d00723db2046c00b0156001c30d80831c1e030c03b808d02de09b401dc665168201cc7f5908b040200ea046c00b018602ac180870b000e186c70783470b0a2cb4007824d168201cc12b40838016020c180870b068e066c9638bd68107002c04180c30025020e005870b06024a841a3400980161c2c180834705160c1403b81530012030c085808d02360a8c04180ed0f56011a046c00b06021c2c1a3828b02a62e0a004c00b0012036203fc00b0e16023202cc65700b100260058301000a002403f415385b6002a020c153001619347138041052d054e0f5800a82a314746e4800a829b049c7744099800a026208bc3ad022d04ee09d8a8d1756298208cc3b100d5045e08b811920e5027604e81458c6e0212077c0ef1975050e00586b90daa1bb43a285891cd60f742f7818b26fd05060078f4d26b212e47a4413b951a14a453d40738a5a01ca09cc4bb14f503de82b8123022a414c1d6905081132da42ee82890ebe35a4313806a8063002c5b4875f1e3e0a2401886b901ee022208cc11920d901ce2938a7680df01bc039413781422442070cb4120f902c6831812b20dd02860588538810b0c0405580848107029c050830101c2020a08bc117026d049608e812720bd00a60148ee6822739b47cb814d1dd50436830812b20d903ae2bf91bf1a9501ce03980de8083463402040e1836e2b9a04ac13920ed022e06780ab01c102060818ec480fb2a4c502803f1529012e04a8c3e80230044777402982563ba2008c0111dce0eb408b8ee88023044c1d88ee8801b004401480c3001900a600880050052012c469807124ba196472e88430f2e2b2c03b404b802200340018125261249740388dcb00ed00a6008925d0022012c469800d00520be403880050cb2397442188451042208c2828c5726122d6c30a807d23321ae46a381dc80970044006802905f201c4001870d00962d6c8c3821d112e0c141a38f1f0da20582025c005010e004400681eb2612497432080710cb215f428380711baa022c77f4029802201c40068029008e0a145ad81eb26124974756807680530044010c02111a5006e8c383b1223203e483a4011800a03b4008870d0382147c5c48573021a113400580c31a8d00460768b89018a03b4008830103822e2428f870d065e001401c401181da00440e0851f060205cc0ce803d25ae1f74151800505120a340868e4d0da21b2c061858f027603f41d880eb0096006c04080710051) (q (ReplayFast.packedGroup 6 0x186c00f82011fce45441088035009a01447368113016e01ec9408d02803f2a4c32d9119210100560108001002a41fc00d82fb05ee1cdc007822b1b8a3f9a00ad07f003e001c353800d1692031a000c00b000e1ae43c986190daa005437780230d52000405086690121008e00586b9000e186436a86ef0f260054006801b26560bdc01186a5051e0d0a011c35d00010086001801b056e003499582f70d160914153401b8006087c7b84007800e41ec00d8021000e41ec08a83ad20c10086005800720f61d144b481150246418483685dd001e347c9b9401b824641b2003c00709cd005603980e0801326741ca800b0d8e16a4069400780161c2400680091dd6001c36b86b9000649c478f9223002735dc7a5400d80060a82004c00b02064f1c3848dbb0332035c98b90610096138c3c983b30291001e005800309c61c246dd82a124e2002400380c901ae0712004c003001603b4273870905420954003851d1bd619440a7801b01c6389a003c00b0e1200140038199071e020a003c00b00ee006c383803e8007008c00980770d6600b452b864300061e44a1e8823004229c4672864f002a29ba001c00b002600b452b8023000a01dc385800303e607f44fe8a712172061c0558aab14dd000e0058013005a295c0038a6b00061314004879d10363cbc0068a668013002c03b8013005a295c3218781008e008c56582c113fa03b4030800914de2aac538402d8046004c03b86b3009227f401681f3280a1e7c370863914e1008e009823114d9003600980cb000f002c0038023007a040c0618033006e0e3c00680030da201c40258f008047002c0618033006e0e3c009800700061b44106802300e2012c7fc4037801600cc061800d002601dc52b8071026600dc4fe81fd02e2196453840378016003400180070da2001417f803d0c9e040c0568f128067002c0618005010e00cc020801300ee27f43bf8a6e8067002c0028087018601dc024814a8047019c03b40138016001c00186d100ee008c00680f50066004c01b864f002a3c7c01c809313c6233c4f7847b0bfe40ec24483e70b6e49742bc80588073004c01b864f0066008c076807f008601141b5843d00710116005864f002a298403b82ad092e000c2628c810afe298a021c00b002600dc327807f004603b400184c50c8601a401cc00b0c9e000c00386d116ee0bfc03b85bf0b6e07cc10486a70b161e040238b5d19aa2d941988266806f00dc01980770046003407a809313c64c241ba86090372210c8824037801600cc03b80231caa003400184c5006e512c40b81008013002c002870b010a1be417f8007019e00240b981770d5209a498e40378016004c01980770046003400184c5040218243c08047006e297419b8009092624a45474037801601dc01182010f02011c304801305fe00cc0768003098a00dc52c852912de298a01bc375066e11ec06780ab1272273a009c033004600340108077006e18740094037940600dc4fd40138026011a01bc07700ca196450440338016008c002870b006e00cc01c812d004100e6005800d00ee1c2c0218781008e042c01f40338016008c03b80f5000a054c40c8033092e00e401fccd7261100e6005807702a60ab4359806124ba233c4f785ff0f0d00de03b86450c7200dc0a989f0806f002c002870b11a604b45914023804600dc00586370006001c03b84c503262bdc0198098806f002c32186390c6e000c0028077098a4f540c9803314c500b6005800700061b4445b81ce8047002c00180b500ed00560058055001601b40014009801602ac037870b019e005405f802d0165001e004800700462d6c04f80091e3d008e0058023006e1254004800700ee000c26284b10fee1e7c78f800f1936233a01bc00b0046001c0818009000629bc01b80c3007203fc774803b9ace1c54773811d1dd500de0038023020629ac2948eed014200245378225013d008e533800700ee092c0058009004629ec003810300ee17fc66b82431ddd008e005800900ee1acc00184c509ce29ec0068045004629e48b980e713fe190c05c8a58804704840ea4009801644c47078007006e0024011803b046200fc0b38fe7001644c47078d1f1e1a44d4086403f801a01dc04b8a6a8077002c0118e0f006e00248988007007600fc7848d1f0ec20474773403f800e020201dc00b261a44c40038003098a3f9c42a81288047002c7078037001244c4003807703fa0804011803b007e059c0278133140a054452f404f801601dc00184c501dd00fe005930d000e000c2628103025100ee03b86b3174e2ab458092430f3e1aec61b815114d6026c6344023801601dc10080372262001c0068023007603d4535809b174d00ee005800700ee0804898800d0046383c3598ac102ce40bc0274037801644c4707800700ee1acc00184c50e160be401b820100760034011803f01ea2b048178d52807f002c00184c514d6059c0888c828077002c03b8037040244c401f8a6d001601dc10091310dbe383c00184c50e160ab4971819325961e7403187f509621254029823b0076314a029c00b00ee080405481571032310a01fc03f102e1e5c9718076807f002c8988e0f02ce4c342fa8003098a151c00580770d66149c8f18637030a00cc72a403780ee335c01b403b806603ea01bc00b006e4c348988e0f000e) (ReplayFast.packedGroup 5 0x15a42aa803f000a012429e8ca1001209ec7a290591dca414c7db805f01a212fc072884c800700fc00d80490002008c0138721005601f413d80028057006c02483ad007e006c024812704f6414a013c01b0092011c09a81168047000400d8049008e049401181350761008e00d8049000204940028021808a04f200cc01b000a01249e38009226a0492004c01b0b0a01240238bd1072a002400c80650446225200dc00d0036007603392228037006c039804f0096023401183b300560074023804d004200cc34e8f0d16d209ec7cd8051015e009a00ec02300960ecc00e802f19c2023400780670a722d640208105242a12b410e8a6e80470234025804f00b20beca1d800f00ea019c02883931f361a7401080470a72008c114803301b609b4013405180ce029c06480cd00020144023909d1f950146020853900a201a2013c067000a0234007804b0726009c7cd86a90d3a008437686ef008e01c429c80dd242a01ec4a34059801e01d4031805901aa05040198523108e016a03acf4518d6414c09c905680e7012c33240518a8a14fc7dd404f8096013c04180010762021404680890c3e011c2d980671a8e01cc03a80f700a2018c0528aee809f0134044404b8086012c01a8021008e3d1c0008107009d02360468067173d023678f804300421bb43788d0e810b0214058408781420a5482c40418082012c01a8f470002013e093918f010d010602090831366028488085391e86068411289a08083148c11f866501120104000804f05162c92020ca7b08e601040198e108083148c2948077008232e405d8b151a3502267a380830001021e083811d20c50216091811520bd020e083811d024e418c1d6906e8007000c044408180060ffa005c0f3001501fe0018fec80fb002c00180e880f7000c0b24079800634f2039c0031aed01c600191b080df000c683406d8006464a034c0031479019e001927080cb1c1c005406380062e32030c00313bd0176001899280b7000c47740598006235202bc0031bc901560018cec802f000c00b405380061a2a028c00312d5013e0018d68809b1b6c005404b8e8a002a024c4e30015011e384800a808b1b1c00540438d72002a020c00317dd00fe001831a807b000c0e44039800628fa01bc003148100d630c800a8067186c005402d8daa002a011c6d90015008636b800a803f1b34005401b800634d200ac0032369004e00182ce800f000c51c40018016001c0008fe70026186430d80770402007a009d07f000208bc7f340018016001c000861920fe08b493d800e8003000c00091f31e0a49c400940018016001c03b801b0002003412a82fb002a))) (q (ReplayFast.packedGroup 4 0x4d3c002c003000a08fc54640058a5208fc53d4001800600040038033007a040c0a180051dde3ad42ff807e8003002c0048003003600f408180051d6a3a3403f805d0bf23bbc1f683e500023ba45c784bd1c6201da002c03d16b6024c10e800f1c4208940028fb700ae021a004c0030036004400f8103001200f477780151d690046021802d006a002e001800789ce006a001c01b008e01240018103000e019409a800b00ee00447628201007229e40988a6c80233c3439091350051002e003804700ca000c004d30900ee13bc0304007803601241d8801b0006001c5ad8009009203e40b19052800f006c001810300123b9402980791d6a01241d88ee91d1a053400080bd00ee155477684bf000e29ec49f812f0435002600d80030206012400280110076006c0018005020601247468ee9029a00042aa8eed097e01dc00382c7127d0016187806100ed000e00d80490006002c002800900da009a004c00b003601242d88055071d00160018017003601240238009000201ac00c873f004215640458005060a0ec409a9091023a2d62002c01b000a012489a83b1005e01f4786895f0061008617e851f008e408c0478173033a03f2004c0030016006c024806c8007051c001800904f600fc002801b00924144095810f20a6008482d40098036) (q (ReplayFast.packedGroup 1 0x10c0058035005a1bc4377800d000e2254037826d16dd001e37886ed051e0a2493d8080800b0004002800700ee0ab401b809f043a009413d82c8800f) (ReplayFast.packedGroup 0 0x2600740018001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37660 : (runProg 6 (evenMask 217) (s37660,get4 s37660 0) p37660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h27 h28 h30 h46 h56 h63 h64 h68 h76 h84 h88 h90 h91 h103 h106 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37660 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,Z7557,(R u1 Z4 1)⟩,⟨(R u20 Z879 20),(R (R Z4776 u12 12) u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1877,Z5658,Z1877,Z1877⟩,⟨(R u20 Z2675 20),Z6705,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z287,Z3884,(R Z7762 u28 28),Z287⟩,⟨(R u7 Z1146 7),(R (R Z4876 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2067,(R Z5772 u106 106),Z2067,Z2067⟩,⟨(R u57 Z2935 57),Z7024,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4228,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u126 Z1542 126),(R Z5271 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6114,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u63 Z3231 63),Z7150,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4554 u106 106) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,(R Z5401 u90 90),Z1739,Z1739⟩,⟨(R u57 Z2521 57),Z6394,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3512,Z7320,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,Z7598,(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4797 u12 12) u76 76) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1927,(R Z5683 u117 117),Z1927,Z1927⟩,⟨(R (R Z2717 u84 84) u120 120),Z6898,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4002 u12 12) u76 76),Z7790,(R u71 Z318 71)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),Z4991,(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨(R u57 Z2100 57),(R Z5805 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2959 121),(R Z7058 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z606,(R Z4295 u90 90),Z606,Z606⟩,⟨(R (R Z1604 u91 91) u127 127),Z5298,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u126 Z2394 126),Z6180,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3328,Z7185,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z749 71),Z4622,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,Z5534,Z1773,Z1773⟩,⟨Z2582,Z6464,Z2582,Z2582⟩,⟨Z3572,Z7383,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,Z7628,(R u1 Z41 1)⟩,⟨Z1047,(R (R Z4833 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1959,(R Z5718 u107 107),Z1959,Z1959⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6928,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4030 u12 12) u76 76),Z7831,(R u7 Z343 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5036,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2210 u59 59),Z5845,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z7080,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z649,(R Z4407 u117 117),Z649,Z649⟩,⟨(R u88 Z1650 88),(R (R Z5354 u90 90) u107 107),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2461,Z6244,Z2461,Z2461⟩,⟨Z3384,Z7222,Z3384,Z3384⟩⟩,⟨⟨Z800,Z4666,Z800,Z800⟩,⟨(R u4 Z1825 4),(R Z5577 u117 117),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,(R Z6562 u28 28),Z2613,Z2613⟩,⟨Z3620,Z7456,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3862,(R Z7743 u28 28),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z4854 u12 12) u76 76),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u7 Z1984 7),Z5745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2839 63),Z6962,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4094,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5239,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2268 u12 12),Z6044,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7104,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z684,(R Z4474 u106 106),Z684,Z684⟩,⟨(R u65 Z1700 65),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,Z6316,Z2491,Z2491⟩,⟨Z3443,Z7276,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4739 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1849,(R Z5620 u107 107),Z1849,Z1849⟩,⟨Z2652,Z6632,Z2652,Z2652⟩,⟨Z3671,(R Z7522 u28 28),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,Z7566,(R u1 Z12 1)⟩,⟨Z909,(R (R (R Z4780 u12 12) u76 76) u117 117),Z909,Z909⟩,⟨Z1893,(R Z5664 u106 106),Z1893,Z1893⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6885,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨Z292,(R (R Z3975 u12 12) u76 76),(R Z7766 u28 28),Z292⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z4881 u12 12) u76 76),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5781 u106 106),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z2947 57),Z7035,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4247,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1555,(R Z5277 u107 107),Z1555,Z1555⟩,⟨Z2336,(R Z6130 u28 28),Z2336,Z2336⟩,⟨(R u126 Z3302 126),Z7155,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4567 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,(R (R Z5413 u90 90) u117 117),Z1751,Z1751⟩,⟨(R u121 Z2535 121),(R Z6410 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,Z7326,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,Z7605,(R u65 Z29 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1940,Z5691,Z1940,Z1940⟩,⟨Z2731,Z6910,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4010 u12 12) u76 76) u106 106),Z7808,(R u71 Z324 71)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R Z5012 u106 106) u107 107),(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5818,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z2963 121),Z7064,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z621,(R Z4306 u90 90),Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5305,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2407 63),Z6200,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3341,Z7195,Z3341,Z3341⟩⟩,⟨⟨Z768,Z4630,Z768,Z768⟩,⟨(R Z1791 u3 3),(R Z5546 u106 106),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2589,Z6484,Z2589,Z2589⟩,⟨Z3591,Z7405,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R Z7643 u28 28),(R u1 Z45 1)⟩,⟨Z1060,(R (R (R Z4839 u12 12) u76 76) u106 106),Z1060,Z1060⟩,⟨Z1963,(R Z5723 u107 107),Z1963,Z1963⟩,⟨(R u62 Z2790 62),Z6933,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R (R Z4036 u12 12) u76 76) u117 117),Z7844,(R u88 (R u71 Z368 71) 88)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z5049,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2244,(R Z5858 u117 117),Z2244,Z2244⟩,⟨Z3106,Z7088,Z3106,Z3106⟩⟩,⟨⟨Z653,Z4427,Z653,Z653⟩,⟨Z1659,(R Z5361 u90 90),Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),Z6264,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3390,(R Z7250 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z807 u76 76),Z4687,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u4 Z1831 4),(R Z5589 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2629,Z6576,Z2629,Z2629⟩,⟨Z3642,Z7469,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R Z7747 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R (R (R Z4860 u12 12) u76 76) u106 106),Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R (R Z5755 u106 106) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),Z6976,(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4116,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,Z5253,Z1484,Z1484⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6062 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3199 126),(R Z7130 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z693,Z4491,Z693,Z693⟩,⟨Z1706,(R (R Z5384 u90 90) u107 107),Z1706,Z1706⟩,⟨Z2498,Z6332,Z2498,Z2498⟩,⟨Z3451,Z7285,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4743 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1856,Z5627,Z1856,Z1856⟩,⟨Z2660,Z6648,Z2660,Z2660⟩,⟨Z3691,(R Z7527 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3752,(R Z7589 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1902,(R Z5670 u106 106),Z1902,Z1902⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6889,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z296,(R (R (R Z3986 u12 12) u76 76) u90 90),Z7771,Z296⟩,⟨(R u71 Z1169 71),(R (R Z4887 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5791 u107 107),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z2951 121),Z7046,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4276 u90 90) u106 106),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u27 Z1564 27),(R (R Z5281 u107 107) u117 117),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2345,Z6140,Z2345,Z2345⟩,⟨Z3317,Z7164,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z733 71),(R Z4584 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1760 u106 106),Z5516,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2548 121),Z6422,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,Z7339,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,Z7613,(R u65 Z33 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R (R Z4821 u12 12) u76 76),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R Z1950 u46 46),Z5700,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2741 u61 61),Z6918,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4015 u12 12) u76 76) u107 107),Z7813,(R u71 Z330 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5021 u107 107),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2159 u46 46),Z5826,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7069,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z629,Z4379,Z629,Z629⟩,⟨Z1638,(R (R Z5342 u90 90) u106 106),Z1638,Z1638⟩,⟨Z2431,Z6208,Z2431,Z2431⟩,⟨Z3355,Z7202,Z3355,Z3355⟩⟩,⟨⟨(R Z780 u12 12),Z4643,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5554 u107 107),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2598,(R Z6538 u28 28),Z2598,Z2598⟩,⟨Z3596,Z7416,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R Z7733 u28 28),(R u65 Z69 65)⟩,⟨(R Z1074 u117 117),(R (R Z4844 u12 12) u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1969,Z5730,Z1969,Z1969⟩,⟨(R u126 Z2818 126),Z6938,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4055,Z7851,(R u1 Z389 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5198 u90 90) u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2250,Z5930,Z2250,Z2250⟩,⟨Z3117,Z7093,Z3117,Z3117⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4442,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1675 1),(R Z5367 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2481,Z6284,Z2481,Z2481⟩,⟨Z3417,Z7262,Z3417,Z3417⟩⟩,⟨⟨Z811,Z4703,Z811,Z811⟩,⟨Z1835,Z5602,Z1835,Z1835⟩,⟨Z2642,Z6588,Z2642,Z2642⟩,⟨Z3651,Z7484,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3876,(R Z7751 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 Z1116 88),(R (R (R (R Z4864 u12 12) u76 76) u106 106) u117 117),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u7 Z1997 7),(R Z5761 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2881 56),Z7002,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z450,Z4199,Z450,Z450⟩,⟨Z1495,Z5261,Z1495,Z1495⟩,⟨Z2295,Z6076,Z2295,Z2295⟩,⟨(R u126 Z3203 126),(R Z7136 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z700,(R Z4519 u107 107),Z700,Z700⟩,⟨Z1724,(R Z5390 u90 90),Z1724,Z1724⟩,⟨Z2503,Z6356,Z2503,Z2503⟩,⟨Z3456,Z7293,Z3456,Z3456⟩⟩,⟨⟨Z859,(R (R (R Z4747 u12 12) u76 76) u117 117),Z859,Z859⟩,⟨(R Z1867 u68 68),(R Z5634 u117 117),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2664,Z6672,Z2664,Z2664⟩,⟨Z3710,Z7532,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R Z7593 u28 28),(R u65 Z21 65)⟩,⟨(R u27 (R u20 Z919 20) 27),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R Z1922 u117 117),(R Z5675 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2700,Z6894,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3995 u12 12) u76 76),Z7777,(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2091 57),(R Z5797 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2955 121),Z7053,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4286 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1600 u91 91),Z5292,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2382 126),Z6160,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3321,Z7170,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),(R Z4604 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1764 u106 106),Z5524,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2566,Z6445,Z2566,Z2566⟩,⟨Z3566,(R Z7358 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,Z7623,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1038,(R (R (R Z4829 u12 12) u76 76) u107 107),Z1038,Z1038⟩,⟨Z1954,(R Z5712 u106 106),Z1954,Z1954⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6923,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4023 u12 12) u76 76),Z7827,(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5029,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2196,Z5838,Z2196,Z2196⟩,⟨(R u121 Z3046 121),Z7074,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z637,Z4392,Z637,Z637⟩,⟨(R u88 Z1643 88),(R (R Z5348 u90 90) u117 117),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6228,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3375,(R Z7217 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z788,Z4655,Z788,Z788⟩,⟨Z1820,Z5564,Z1820,Z1820⟩,⟨Z2608,(R Z6550 u28 28),Z2608,Z2608⟩,⟨Z3616,(R Z7446 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R Z7738 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R Z4850 u12 12) u76 76) u107 107),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1974,Z5738,Z1974,Z1974⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6951,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4074,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1447,(R Z5206 u90 90),Z1447,Z1447⟩,⟨Z2259,Z6032,Z2259,Z2259⟩,⟨Z3121,Z7100,Z3121,Z3121⟩⟩,⟨⟨Z679,(R Z4455 u117 117),Z679,Z679⟩,⟨(R u65 Z1692 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z6300,Z2487,Z2487⟩,⟨Z3425,Z7269,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4734 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1839,(R Z5610 u106 106),Z1839,Z1839⟩,⟨Z2647,Z6610,Z2647,Z2647⟩,⟨Z3663,Z7494,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z267,Z3880,(R Z7757 u28 28),Z267⟩,⟨Z1129,(R (R (R Z4870 u12 12) u76 76) u107 107),Z1129,Z1129⟩,⟨(R u56 Z2042 56),(R Z5766 u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),Z7011,(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4216 u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1530 126),Z5266,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2313,Z6100,Z2313,Z2313⟩,⟨(R u126 Z3207 126),Z7146,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z704,Z4535,Z704,Z704⟩,⟨Z1734,(R Z5395 u90 90),Z1734,Z1734⟩,⟨Z2507,Z6372,Z2507,Z2507⟩,⟨Z3471,Z7298,Z3471,Z3471⟩⟩,⟨⟨Z869,(R (R Z4772 u12 12) u76 76),Z869,Z869⟩,⟨Z1871,(R Z5648 u117 117),Z1871,Z1871⟩,⟨(R u20 Z2670 20),Z6688,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3719,Z7544,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7559,(R u1 Z5 1)⟩,⟨Z881,(R (R Z4777 u12 12) u76 76),Z881,Z881⟩,⟨Z1879,(R Z5659 u117 117),Z1879,Z1879⟩,⟨(R u20 Z2676 20),Z6708,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z288,Z3885,(R Z7763 u28 28),Z288⟩,⟨(R u7 Z1148 7),(R (R Z4877 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,(R (R Z5775 u106 106) u117 117),Z2069,Z2069⟩,⟨(R u57 Z2936 57),Z7026,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4231,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1546 126),(R Z5272 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2321 u61 61),Z6116,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7152,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4559 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,(R (R Z5404 u90 90) u117 117),Z1741,Z1741⟩,⟨(R u57 Z2522 57),Z6400,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3515,(R Z7322 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,Z7601,(R u65 Z26 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4813 u12 12) u76 76),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1928,Z5685,Z1928,Z1928⟩,⟨(R (R Z2718 u84 84) u120 120),Z6899,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4006 u12 12) u76 76),Z7798,(R u71 Z319 71)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R Z4993 u107 107),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨(R u57 Z2102 57),(R (R Z5807 u107 107) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2960 121),Z7059,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z609,(R Z4296 u90 90),Z609,Z609⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5299 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2401,Z6184,Z2401,Z2401⟩,⟨Z3331,Z7189,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z751 71),Z4623,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u3 3),(R Z5538 u117 117),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2584,Z6468,Z2584,Z2584⟩,⟨Z3574,Z7398,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,Z7630,(R u1 Z42 1)⟩,⟨Z1049,(R (R (R Z4834 u12 12) u76 76) u117 117),Z1049,Z1049⟩,⟨Z1960,(R Z5719 u107 107),Z1960,Z1960⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6929,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4032 u12 12) u76 76),Z7832,(R u71 Z362 71)⟩,⟨(R u27 Z1353 27),(R Z5038 u117 117),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R Z2212 u59 59),(R Z5848 u117 117),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z7081,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z650,(R Z4408 u117 117),Z650,Z650⟩,⟨Z1651,(R Z5355 u90 90),Z1651,Z1651⟩,⟨Z2463,Z6248,Z2463,Z2463⟩,⟨Z3385,Z7225,Z3385,Z3385⟩⟩,⟨⟨Z804,Z4667,Z804,Z804⟩,⟨(R u4 Z1827 4),Z5579,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2619,(R Z6566 u28 28),Z2619,Z2619⟩,⟨Z3632,Z7461,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3863,(R Z7744 u28 28),Z194⟩,⟨(R u88 Z1103 88),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u7 Z1986 7),(R Z5748 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2840 63),Z6964,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4103,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5243 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2285,Z6048,Z2285,Z2285⟩,⟨(R u126 Z3195 126),Z7105,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z686,(R Z4475 u106 106),Z686,Z686⟩,⟨(R u65 Z1701 65),(R (R Z5380 u90 90) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2493,Z6320,Z2493,Z2493⟩,⟨Z3445,Z7278,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4740 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1850,(R (R Z5621 u107 107) u117 117),Z1850,Z1850⟩,⟨Z2656,Z6636,Z2656,Z2656⟩,⟨Z3675,(R Z7523 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7568 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4782 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1894,(R Z5665 u106 106),Z1894,Z1894⟩,⟨(R u20 Z2681 20),Z6886,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z293,(R (R Z3976 u12 12) u76 76),(R Z7767 u28 28),Z293⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R Z4883 u12 12) u76 76),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R Z2078 u103 103),(R (R Z5784 u106 106) u117 117),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7039,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z493,(R Z4263 u90 90),Z493,Z493⟩,⟨(R u63 Z1557 63),(R Z5278 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2339,(R Z6132 u28 28),Z2339,Z2339⟩,⟨(R u126 Z3303 126),Z7156,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4571 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,(R Z5511 u106 106),Z1754,Z1754⟩,⟨(R u121 Z2541 121),(R Z6412 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,Z7330,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,Z7607,(R u65 Z30 65)⟩,⟨(R u20 Z974 20),(R (R Z4818 u12 12) u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1945 u46 46),Z5693,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2732,Z6912,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4011 u12 12) u76 76) u106 106),Z7809,(R u71 Z325 71)⟩,⟨Z1235,(R Z5013 u106 106),Z1235,Z1235⟩,⟨Z2145,(R Z5819 u117 117),Z2145,Z2145⟩,⟨(R u121 Z2964 121),Z7066,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z623,(R Z4307 u90 90),Z623,Z623⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5308 u117 117),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2411 63),Z6202,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3351,Z7197,Z3351,Z3351⟩⟩,⟨⟨Z774,Z4631,Z774,Z774⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5547 u106 106) u117 117),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2590,Z6488,Z2590,Z2590⟩,⟨Z3593,Z7407,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R Z7650 u28 28),(R u65 Z66 65)⟩,⟨Z1070,(R (R (R Z4840 u12 12) u76 76) u107 107),Z1070,Z1070⟩,⟨Z1965,Z5725,Z1965,Z1965⟩,⟨(R u62 Z2792 62),Z6934,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4042 u12 12) u76 76),Z7846,(R u71 Z369 71)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5052 u117 117),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2245,(R Z5864 u117 117),Z2245,Z2245⟩,⟨Z3107,Z7090,Z3107,Z3107⟩⟩,⟨⟨Z654,(R Z4431 u106 106),Z654,Z654⟩,⟨(R u1 Z1663 1),(R (R Z5363 u90 90) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6268,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3412,(R Z7252 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z808,Z4688,Z808,Z808⟩,⟨Z1832,(R Z5594 u117 117),Z1832,Z1832⟩,⟨Z2632,Z6580,Z2632,Z2632⟩,⟨Z3644,Z7472,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3873,(R Z7748 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 Z1113 88),(R (R (R Z4861 u12 12) u76 76) u106 106),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u7 Z1993 7),(R (R Z5756 u106 106) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R Z6994 u28 28),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4190 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,(R Z5254 u117 117),Z1485,Z1485⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6064 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3200 126),(R Z7132 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z695,Z4496,Z695,Z695⟩,⟨Z1712,(R (R Z5385 u90 90) u107 107),Z1712,Z1712⟩,⟨Z2500,Z6340,Z2500,Z2500⟩,⟨Z3452,Z7286,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4744 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1858,(R Z5628 u117 117),Z1858,Z1858⟩,⟨Z2661,Z6652,Z2661,Z2661⟩,⟨Z3696,(R Z7528 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3756,(R Z7590 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z915 u90 90),(R (R (R (R Z4789 u12 12) u76 76) u90 90) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1919 u103 103),(R Z5672 u107 107),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6891 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z297,(R (R (R Z3987 u12 12) u76 76) u90 90),Z7772,Z297⟩,⟨(R u71 Z1171 71),(R (R Z4889 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R (R Z5792 u107 107) u117 117),Z2083,Z2083⟩,⟨(R u121 Z2952 121),Z7048,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4280 u90 90) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5283 u107 107),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2346,Z6142,Z2346,Z2346⟩,⟨Z3318,Z7165,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z736 71),(R Z4594 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1761,Z5519,Z1761,Z1761⟩,⟨(R Z2556 u117 117),Z6424,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3534,Z7340,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,Z7614,(R u65 Z34 65)⟩,⟨Z1023,(R (R (R Z4822 u12 12) u76 76) u117 117),Z1023,Z1023⟩,⟨Z1951,(R Z5703 u117 117),Z1951,Z1951⟩,⟨(R Z2743 u61 61),Z6919,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4018 u12 12) u76 76),Z7823,(R (R u71 Z333 71) u103 103)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5022 u107 107),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2161 u46 46),(R Z5828 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7070,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z631,(R Z4383 u106 106),Z631,Z631⟩,⟨Z1639,(R (R Z5343 u90 90) u107 107),Z1639,Z1639⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6212,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3359,Z7207,Z3359,Z3359⟩⟩,⟨⟨(R Z783 u12 12),Z4644,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5559,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2602,(R Z6542 u28 28),Z2602,Z2602⟩,⟨Z3613,Z7418,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3839,(R Z7734 u28 28),(R u65 Z70 65)⟩,⟨(R Z1075 u117 117),(R (R (R Z4845 u12 12) u76 76) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1971,Z5732,Z1971,Z1971⟩,⟨(R (R Z2821 u117 117) u120 120),Z6939,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4056,Z7852,(R u1 Z392 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5200 u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2253,Z5942,Z2253,Z2253⟩,⟨Z3118,Z7095,Z3118,Z3118⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4443,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1677 1),(R Z5368 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2482,Z6289,Z2482,Z2482⟩,⟨Z3420,Z7265,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z814 1),Z4704,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),(R Z5604 u117 117),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2643,Z6592,Z2643,Z2643⟩,⟨Z3653,Z7486,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3877,(R Z7752 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 Z1118 88),(R (R (R Z4866 u12 12) u76 76) u106 106),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2030,(R Z5762 u106 106),Z2030,Z2030⟩,⟨(R u56 Z2884 56),Z7003,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z458,Z4203,Z458,Z458⟩,⟨Z1496,Z5262,Z1496,Z1496⟩,⟨Z2306,Z6080,Z2306,Z2306⟩,⟨(R u126 Z3204 126),Z7138,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z701,Z4523,Z701,Z701⟩,⟨Z1726,(R Z5391 u90 90),Z1726,Z1726⟩,⟨Z2504,(R Z6362 u28 28),Z2504,Z2504⟩,⟨Z3458,Z7294,Z3458,Z3458⟩⟩,⟨⟨Z864,(R (R Z4749 u12 12) u76 76),Z864,Z864⟩,⟨(R Z1868 u68 68),(R Z5639 u117 117),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2665,Z6676,Z2665,Z2665⟩,⟨Z3712,Z7535,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R Z7594 u28 28),(R u65 Z22 65)⟩,⟨(R u27 (R u20 Z922 20) 27),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R Z5676 u107 107) u117 117),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2706,Z6895,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3996 u12 12) u76 76),Z7780,(R u7 Z315 7)⟩,⟨(R u88 Z1210 88),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u57 Z2093 57),(R (R Z5798 u107 107) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),Z7054,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,(R Z4288 u90 90),Z599,Z599⟩,⟨(R (R Z1601 u91 91) u127 127),Z5293,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u126 Z2384 126),Z6168,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3322,Z7173,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4607 u107 107) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5525,Z1765,Z1765⟩,⟨Z2567,Z6448,Z2567,Z2567⟩,⟨Z3568,(R Z7360 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3808,Z7625,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1041,(R (R Z4830 u12 12) u76 76),Z1041,Z1041⟩,⟨Z1955,(R (R Z5713 u106 106) u117 117),Z1955,Z1955⟩,⟨(R u62 Z2777 62),Z6924,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4024 u12 12) u76 76),Z7828,(R u7 Z338 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5030,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2198,(R Z5839 u117 117),Z2198,Z2198⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7075,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z644,Z4396,Z644,Z644⟩,⟨Z1644,(R Z5350 u90 90),Z1644,Z1644⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6232,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3376,Z7218,Z3376,Z3376⟩⟩,⟨⟨Z794,Z4656,Z794,Z794⟩,⟨Z1821,Z5567,Z1821,Z1821⟩,⟨Z2610,(R Z6552 u28 28),Z2610,Z2610⟩,⟨Z3617,(R Z7450 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R Z7739 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z4851 u12 12) u76 76),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z1975,(R Z5739 u117 117),Z1975,Z1975⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6955,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4079,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z5231 u117 117),Z1461,Z1461⟩,⟨(R Z2264 u12 12),Z6036,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3123,Z7101,Z3123,Z3123⟩⟩,⟨⟨Z680,Z4463,Z680,Z680⟩,⟨(R u65 Z1694 65),(R (R Z5374 u90 90) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2488,Z6304,Z2488,Z2488⟩,⟨Z3427,Z7270,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1845,(R (R Z5613 u106 106) u117 117),Z1845,Z1845⟩,⟨Z2648,Z6614,Z2648,Z2648⟩,⟨Z3665,Z7495,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z268,Z3881,(R Z7759 u28 28),Z268⟩,⟨(R u7 Z1141 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2044 56),(R Z5768 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),Z7017,(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4219 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1535 126),(R (R Z5268 u106 106) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6104,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3208 126),Z7147,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z705,(R Z4539 u117 117),Z705,Z705⟩,⟨Z1735,(R Z5397 u90 90),Z1735,Z1735⟩,⟨(R u57 Z2509 57),Z6376,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3472,Z7299,Z3472,Z3472⟩⟩,⟨⟨Z873,(R (R Z4773 u12 12) u76 76),Z873,Z873⟩,⟨Z1873,(R Z5653 u106 106),Z1873,Z1873⟩,⟨(R u56 Z2671 56),Z6694,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3722,Z7547,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,Z7561,(R u1 Z6 1)⟩,⟨Z882,(R (R Z4778 u12 12) u76 76),Z882,Z882⟩,⟨Z1885,Z5661,Z1885,Z1885⟩,⟨(R u56 Z2677 56),Z6712,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z290,Z3886,(R Z7764 u28 28),Z290⟩,⟨(R u7 Z1149 7),(R (R Z4878 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R Z5777 u106 106),Z2071,Z2071⟩,⟨(R u57 Z2945 57),Z7027,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4235,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1553,(R (R Z5273 u106 106) u117 117),Z1553,Z1553⟩,⟨Z2332,Z6120,Z2332,Z2332⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7153,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4562 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R Z5406 u90 90),Z1744,Z1744⟩,⟨(R u57 Z2524 57),Z6404,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3517,Z7323,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,Z7603,(R u65 Z27 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4815 u12 12) u76 76),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1931,Z5688,Z1931,Z1931⟩,⟨Z2723,Z6900,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4007 u12 12) u76 76),Z7799,(R u71 Z320 71)⟩,⟨(R (R u88 Z1232 88) u120 120),Z5007,(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨(R u121 Z2126 121),(R (R Z5812 u107 107) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),Z7060,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z618,(R (R Z4299 u90 90) u117 117),Z618,Z618⟩,⟨Z1606,Z5301,Z1606,Z1606⟩,⟨Z2402,Z6188,Z2402,Z2402⟩,⟨Z3333,Z7193,Z3333,Z3333⟩⟩,⟨⟨Z754,Z4624,Z754,Z754⟩,⟨(R Z1788 u3 3),(R Z5544 u106 106),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2585,Z6472,Z2585,Z2585⟩,⟨Z3575,Z7403,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,Z7631,(R u1 Z43 1)⟩,⟨Z1051,(R (R Z4836 u12 12) u76 76),Z1051,Z1051⟩,⟨Z1961,(R Z5720 u107 107),Z1961,Z1961⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6931,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R (R Z4034 u12 12) u76 76) u117 117),Z7834,(R u88 (R u71 Z363 71) 88)⟩,⟨(R u27 Z1355 27),(R Z5043 u117 117),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2242,(R Z5853 u117 117),Z2242,Z2242⟩,⟨Z3102,(R Z7085 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z651,Z4415,Z651,Z651⟩,⟨(R u88 Z1652 88),(R Z5356 u90 90),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2472,(R Z6256 u28 28),Z2472,Z2472⟩,⟨Z3386,(R Z7248 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z805 u76 76),Z4668,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u4 Z1828 4),Z5587,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2620,(R Z6568 u28 28),Z2620,Z2620⟩,⟨Z3633,Z7464,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R Z7745 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1105 88),(R (R Z4857 u12 12) u76 76),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u7 Z1987 7),(R (R Z5753 u106 106) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6965,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4107 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5248 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6052,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3197 126),(R Z7128 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z689,(R Z4478 u107 107),Z689,Z689⟩,⟨(R u65 Z1703 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2495,Z6324,Z2495,Z2495⟩,⟨Z3446,Z7283,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4741 u12 12) u76 76) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1852,Z5625,Z1852,Z1852⟩,⟨Z2657,Z6644,Z2657,Z2657⟩,⟨Z3677,(R Z7524 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,Z7576,(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4785 u12 12) u76 76) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1895,(R Z5667 u106 106),Z1895,Z1895⟩,⟨(R u20 Z2682 20),Z6887,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z294,(R (R Z3983 u12 12) u76 76),(R Z7768 u28 28),Z294⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z4884 u12 12) u76 76),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5789 u107 107),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2949 121),(R Z7043 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z506,(R Z4266 u90 90),Z506,Z506⟩,⟨(R u27 Z1558 27),(R Z5279 u107 107),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2342,Z6136,Z2342,Z2342⟩,⟨(R u126 Z3306 126),Z7158,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4575 u106 106) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z5512 u107 107),Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z6416,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3527,(R Z7333 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,Z7608,(R u65 Z31 65)⟩,⟨(R u20 (R u4 Z980 4) 20),(R (R Z4819 u12 12) u76 76),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R Z1948 u46 46),Z5696,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2735,Z6915,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4012 u12 12) u76 76) u106 106),Z7810,(R u71 Z327 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5015 u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2151,Z5821,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7067,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z625,(R Z4308 u90 90),Z625,Z625⟩,⟨Z1633,(R Z5340 u90 90),Z1633,Z1633⟩,⟨(R u63 Z2413 63),Z6204,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3352,Z7199,Z3352,Z3352⟩⟩,⟨⟨Z778,(R Z4635 u117 117),Z778,Z778⟩,⟨(R Z1814 u103 103),(R Z5551 u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2592,Z6492,Z2592,Z2592⟩,⟨Z3594,Z7409,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,Z7654,(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),(R (R Z4842 u12 12) u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1966,Z5727,Z1966,Z1966⟩,⟨(R u126 Z2815 126),(R Z6936 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R (R Z4043 u12 12) u76 76),Z7847,(R u88 (R u71 Z370 71) 88)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z5196 u90 90),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2247,Z5886,Z2247,Z2247⟩,⟨Z3114,Z7091,Z3114,Z3114⟩⟩,⟨⟨Z657,(R Z4435 u107 107),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5365 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2479 u64 64),Z6272,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3413,(R Z7253 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z809 u76 76),(R Z4695 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u4 Z1833 4),(R Z5599 u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2634 u59 59),Z6581,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3645,Z7479,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3874,(R Z7749 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 Z1114 88),(R (R (R Z4862 u12 12) u76 76) u106 106),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u7 Z1995 7),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6996 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z440,(R Z4191 u90 90),Z440,Z440⟩,⟨Z1487,(R Z5258 u106 106),Z1487,Z1487⟩,⟨(R (R Z2293 u76 76) u107 107),Z6068,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3201 126),(R Z7134 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z696,(R Z4500 u117 117),Z696,Z696⟩,⟨Z1720,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1720,Z1720⟩,⟨Z2501,Z6348,Z2501,Z2501⟩,⟨Z3454,Z7287,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4745 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1861,Z5630,Z1861,Z1861⟩,⟨Z2662,Z6656,Z2662,Z2662⟩,⟨Z3707,(R Z7529 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R Z7591 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5673 u107 107),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2694,Z6892,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z3988 u12 12) u76 76) u90 90),Z7773,(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z5794 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),Z7049,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4282 u90 90),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1581,(R Z5288 u117 117),Z1581,Z1581⟩,⟨Z2347,Z6144,Z2347,Z2347⟩,⟨Z3319,Z7167,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z739 71),(R Z4595 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1762 u106 106),(R Z5522 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,Z6428,Z2560,Z2560⟩,⟨Z3563,(R Z7355 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3803,Z7615,Z35⟩,⟨Z1025,(R (R Z4824 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1952,(R Z5710 u106 106),Z1952,Z1952⟩,⟨(R Z2744 u61 61),Z6920,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z334,(R (R Z4019 u12 12) u76 76),Z7824,Z334⟩,⟨(R u121 Z1279 121),(R Z5023 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2162 u46 46),Z5830,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z632,(R Z4387 u107 107),Z632,Z632⟩,⟨(R u88 Z1640 88),(R Z5344 u90 90),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6216,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3372,Z7210,Z3372,Z3372⟩⟩,⟨⟨(R Z784 u12 12),Z4650,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1818,Z5561,Z1818,Z1818⟩,⟨Z2605,(R Z6544 u28 28),Z2605,Z2605⟩,⟨Z3614,Z7421,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R Z7736 u28 28),(R u65 Z71 65)⟩,⟨Z1076,(R (R Z4847 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1972,(R Z5734 u117 117),Z1972,Z1972⟩,⟨Z2825,Z6942,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),(R Z4060 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5201 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2254,Z5950,Z2254,Z2254⟩,⟨Z3119,(R Z7097 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4447,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1678 1),(R (R Z5369 u90 90) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2485,Z6292,Z2485,Z2485⟩,⟨Z3422,Z7267,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),(R Z4715 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1837 4),(R (R Z5608 u106 106) u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,Z6596,Z2645,Z2645⟩,⟨Z3656,Z7489,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z247,Z3878,(R Z7753 u28 28),Z247⟩,⟨Z1121,(R (R (R Z4868 u12 12) u76 76) u107 107),Z1121,Z1121⟩,⟨(R u56 Z2038 56),(R Z5763 u106 106),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2890 56),Z7008,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z459,Z4204,Z459,Z459⟩,⟨Z1497,Z5263,Z1497,Z1497⟩,⟨Z2308,Z6084,Z2308,Z2308⟩,⟨(R u126 Z3205 126),Z7143,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z702,Z4524,Z702,Z702⟩,⟨Z1729,(R Z5392 u90 90),Z1729,Z1729⟩,⟨Z2505,(R Z6364 u28 28),Z2505,Z2505⟩,⟨Z3469,Z7295,Z3469,Z3469⟩⟩,⟨⟨(R u20 Z866 20),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1869 u68 68),(R Z5643 u117 117),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2666,Z6677,Z2666,Z2666⟩,⟨Z3713,Z7541,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7595 u28 28),(R u65 Z23 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1924,(R Z5678 u107 107),Z1924,Z1924⟩,⟨(R (R Z2714 u84 84) u120 120),Z6896,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3998 u12 12) u76 76),Z7787,(R u7 Z316 7)⟩,⟨(R u88 Z1222 88),(R Z4933 u117 117),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u57 Z2095 57),(R Z5802 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),Z7055,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z602,(R Z4291 u90 90),Z602,Z602⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5294 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u126 Z2388 126),Z6172,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3323,Z7175,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4608 u107 107) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1768,Z5527,Z1768,Z1768⟩,⟨Z2576,(R Z6456 u28 28),Z2576,Z2576⟩,⟨Z3569,Z7365,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3809,Z7626,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1044,(R (R Z4831 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1956,(R Z5715 u106 106),Z1956,Z1956⟩,⟨(R u62 Z2780 62),Z6925,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4026 u12 12) u76 76),Z7829,(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5032 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2204,Z5841,Z2204,Z2204⟩,⟨Z3071,Z7076,Z3071,Z3071⟩⟩,⟨⟨Z646,Z4402,Z646,Z646⟩,⟨(R u88 Z1646 88),(R Z5352 u90 90),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2454,Z6236,Z2454,Z2454⟩,⟨Z3380,Z7219,Z3380,Z3380⟩⟩,⟨⟨Z798,(R Z4658 u117 117),Z798,Z798⟩,⟨(R u4 Z1822 4),(R Z5568 u117 117),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2611,(R Z6554 u28 28),Z2611,Z2611⟩,⟨Z3618,(R Z7451 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),Z3860,(R Z7740 u28 28),(R u20 (R u4 Z157 4) 20)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z4852 u12 12) u76 76),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1976,Z5741,Z1976,Z1976⟩,⟨(R u56 Z2832 56),Z6959,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4087 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,Z5235,Z1464,Z1464⟩,⟨(R Z2266 u12 12),Z6037,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7102,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z682,Z4464,Z682,Z682⟩,⟨(R u65 Z1695 65),(R (R Z5375 u90 90) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,(R Z6310 u28 28),Z2489,Z2489⟩,⟨Z3430,Z7273,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4737 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1846,(R Z5615 u106 106),Z1846,Z1846⟩,⟨Z2649,Z6620,Z2649,Z2649⟩,⟨Z3668,Z7497,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z269,Z3882,(R Z7760 u28 28),Z269⟩,⟨(R u7 Z1143 7),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2047 56),(R Z5769 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),Z7019,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),Z4223,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 Z1536 126),(R Z5269 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6108,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3209 126),Z7148,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4547,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1736,(R Z5398 u90 90),Z1736,Z1736⟩,⟨(R u57 Z2512 57),Z6380,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3475,Z7300,Z3475,Z3475⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z4774 u12 12) u76 76) u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1874,Z5655,Z1874,Z1874⟩,⟨(R u56 Z2672 56),Z6700,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3725,Z7548,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,Z7564,(R u1 Z7 1)⟩,⟨Z897,(R (R Z4779 u12 12) u76 76),Z897,Z897⟩,⟨Z1888,(R (R Z5663 u106 106) u107 107),Z1888,Z1888⟩,⟨(R u56 Z2678 56),Z6884,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z291,(R (R Z3974 u12 12) u76 76),(R Z7765 u28 28),Z291⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2074,(R (R Z5779 u106 106) u117 117),Z2074,Z2074⟩,⟨(R u57 Z2946 57),Z7034,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4240 u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u27 Z1554 27),(R Z5275 u106 106),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2334,Z6124,Z2334,Z2334⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7154,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4563 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,(R Z5410 u90 90),Z1750,Z1750⟩,⟨(R u57 Z2525 57),(R Z6409 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3519,Z7325,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,Z7604,(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4816 u12 12) u76 76) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,(R Z5689 u117 117),Z1937,Z1937⟩,⟨Z2729,Z6909,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4008 u12 12) u76 76),Z7801,(R u71 Z321 71)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z5008 u117 117),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R u121 Z2128 121),Z5817,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),Z7061,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z620,(R (R Z4300 u90 90) u117 117),Z620,Z620⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5303 u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2404 63),(R Z6196 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3335,Z7194,Z3335,Z3335⟩⟩,⟨⟨Z758,Z4627,Z758,Z758⟩,⟨(R Z1790 u3 3),(R Z5545 u106 106),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2586,Z6476,Z2586,Z2586⟩,⟨Z3589,Z7404,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,Z7632,(R u1 Z44 1)⟩,⟨Z1054,(R (R Z4838 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1962,(R (R Z5721 u107 107) u117 117),Z1962,Z1962⟩,⟨(R u62 Z2789 62),Z6932,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4035 u12 12) u76 76) u117 117),Z7843,(R u71 Z364 71)⟩,⟨(R u27 Z1358 27),(R Z5047 u117 117),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2243,Z5855,Z2243,Z2243⟩,⟨Z3105,Z7086,Z3105,Z3105⟩⟩,⟨⟨Z652,Z4416,Z652,Z652⟩,⟨Z1655,(R (R Z5359 u90 90) u117 117),Z1655,Z1655⟩,⟨(R (R Z2475 u46 46) u64 64),Z6260,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3388,(R Z7249 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z806 u76 76),(R Z4679 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1829,(R Z5588 u106 106),Z1829,Z1829⟩,⟨Z2623,Z6572,Z2623,Z2623⟩,⟨Z3641,Z7466,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R Z7746 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R (R (R Z4859 u12 12) u76 76) u106 106) u107 107),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R (R Z5754 u106 106) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),Z6968,(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4115,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,(R Z5249 u107 107),Z1476,Z1476⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6056,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3198 126),(R Z7129 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z692,Z4486,Z692,Z692⟩,⟨(R u65 Z1704 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2497,Z6328,Z2497,Z2497⟩,⟨Z3449,Z7284,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1855,Z5626,Z1855,Z1855⟩,⟨Z2658,Z6646,Z2658,Z2658⟩,⟨Z3689,(R Z7526 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,(R Z7588 u28 28),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4787 u12 12) u76 76) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,(R (R Z5668 u106 106) u117 117),Z1897,Z1897⟩,⟨(R u56 Z2683 56),Z6888,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z295,(R (R Z3984 u12 12) u76 76),Z7769,Z295⟩,⟨(R u71 Z1167 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5790 u107 107),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2950 121),Z7045,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u27 Z509 27),(R (R Z4275 u90 90) u106 106),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5280 u107 107),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2344,Z6138,Z2344,Z2344⟩,⟨(R (R Z3315 u120 120) u127 127),Z7163,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4583 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1759 u106 106),Z5515,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2547 121),Z6420,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,Z7338,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,Z7609,(R u65 Z32 65)⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R Z4820 u12 12) u76 76),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R Z1949 u46 46),(R Z5698 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2740 u61 61),Z6916,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4014 u12 12) u76 76) u107 107),Z7812,(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),(R (R Z5017 u106 106) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),(R Z5824 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7068,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z628,Z4371,Z628,Z628⟩,⟨(R u88 Z1637 88),(R Z5341 u90 90),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2423,Z6206,Z2423,Z2423⟩,⟨Z3353,Z7200,Z3353,Z3353⟩⟩,⟨⟨(R Z779 u12 12),(R Z4636 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1815 u107 107),(R Z5553 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2593,(R Z6536 u28 28),Z2593,Z2593⟩,⟨Z3595,(R Z7413 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,Z7657,(R u65 Z68 65)⟩,⟨(R Z1073 u117 117),(R (R Z4843 u12 12) u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1968,(R Z5728 u117 117),Z1968,Z1968⟩,⟨(R u126 Z2816 126),Z6937,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z387,(R (R Z4044 u12 12) u76 76),Z7849,Z387⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5197 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2248,Z5918,Z2248,Z2248⟩,⟨Z3116,Z7092,Z3116,Z3116⟩⟩,⟨⟨Z663,Z4439,Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z5366 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6276,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3415,(R Z7255 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z810 u76 76),(R Z4696 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u4 Z1834 4),Z5601,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2635 u59 59),Z6584,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3647,Z7481,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,(R Z7750 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 Z1115 88),(R (R (R Z4863 u12 12) u76 76) u106 106),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u7 Z1996 7),(R (R Z5759 u106 106) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2879 56),(R Z6997 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z447,(R Z4192 u90 90),Z447,Z447⟩,⟨Z1490,Z5260,Z1490,Z1490⟩,⟨(R (R Z2294 u76 76) u106 106),Z6072,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3202 126),(R Z7135 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z699,Z4506,Z699,Z699⟩,⟨Z1723,(R (R Z5388 u90 90) u107 107),Z1723,Z1723⟩,⟨Z2502,Z6352,Z2502,Z2502⟩,⟨Z3455,Z7292,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4746 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1866 u68 68),Z5633,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2663,Z6664,Z2663,Z2663⟩,⟨Z3708,(R Z7530 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R Z7592 u28 28),(R u65 Z20 65)⟩,⟨Z917,(R (R (R Z4791 u12 12) u76 76) u90 90),Z917,Z917⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5674 u107 107),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2695,Z6893,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3994 u12 12) u76 76),Z7774,(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R (R Z4892 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z5796 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z7050,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4283 u90 90),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1582,Z5290,Z1582,Z1582⟩,⟨(R u126 Z2377 126),Z6148,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3320,Z7168,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z740 71),(R Z4603 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1763 u106 106),(R Z5523 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2563,Z6440,Z2563,Z2563⟩,⟨Z3564,(R Z7357 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3805,Z7616,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1032,(R (R (R Z4828 u12 12) u76 76) u106 106),Z1032,Z1032⟩,⟨Z1953,(R Z5711 u106 106),Z1953,Z1953⟩,⟨Z2772,(R Z6922 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4022 u12 12) u76 76),Z7825,(R u7 (R u4 Z335 4) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5025 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,(R Z5833 u117 117),Z2194,Z2194⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7073,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z635,Z4391,Z635,Z635⟩,⟨Z1642,(R Z5346 u90 90),Z1642,Z1642⟩,⟨(R (R Z2451 u103 103) u127 127),Z6224,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3373,Z7211,Z3373,Z3373⟩⟩,⟨⟨Z787,Z4654,Z787,Z787⟩,⟨Z1819,(R Z5562 u117 117),Z1819,Z1819⟩,⟨Z2607,(R Z6548 u28 28),Z2607,Z2607⟩,⟨Z3615,(R Z7444 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R Z7737 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R (R Z4849 u12 12) u76 76) u106 106),Z1082,Z1082⟩,⟨Z1973,Z5736,Z1973,Z1973⟩,⟨(R u56 Z2826 56),(R Z6949 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u1 Z404 1),Z4071,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5204 u90 90) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2256,Z6030,Z2256,Z2256⟩,⟨Z3120,Z7098,Z3120,Z3120⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4451,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5371 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2486,Z6296,Z2486,Z2486⟩,⟨Z3424,Z7268,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z823 1),(R Z4716 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1838 4),(R Z5609 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2646,Z6600,Z2646,Z2646⟩,⟨Z3661,(R Z7491 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z263,Z3879,(R Z7754 u28 28),Z263⟩,⟨Z1127,(R (R (R Z4869 u12 12) u76 76) u107 107),Z1127,Z1127⟩,⟨Z2041,(R (R Z5764 u106 106) u117 117),Z2041,Z2041⟩,⟨(R (R u56 Z2899 56) u64 64),Z7009,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z460,(R Z4215 u106 106),Z460,Z460⟩,⟨Z1498,(R Z5264 u117 117),Z1498,Z1498⟩,⟨Z2310,Z6092,Z2310,Z2310⟩,⟨(R u126 Z3206 126),Z7145,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z703,Z4527,Z703,Z703⟩,⟨Z1732,(R (R Z5393 u90 90) u117 117),Z1732,Z1732⟩,⟨Z2506,Z6368,Z2506,Z2506⟩,⟨Z3470,(R Z7297 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z4770 u12 12) u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1870 u68 68),Z5645,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u56 Z2667 56),Z6680,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3715,Z7542,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,(R Z7596 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1925,Z5680,Z1925,Z1925⟩,⟨(R (R Z2715 u84 84) u120 120),Z6897,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4000 u12 12) u76 76),Z7789,(R u7 (R Z317 u3 3) 7)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z4973,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u57 Z2099 57),(R (R Z5803 u107 107) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2958 121),Z7056,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z605,(R Z4294 u90 90),Z605,Z605⟩,⟨(R Z1603 u127 127),Z5296,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2390 126),Z6176,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3325,Z7183,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z748 71),(R Z4616 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,(R Z5528 u117 117),Z1770,Z1770⟩,⟨Z2581,Z6460,Z2581,Z2581⟩,⟨Z3570,Z7378,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7627,(R u1 Z40 1)⟩,⟨Z1046,(R (R Z4832 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1957,(R Z5717 u107 107),Z1957,Z1957⟩,⟨(R u62 Z2781 62),Z6926,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4028 u12 12) u76 76),Z7830,(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1312 u28 28),Z5034,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2207,(R Z5843 u117 117),Z2207,Z2207⟩,⟨(R (R Z3092 u59 59) u64 64),Z7078,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨Z647,Z4403,Z647,Z647⟩,⟨(R u88 Z1649 88),(R (R Z5353 u90 90) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2459,Z6240,Z2459,Z2459⟩,⟨Z3382,Z7220,Z3382,Z3382⟩⟩,⟨⟨Z799,(R Z4659 u117 117),Z799,Z799⟩,⟨Z1823,(R Z5573 u117 117),Z1823,Z1823⟩,⟨Z2612,(R Z6560 u28 28),Z2612,Z2612⟩,⟨Z3619,Z7454,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3861,(R Z7741 u28 28),(R u20 (R u4 Z160 4) 20)⟩,⟨(R Z1101 u30 30),(R (R Z4853 u12 12) u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1981 7),(R Z5743 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2836 63),(R Z6961 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4091,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5237 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2267 u12 12),Z6040,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7103,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z683,Z4470,Z683,Z683⟩,⟨(R u65 Z1698 65),(R (R Z5376 u90 90) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2490,(R Z6312 u28 28),Z2490,Z2490⟩,⟨Z3441,Z7274,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4738 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,(R Z5617 u107 107),Z1847,Z1847⟩,⟨Z2651,Z6628,Z2651,Z2651⟩,⟨Z3670,Z7500,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z270,Z3883,(R Z7761 u28 28),Z270⟩,⟨(R u7 Z1145 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,(R (R Z5770 u106 106) u117 117),Z2052,Z2052⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),Z7021,(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4227,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R Z5270 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6112,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3210 126),Z7149,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4548,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1738,(R (R Z5399 u90 90) u117 117),Z1738,Z1738⟩,⟨(R u57 Z2518 57),Z6392,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3510,Z7303,Z3510,Z3510⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1876,Z5656,Z1876,Z1876⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6704,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3727,Z7550,Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37660 ok37660)
