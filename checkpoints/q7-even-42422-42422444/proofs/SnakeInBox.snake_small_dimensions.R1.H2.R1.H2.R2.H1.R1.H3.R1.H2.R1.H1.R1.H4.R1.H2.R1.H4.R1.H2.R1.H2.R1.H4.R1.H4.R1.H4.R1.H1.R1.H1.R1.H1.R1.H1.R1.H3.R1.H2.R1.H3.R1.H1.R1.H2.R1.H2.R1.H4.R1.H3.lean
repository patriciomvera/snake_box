import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s37465 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 90117) (lf 90117)) (node (lf 106113677910173) (lf 900814490588217388) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042054213) (lf 1103472079396962336) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 999895884366217238) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 1026915282369413164) (lf 614411) (lf 614411)) (node (lf 3288653833) (lf 9150593966940080570422) (lf 3288653833) (lf 3288653833)) (node (lf 99740291233317385788735498) (lf 6124949611188743929864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 972867686445547556) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 1117009264881107028) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 8486529204579442917448) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 882806691161735176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 122059079745606) (lf 3244303) (lf 3244303))) (node (node (lf 10537361555) (lf 9150404801462079504412) (lf 10537361555) (lf 10537361555)) (node (lf 12819194011) (lf 1103464381204840456) (lf 12819194011) (lf 12819194011)) (node (lf 1008928926708908190) (lf 6494001588452941152268) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506497))) (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 8412697176895033917484) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276696404100) (lf 1103500666968145956) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13355938164705535475786) (lf 828753601236353050) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 139275) (lf 981884783653765174) (lf 139275) (lf 139275)) (node (lf 11745468587) (lf 8043735284817523802176) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 666607518621007880) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 1071957877524906022) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 1026940568519524363) (lf 117108525670533) (lf 117108525670533)) (node (lf 450611) (lf 9150566961834990714964) (lf 450611) (lf 450611)) (node (lf 66526963769431) (lf 999907978054778888) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 8781541996272953114686) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397525) (lf 8265096193911231774748) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592287) (lf 1103464381473275916) (lf 4362592287) (lf 4362592287)) (node (lf 15101272225) (lf 7305793435686459179020) (lf 15101272225) (lf 15101272225)) (lf 3391821))) (node (node (node (lf 4630683653) (lf 136348502523915) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 8043645207327418089526) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 1103500667773452336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960551) (lf 7453367399271520305184) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433735) (lf 1026926274868150283) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 9150566950839874437184) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843401) (lf 6125057697579801018376) (lf 1843401) (lf 1843401)) (node (lf 2007261) (lf 972868785957175334) (lf 2007261) (lf 2007261))) (node (node (lf 12416376981) (lf 1035953267949748324) (lf 12416376981) (lf 12416376981)) (node (lf 11437512784544503578646) (lf 1026943867054456918) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 6493920523659648335884) (lf 16711950553) (lf 16711950553)) (node (lf 3408169) (lf 8781623065464292442182) (lf 3408169) (lf 3408169))) (node (node (lf 8117414157133615939732) (lf 8412724189696705167388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926222913568) (lf 1103466581033435156) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731139018789) (lf 6051252713483388846100) (lf 57731139018789) (lf 57731139018789)) (lf 3342681))) (node (node (node (lf 319495) (lf 1035913683047514123) (lf 319495) (lf 319495)) (node (lf 6912532515) (lf 954863183674900534) (lf 6912532515) (lf 6912532515)) (node (lf 13490512069) (lf 1103500669249847366) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 999892586770808868) (lf 974899) (lf 974899))) (node (node (lf 1187981) (lf 1026930672914726923) (lf 1187981) (lf 1187981)) (node (lf 4228259887) (lf 954873079279550536) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 999890385868472328) (lf 14295916691) (lf 14295916691)) (node (lf 3350935) (lf 7305793455477668479024) (lf 3350935) (lf 3350935))) (node (node (lf 14564139169) (lf 6715389547731715719196) (lf 14564139169) (lf 14564139169)) (node (lf 7010591510958326464662) (lf 9150612001129799385178) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 7969687071156861091852) (lf 120410684874907) (lf 120410684874907)) (lf 3391797)) (node (node (lf 12819095707) (lf 819749697295401004) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1103472078725873686) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 882786897804951572) (lf 57731273252903) (lf 57731273252903)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3424627) (lf 548875) (lf 548875)) (node (lf 123708011454623) (lf 8265096202707324796972) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853827) (lf 1103489671583268896) (lf 117111478853827) (lf 117111478853827)) (node (lf 8121032807) (lf 999903580947726358) (lf 8121032807) (lf 8121032807))) (node (node (lf 1663115) (lf 1035922481624170540) (lf 1663115) (lf 1663115)) (node (lf 7046832165) (lf 1035927976967716918) (lf 7046832165) (lf 7046832165)) (node (lf 119860593516682) (lf 7305541231908302716936) (lf 119860593516682) (lf 119860593516682)) (node (lf 991351) (lf 7305703377987562766374) (lf 991351) (lf 991351))) (node (node (lf 1220629) (lf 123154362794070) (lf 1220629) (lf 1220629)) (node (lf 4362477613) (lf 9150620998433449492552) (lf 4362477613) (lf 4362477613)) (node (lf 48934106587207) (lf 101164197412872) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178773) (lf 111063023288394) (lf 3178773) (lf 3178773))) (node (node (lf 14698143899) (lf 8265006121918684200988) (lf 14698143899) (lf 14698143899)) (node (lf 103366039781530) (lf 1103473177297993736) (lf 103366039781530) (lf 103366039781530)) (node (lf 122610177917086) (lf 999890386136907788) (lf 122610177917086) (lf 122610177917086)) (lf 3195205))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 6644097059) (lf 8412724198492798189612) (lf 6644097059) (lf 6644097059)) (node (lf 56630687899719) (lf 134702523793446) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355938164155175485482) (lf 101165405372442) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647179) (lf 1035927978913873974) (lf 647179) (lf 647179)) (node (lf 26941055131685) (lf 954868681233039424) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695943) (lf 999881589775319048) (lf 1695943) (lf 1695943)) (node (lf 1693419988264484952) (lf 855775195645329446) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10256632915856606773254) (lf 1117012562409111563) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 9150593983432754987092) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 999910177078067208) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440925) (lf 1071961172301643838) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186389) (lf 9150539909450900865052) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575599) (lf 1103473177566429196) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 909804097522712588) (lf 7181475939) (lf 7181475939)) (lf 3539277))) (node (node (node (lf 11074084997) (lf 864776894657298443) (lf 11074084997) (lf 11074084997)) (node (lf 827429) (lf 7822320307239519846454) (lf 827429) (lf 827429)) (node (lf 1646665) (lf 134703463465030) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 122056528953376) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695919) (lf 1116998268757737479) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 9150593972437638709312) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159128375440) (lf 7453223270889304653832) (lf 123159128375440) (lf 123159128375440)) (node (lf 1810621) (lf 7969786166841337839658) (lf 1810621) (lf 1810621))) (node (node (lf 14563942551) (lf 1117018059967332363) (lf 14563942551) (lf 14563942551)) (node (lf 105015777091751) (lf 1035953265466703958) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 7305577262904345001996) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 999917878088761418) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 1026906484061798428) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1103475377126588436) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134550210374361710628) (lf 7969714097152671875092) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3473755))) (node (node (node (lf 1368199) (lf 1116978477548142603) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1026920777310191670) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 1103500669518282826) (lf 13490512009) (lf 13490512009)) (node (lf 1666396739890462770) (lf 7453277329477995986980) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879587985) (lf 109958276907019) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 1026930672914841672) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 7453250292487068925960) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 7969903263730184568880) (lf 3383707) (lf 3383707))) (node (node (lf 972878685320429716) (lf 8412490002516081475612) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076653869361651826838) (lf 8486529217773582450784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990912328639266970) (lf 6125039685380314759180) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522869)) (node (node (lf 14966841503) (lf 864785692227010604) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 1103500666028621846) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 999917874464882708) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359079)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 106113677893777) (lf 9150539918246993887276) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111478853765) (lf 134705073881120) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258185) (lf 999917874599100438) (lf 7047258185) (lf 7047258185))) (node (node (lf 80999653353768227677749252) (lf 1116987273641295883) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1333122667527847972) (lf 900825484362317888) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 5033730061) (lf 5682263782215928414216) (lf 5033730061) (lf 5033730061)) (node (lf 974951) (lf 792724800862027814) (lf 974951) (lf 974951))) (node (node (lf 5704491029) (lf 126452897726550) (lf 5704491029) (lf 5704491029)) (node (lf 11879702701) (lf 1026937269984608340) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419557713788998) (lf 855758702970912776) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211543) (lf 130856783380590) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 9150449837458353291292) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548445) (lf 1103489669972656136) (lf 1548445) (lf 1548445)) (node (lf 23623114784) (lf 765688909446594572) (lf 23623114784) (lf 23623114784)) (lf 3260743))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 8486529189186280128556) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1103500667102363686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742765) (lf 6494001599448057430048) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187975) (lf 1116992772475125814) (lf 1187975) (lf 1187975)) (node (lf 59926672416805) (lf 1026926274868330560) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972619) (lf 6051252706886319079432) (lf 14966972619) (lf 14966972619)) (node (lf 136905775325369) (lf 7453376409769309945894) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84023517546408279781031942) (lf 1035951068658057312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 20669939748) (lf 1035944469642133588) (lf 20669939748) (lf 20669939748)) (node (lf 123709622493385) (lf 122054918340616) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178785) (lf 999917877686108228) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638229) (lf 1035913683047989276) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819292335) (lf 1103489670241091596) (lf 12819292335) (lf 12819292335)) (node (lf 15504023779) (lf 122055186776076) (lf 15504023779) (lf 15504023779)) (lf 3473749))) (node (node (node (lf 13221601413) (lf 954848891969896476) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 8486403093894271664182) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 134706147819630) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407076245678) (lf 7305658340891777351716) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731789) (lf 954873077803057159) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 1035933474525855808) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933443) (lf 6272640657369000624136) (lf 5704933443) (lf 5704933443)) (node (lf 25636552766) (lf 999910179359768618) (lf 25636552766) (lf 25636552766))) (node (node (lf 10805747849) (lf 126453166194790) (lf 10805747849) (lf 10805747849)) (node (lf 135802102669479) (lf 1117019159478976598) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558295504352788506) (lf 666609717644263436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375405) (lf 1071975465952804952) (lf 3375405) (lf 3375405))) (node (node (lf 2080595991) (lf 1116978477548781596) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171361) (lf 1103489670777962516) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099008066820260036) (lf 828753600833699860) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375457))) (node (node (node (lf 9740205138888510980100) (lf 864785690750451723) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 8265123229802647207990) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502109321) (lf 134705074339928) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007219) (lf 891813892295540772) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 116554004594699) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 8412697192288196706376) (lf 11879702699) (lf 11879702699)) (node (lf 12544182333624451366932) (lf 7010555456314998652936) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260681) (lf 891817192172601406) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 7084369465202851627036) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 9150621011627589025888) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 6125057699778824273932) (lf 14832853149) (lf 14832853149)) (lf 3522871)) (node (node (lf 53330676293663) (lf 8486367059599694495788) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 1103472078994309146) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 6125057705276382412822) (lf 131407143526567) (lf 131407143526567)) (lf 3539303)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 1035922479141011500) (lf 15101075617) (lf 15101075617)) (node (lf 954873085387358340) (lf 134702523777060) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076801099) (lf 6125039693076896153626) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 702640716170477700) (lf 954863185621057590) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 10994466657705893576714) (lf 8486403099391829803072) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 182526178574348) (lf 828743704423596040) (lf 182526178574348) (lf 182526178574348)) (node (lf 7986798647) (lf 909828290939273254) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408787) (lf 136348502523990) (lf 14295408787) (lf 14295408787)) (node (lf 11879686289) (lf 8265123246295321624660) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 999906878543134728) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 882809987549134910) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305635348) (lf 8486403079600620503068) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 134705073684488) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 792710507210866700) (lf 123710025179297) (lf 123710025179297)) (lf 3457353))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 9150620983040286703660) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 1103492970789290026) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941733) (lf 747685506053357600) (lf 1941733) (lf 1941733))) (node (node (lf 1302667) (lf 105558888153099) (lf 1302667) (lf 1302667)) (node (lf 11068532859376786292772) (lf 8265123235300205346880) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040845519) (lf 7010483398720960593928) (lf 16040845519) (lf 16040845519)) (node (lf 1121531563521802424) (lf 7969903258232626429990) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 100615985488019) (lf 1117015861950873696) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 1026940568519524438) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 5903624713299868942348) (lf 14564368585) (lf 14564368585)) (node (lf 3211559) (lf 909835983359918150) (lf 3211559) (lf 3211559))) (node (node (lf 103914386137229) (lf 8412697168098940895260) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356162593) (lf 134705073717260) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 6125012668180596998164) (lf 15504007331) (lf 15504007331)) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 981870486713761803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125355399856260) (lf 8043735279319965663286) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166948361) (lf 1103500669115629636) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941681) (lf 747687705076613156) (lf 1941681) (lf 1941681))) (node (node (lf 3288604689) (lf 981894675969933323) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 8043735289215570313288) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 7231871349203642138632) (lf 5839151123) (lf 5839151123)) (node (lf 3260675) (lf 122058140155952) (lf 3260675) (lf 3260675))) (node (node (lf 14563844233) (lf 136347495776263) (lf 14563844233) (lf 14563844233)) (node (lf 100617327796375) (lf 1008926170412744794) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 6272586616372495335436) (lf 121510733439179) (lf 121510733439179)) (lf 3506477)) (node (node (lf 10805829783) (lf 8043600165833586163756) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305052832) (lf 134705073782804) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1099008066820014244) (lf 792714905257377812) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3514795))) (node (node (node (lf 1138699) (lf 94563771711499) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 9150566945342316298294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107553867) (lf 134706147213416) (lf 6107553867) (lf 6107553867)) (node (lf 1859795) (lf 882795693897973796) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 1026937269984591883) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 8412724213885960978504) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 7969786148149640167432) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244301) (lf 122058945527876) (lf 3244301) (lf 3244301))) (node (node (lf 10404368998033136959498) (lf 8043600157037493141532) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685041819) (lf 1117018059967381604) (lf 12685041819) (lf 12685041819)) (node (lf 1008927827197329564) (lf 7453223273088327909388) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3350935)) (node (node (lf 10625612834976808796176) (lf 900814489246040108) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1613893) (lf 1103489671180615706) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 7305658333195195957270) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3441003))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 9150485875051465343020) (lf 123705863954589) (lf 123705863954589)) (node (lf 6778691653) (lf 1103473178908606496) (lf 6778691653) (lf 6778691653)) (node (lf 66527500755045) (lf 972878684648833046) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 1035922479140667399) (lf 1155211) (lf 1155211)) (node (lf 7046832167) (lf 8486529194683838267446) (lf 7046832167) (lf 7046832167)) (node (lf 120410416439491) (lf 6493884492663606050824) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007269) (lf 122056797388836) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 1117009263874179083) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 1026930673317609544) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 891813890416492552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 108864000032838) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 7379562406379015110684) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466222563498) (lf 1103466580228128776) (lf 104466222563498) (lf 104466222563498)) (node (lf 123160269373598) (lf 828753600296828940) (lf 123160269373598) (lf 123160269373598)) (lf 3522881))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 8486484153190006341676) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 134705073913892) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535475754) (lf 7453250302382673575962) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 253969) (lf 1008906381149601846) (lf 253969) (lf 253969)) (node (lf 11611234467) (lf 8265096213702441074752) (lf 11611234467) (lf 11611234467)) (node (lf 7449731147) (lf 6051207670890045292552) (lf 7449731147) (lf 7449731147)) (node (lf 136356019617974) (lf 7305766428382346068006) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 954848892909928580) (lf 1035947767908483083) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 417827) (lf 8412724220483030745172) (lf 417827) (lf 417827)) (node (lf 66526426882121) (lf 891787499989942280) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293467) (lf 999917877283455038) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397517) (lf 8412670146501176623132) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228309039) (lf 1103466580496564236) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764448) (lf 7453367388276404027404) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440973))) (node (node (node (lf 4630814725) (lf 774704900767711243) (lf 4630814725) (lf 4630814725)) (node (lf 6778298403) (lf 8265006136212335362102) (lf 6778298403) (lf 6778298403)) (node (lf 1035937878814244998) (lf 134705074012208) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449960527) (lf 999907979665391648) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695879) (lf 1026926277485690944) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 8412724209487914467392) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101141137) (lf 6493992579054663139336) (lf 15101141137) (lf 15101141137)) (node (lf 2007229) (lf 122056931606566) (lf 2007229) (lf 2007229))) (node (node (lf 14563860629) (lf 125351439925259) (lf 14563860629) (lf 14563860629)) (node (lf 11437512780695877238806) (lf 1035951066443415638) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885001) (lf 828743704692031500) (lf 16711885001) (lf 16711885001)) (node (lf 3457321) (lf 122059079090246) (lf 3457321) (lf 3457321))) (node (node (lf 8117414157133615939724) (lf 1008892085552283676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421881) (lf 1103469879568367636) (lf 106115691421881) (lf 106115691421881)) (node (lf 59930162274341) (lf 6125039689778361270292) (lf 59930162274341) (lf 59930162274341)) (lf 3359067))) (node (node (node (lf 581639) (lf 1035913685531148316) (lf 581639) (lf 581639)) (node (lf 6912598055) (lf 9150539923744552026166) (lf 6912598055) (lf 6912598055)) (node (lf 119310502125765) (lf 134705074192454) (lf 119310502125765) (lf 119310502125765)) (node (lf 811091) (lf 765702103586127908) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 1035937874518523976) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 9150539933640156676168) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 747672311913824264) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 7969885249331675054128) (lf 3449251) (lf 3449251))) (node (node (lf 14564139145) (lf 7379472334386467536924) (lf 14564139145) (lf 14564139145)) (node (lf 9076653869361651925158) (lf 1035947768177016922) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867210) (lf 693631315408535564) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424565)) (node (node (lf 14966579355) (lf 9150404810258172526636) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 1103473178237517846) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 7969885233938512265236) (lf 61029808365607) (lf 61029808365607)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 10805813393) (lf 8412670155297269645356) (lf 10805813393) (lf 10805813393)) (node (lf 125907571876035) (lf 1103490771094913056) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274569) (lf 855766399552307222) (lf 7047274569) (lf 7047274569))) (node (node (lf 1155085) (lf 94565113888775) (lf 1155085) (lf 1155085)) (node (lf 7046733833) (lf 9150620988537844842550) (lf 7046733833) (lf 7046733833)) (node (lf 119860392116362) (lf 999876092217098248) (lf 119860392116362) (lf 119860392116362)) (node (lf 8121147495) (lf 7453277330577507614758) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946329107) (lf 123151745466379) (lf 1946329107) (lf 1946329107)) (node (lf 35737416605713) (lf 1117002666804592712) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106587159) (lf 7231979435594699227144) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195157) (lf 122060287705176) (lf 3195157) (lf 3195157))) (node (node (lf 14698111123) (lf 8412580074508629049372) (lf 14698111123) (lf 14698111123)) (node (lf 104465551409306) (lf 1103475376321282056) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843297) (lf 747674510937079820) (lf 1843297) (lf 1843297)) (lf 3162439))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 8486511174787770613804) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 1103489671985922086) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941613) (lf 999907979262738458) (lf 1941613) (lf 1941613))) (node (node (lf 647199) (lf 1035927979182309430) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 9150539929242110165056) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827023) (lf 675614717875765256) (lf 1827023) (lf 1827023)) (node (lf 206716307161192) (lf 8781505954281794551846) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256777031044682629126) (lf 1117012563684425818) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 8486529211176512684116) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 909801898499457032) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473693) (lf 7969885260326791331908) (lf 3473693) (lf 3473693))) (node (node (lf 121506572230805) (lf 981870486714236956) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575583) (lf 1103475376589717516) (lf 12953575583) (lf 12953575583)) (node (lf 6778806339) (lf 8781559983183671934988) (lf 6778806339) (lf 6778806339)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 900805696441352220) (lf 13221568645) (lf 13221568645)) (node (lf 3020201989) (lf 900819986804178998) (lf 3020201989) (lf 3020201989)) (node (lf 48933166964805) (lf 134704671424600) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503516619794991923246) (lf 1071944679627227168) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7600842271574581133446) (lf 1116998269764829248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577741) (lf 8486529200181396406336) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 7969732104954111623176) (lf 1728595) (lf 1728595)) (node (lf 134156258083004) (lf 792726999885283370) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 12416376969) (lf 1117018061242564708) (lf 12416376969) (lf 12416376969)) (node (lf 105015777091735) (lf 125351439925334) (lf 105015777091735) (lf 105015777091735)) (node (lf 190221619183690) (lf 7453151215494289850380) (lf 190221619183690) (lf 190221619183690)) (node (lf 3244331) (lf 122059347525706) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 9150611967044938924060) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 1103478675661520916) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134568224772871192612) (lf 999887088138846228) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3490139))) (node (node (node (lf 1630343) (lf 1116978478823964700) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 1035927976699150390) (lf 100617059360931) (lf 100617059360931)) (node (lf 119310502125705) (lf 134705074225226) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023669) (lf 7969786163542802956324) (lf 2023669) (lf 2023669))) (node (node (lf 1319057) (lf 1117002667811340360) (lf 1319057) (lf 1319057)) (node (lf 4228243495) (lf 1035937872303800392) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 999892584891760648) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 999917876343930928) (lf 3178761) (lf 3178761))) (node (node (lf 972878684649324680) (lf 8486276978811053899804) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076653868811560468630) (lf 1026943867457142880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 7231844329804901122060) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359031)) (node (node (lf 8191210140627843104918) (lf 8043645201829859950636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 134705073799190) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 972858890352525332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408231)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 981879282807259180) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 134700912672800) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032777) (lf 972859989864153110) (lf 8121032777) (lf 8121032777))) (node (node (lf 95118293082253) (lf 1116987274916986924) (lf 95118293082253) (lf 95118293082253)) (node (lf 1333122666856742920) (lf 8043681241621995257920) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 7315431437) (lf 5903624711100845686792) (lf 7315431437) (lf 7315431437)) (node (lf 974935) (lf 855785095410728998) (lf 974935) (lf 974935))) (node (node (lf 5704425477) (lf 126450683002891) (lf 5704425477) (lf 5704425477)) (node (lf 12953460911) (lf 1035944469373567060) (lf 12953460911) (lf 12953460911)) (node (lf 12618104419557713788950) (lf 7305793433487435923464) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227927) (lf 130854232637544) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 7822320292945868685340) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 1103490769484300296) (lf 12953559213) (lf 12953559213)) (node (lf 193520556769312) (lf 7305703363693911605260) (lf 193520556769312) (lf 193520556769312)) (lf 3293511))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 1026915280154820652) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 134701315325990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893029) (lf 828753601639006240) (lf 893029) (lf 893029))) (node (node (lf 1302673) (lf 900825487650652224) (lf 1302673) (lf 1302673)) (node (lf 59926672416781) (lf 1035933474257289280) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714443) (lf 6125039683181291503624) (lf 16040714443) (lf 16040714443)) (node (lf 136905708437720) (lf 7969885243834116915238) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10671546515) (lf 1035951066443415563) (lf 10671546515) (lf 10671546515)) (node (lf 20669939732) (lf 9150621005030519259220) (lf 20669939732) (lf 20669939732)) (node (lf 136904298930389) (lf 1071931485487693832) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211553) (lf 972885278631592004) (lf 3211553) (lf 3211553))) (node (node (lf 121506840682645) (lf 85769021210652) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819292319) (lf 1103490769752735756) (lf 12819292319) (lf 12819292319)) (node (lf 15369789635) (lf 1071933684510949388) (lf 15369789635) (lf 15369789635)) (lf 3490133))) (node (node (node (lf 11074183301) (lf 954848888546885643) (lf 11074183301) (lf 11074183301)) (node (lf 94569074278532) (lf 900819988146356278) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964745) (lf 1103500668712976446) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958125) (lf 7453232293481722200100) (lf 1958125) (lf 1958125))) (node (node (lf 3288473613) (lf 954873081225707592) (lf 3288473613) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 9150620994035402981440) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933395) (lf 6494001586253917896712) (lf 5704933395) (lf 5704933395)) (node (lf 25636487230) (lf 909820590197129258) (lf 25636487230) (lf 25636487230))) (node (node (lf 12416458901) (lf 1117019160485757030) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669463) (lf 136347495776342) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558295504352788506) (lf 8781316788803793485836) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391789) (lf 130856782774376) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 7379517379178834346028) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 1103490770289606676) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820260004) (lf 7305658332095684329492) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3408225))) (node (node (node (lf 13490004101) (lf 900814492534374444) (lf 13490004101) (lf 13490004101)) (node (lf 1035923583015338118) (lf 8412697182392592056374) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270217) (lf 134704670769240) (lf 14564270217) (lf 14564270217)) (node (lf 2023651) (lf 972878685588357156) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 981901273039798283) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 8486484168583169130568) (lf 11879702695) (lf 11879702695)) (node (lf 1531270608053633044) (lf 7231916385199915925512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326217) (lf 122058542874686) (lf 3326217) (lf 3326217))) (node (node (lf 10404098780955983101962) (lf 7379517370382741323804) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711688377) (lf 1117015860944126048) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 6272631652368769122316) (lf 15101305045) (lf 15101305045)) (lf 3244351)) (node (node (lf 53328528777233) (lf 864785693569187884) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 1103473178505953306) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 738672809240461334) (lf 135805726941351) (lf 135805726941351)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 123708011454609) (lf 94565114232876) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026930679425286276) (lf 1103489671851704356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076801067) (lf 7231844337501482516506) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 774698310208405636) (lf 954863182198259723) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90068884478223274941366282) (lf 900825485704495168) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495254454881517580) (lf 7305577260705321746440) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 7986667575) (lf 972878685722574886) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 136347495612427) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460881) (lf 8412697198885266473044) (lf 12953460881) (lf 12953460881)) (node (lf 48934106603593) (lf 882780300735184904) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 7969885257028256448574) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305635340) (lf 900805694495195164) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356211759) (lf 134699302060040) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321377) (lf 972878683977744396) (lf 15101321377) (lf 15101321377)) (lf 3195211))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 1116987273641803820) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 1103500667370799146) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941677) (lf 792721502327144480) (lf 1941677) (lf 1941677))) (node (node (lf 1433739) (lf 981890277923356683) (lf 1433739) (lf 1433739)) (node (lf 11068532859376786292748) (lf 8412697187890150195264) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101190345) (lf 7231844327605877866504) (lf 15101190345) (lf 15101190345)) (node (lf 136905573990584) (lf 909818391173873702) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 819742003734659206) (lf 1117015860944044043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 30239992635415) (lf 1035947767908483158) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885013) (lf 6051198665889813790732) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 8781560015069509140550) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 8486484144393913319452) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926223028272) (lf 134699570495500) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 7231817312605183361044) (lf 1876069) (lf 1876069)) (lf 3424599))) (node (node (node (lf 1105927) (lf 1008892084880637963) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 8265096208204882935862) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 134705074176068) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973843120) (lf 8781397866791225835556) (lf 15973843120) (lf 15973843120))) (node (node (lf 9731940489) (lf 1008916276754251848) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 8265096218100487585864) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 7305658325498614562824) (lf 6107586627) (lf 6107586627)) (node (lf 3285391) (lf 101166881767472) (lf 3285391) (lf 3285391))) (node (node (lf 14564139157) (lf 136348502524010) (lf 14564139157) (lf 14564139157)) (node (lf 105015642742935) (lf 9150593986731289870426) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733373595) (lf 7231817308207136849932) (lf 121510733373595) (lf 121510733373595)) (lf 3522861)) (node (node (lf 12819112095) (lf 8264961094718503436332) (lf 12819112095) (lf 12819112095)) (node (lf 869298094524989600) (lf 134700107366420) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1892455) (lf 122058139926548) (lf 1892455) (lf 1892455)) (lf 3539297))) (node (node (node (lf 106507) (lf 981879282806915083) (lf 106507) (lf 106507)) (node (lf 3288653861) (lf 8412724203990356328502) (lf 3288653861) (lf 3288653861)) (node (lf 7181295691) (lf 5460866824533992112136) (lf 7181295691) (lf 7181295691)) (node (lf 1859763) (lf 891802893152731172) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 1035944471588290644) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 8486511190180933402696) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 999895883426693128) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 107764488405060) (lf 3293453) (lf 3293453))) (node (node (lf 87421711769747) (lf 8412535038512355262492) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684976283) (lf 1117019159479009382) (lf 12684976283) (lf 12684976283)) (node (lf 123710025195727) (lf 7969732107153134878732) (lf 123710025195727) (lf 123710025195727)) (lf 3408193)) (node (node (lf 10625756950164884652048) (lf 8265042159511796252716) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6778560579) (lf 1103492969715548186) (lf 6778560579) (lf 6778560579)) (node (lf 1071983720075411622) (lf 999890386807996438) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457387))))) (node (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 12953329823) (lf 954857684774584364) (lf 12953329823) (lf 12953329823)) (node (lf 55531042021381) (lf 134702523744288) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273498697) (lf 122058139942934) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 1035922481355735084) (lf 1269899) (lf 1269899)) (node (lf 7046750217) (lf 1026920777712959542) (lf 7046750217) (lf 7046750217)) (node (lf 981897982089117834) (lf 7010393326728413020168) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007253) (lf 828755801064947750) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 9150611991234194735176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 972878683709308936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 1071965575314260038) (lf 3293455) (lf 3293455))) (node (node (lf 14698127515) (lf 864776896133988380) (lf 14698127515) (lf 14698127515)) (node (lf 104466222563482) (lf 1103469878763061256) (lf 104466222563482) (lf 104466222563482)) (node (lf 1008928926708908190) (lf 7305658327697637818380) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 981879283881033772) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 134701181108260) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355938164705535279146) (lf 972878684917268506) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 253963) (lf 1008906378532012043) (lf 253963) (lf 253963)) (node (lf 783720904639398026) (lf 8412670166292385923136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 7305586267904576503816) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7969849215037097885734) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 119853881704459) (lf 1237015) (lf 1237015)) (node (lf 417811) (lf 8486511196778003169364) (lf 417811) (lf 417811)) (node (lf 53332287332425) (lf 8781541966586139164680) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375389) (lf 972881980096708670) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682651) (lf 8486457122796149047324) (lf 121506840682651) (lf 121506840682651)) (node (lf 11732417495893667069982) (lf 1103469879031496716) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 891789699013197836) (lf 1859683) (lf 1859683)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 819740903148535836) (lf 9463472261) (lf 9463472261)) (node (lf 368677) (lf 8412580088802280210486) (lf 368677) (lf 368677)) (node (lf 1035941177416278150) (lf 134701986414640) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449960495) (lf 891800694129475616) (lf 7449960495) (lf 7449960495))) (node (node (lf 1433759) (lf 1035933476472012864) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 8486511185782886891584) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646737) (lf 828752500516749320) (lf 1646737) (lf 1646737)) (node (lf 1941725) (lf 1071978768245833766) (lf 1941725) (lf 1941725))) (node (node (lf 10805764233) (lf 125353654567012) (lf 10805764233) (lf 10805764233)) (node (lf 101717107957927) (lf 123152416637014) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454554312) (lf 7010429357724455305228) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522857) (lf 1071978770393317446) (lf 3522857) (lf 3522857))) (node (node (lf 8117414155484147122316) (lf 9150593952646429409308) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691421873) (lf 1103472078591655956) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134568226422340206660) (lf 7231844334202947633172) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3391835))) (node (node (node (lf 1122439) (lf 85769020735499) (lf 1122439) (lf 1122439)) (node (lf 6912663591) (lf 981884780365398070) (lf 6912663591) (lf 6912663591)) (node (lf 110514274869385) (lf 134703462809670) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 828759099465662500) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 1035937872303685643) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 981894675970048072) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 8781397851398063046664) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 999907980739133488) (lf 3514795) (lf 3514795))) (node (node (lf 828750302433935496) (lf 7822194192156302082076) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651925142) (lf 9150621008329054142554) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867162) (lf 8781343810401557757964) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473717)) (node (node (lf 12819095703) (lf 7379562415175108132908) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 134702523662358) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 999907978860085268) (lf 56631493189671) (lf 56631493189671)) (lf 3506533)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 12953329821) (lf 8486457131592242069548) (lf 12953329821) (lf 12953329821)) (node (lf 125908377182403) (lf 1103492970118201376) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738633) (lf 999907978994302998) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1946263557) (lf 94565113888779) (lf 1946263557) (lf 1946263557)) (node (lf 7046832137) (lf 1116992771199942710) (lf 7046832137) (lf 7046832137)) (node (lf 981897982089117834) (lf 630578721601978376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147479) (lf 7969786164642314584102) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704425491) (lf 123154631229526) (lf 5704425491) (lf 5704425491)) (node (lf 11215908654132681342992) (lf 981901273039814740) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106488855) (lf 7453340364479616499720) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 118759604682840) (lf 3227925) (lf 3227925))) (node (node (lf 8043492070650799079562) (lf 8486367050803601473564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581245) (lf 134702523547656) (lf 1581245) (lf 1581245)) (node (lf 23623114840) (lf 7453250294686092181516) (lf 23623114840) (lf 23623114840)) (lf 3211591))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 1008900881645305900) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 1103490771497566246) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742821) (lf 6125057710773940551712) (lf 7315742821) (lf 7315742821))) (node (node (lf 81605370723245044590002182) (lf 100064887128118) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 981890277923536960) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958095) (lf 5903651732698609958920) (lf 1958095) (lf 1958095)) (node (lf 206716307161176) (lf 7305793449980110340134) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256777044238822162438) (lf 1026943869403299936) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466531) (lf 1026937270387376212) (lf 1466531) (lf 1466531)) (node (lf 12691792317210438565960) (lf 999917873659576328) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3490077) (lf 999907982081310788) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230797) (lf 1008892084881113116) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691372719) (lf 134702523580428) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806307) (lf 999917873928011788) (lf 6778806307) (lf 6778806307)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 900805692213133323) (lf 10000375941) (lf 10000375941)) (node (lf 6778363941) (lf 8265042165009354391606) (lf 6778363941) (lf 6778363941)) (node (lf 57729259987013) (lf 16443490488) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911055) (lf 6494001601647080685604) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 1116998268757737483) (lf 1187857) (lf 1187857)) (node (lf 103915460010125) (lf 1026926275271098432) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 999889286356828168) (lf 5839167571) (lf 5839167571)) (node (lf 25636552814) (lf 122058140106794) (lf 25636552814) (lf 25636552814))) (node (node (lf 14563860617) (lf 126452897759334) (lf 14563860617) (lf 14563860617)) (node (lf 135802505339063) (lf 1117018059967332438) (lf 135802505339063) (lf 135802505339063)) (node (lf 190221619183642) (lf 7969660049559096819724) (lf 190221619183642) (lf 190221619183642)) (node (lf 3260715) (lf 1071967769371410506) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 1035913683316555804) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 134702523645972) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134568226422339960868) (lf 738671709728833556) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3539291))) (node (node (node (lf 1122313) (lf 819749699241558060) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 100062672371766) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270277) (lf 134703731245130) (lf 14564270277) (lf 14564270277)) (node (lf 2007267) (lf 792723701350400036) (lf 2007267) (lf 2007267))) (node (node (lf 1450129) (lf 1117002668079775816) (lf 1450129) (lf 1450129)) (node (lf 7449468967) (lf 109958277021768) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522516036) (lf 765686710423339016) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211529) (lf 972874283515314224) (lf 3211529) (lf 3211529))) (node (node (lf 972878685320429704) (lf 774704904928591900) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953526455) (lf 9150612004428334268512) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 7305631306099873546252) (lf 15101305051) (lf 15101305051)) (lf 3408183)) (node (node (lf 1318945) (lf 8265006130714777223212) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 134700241584150) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 122055723646996) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 1008900880974135340) (lf 12953329809) (lf 12953329809)) (node (lf 125908377182341) (lf 1103473179177041956) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196222757368004680) (lf 122055857864726) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 95118293049477) (lf 864791188308672523) (lf 95118293049477) (lf 95118293049477)) (node (lf 1333122667527831560) (lf 8265042170506912530496) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 182526178574404) (lf 6124985639985762959368) (lf 182526178574404) (lf 182526178574404)) (node (lf 974903) (lf 882806693175001126) (lf 974903) (lf 974903))) (node (node (lf 10182981046450943836164) (lf 7114244107) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 116555346788436) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419007622332438) (lf 7453367386077380771848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277079) (lf 7305793463174249873470) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 900805693153017884) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 1103492968507588616) (lf 12953559197) (lf 12953559197)) (node (lf 15101321437) (lf 7453277316283856453644) (lf 15101321437) (lf 15101321437)) (lf 3342663))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 9150611975841031946284) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 1103512761730449446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693613) (lf 7305658338692754096160) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433745) (lf 954868679756480523) (lf 1433745) (lf 1433745)) (node (lf 59926403915789) (lf 105560230510656) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 6272613635771236352008) (lf 14966972615) (lf 14966972615)) (node (lf 136905708437688) (lf 999907980068044838) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12282159251) (lf 123154362876000) (lf 12282159251) (lf 12282159251)) (node (lf 169328146415636) (lf 1117009263874359380) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101272277) (lf 5534689831825006821388) (lf 15101272277) (lf 15101272277)) (node (lf 3244321) (lf 122058944872516) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638221) (lf 1116978477548617756) (lf 103914654638221) (lf 103914654638221)) (node (lf 864796144030826654) (lf 1103492968776024076) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 999881590580625428) (lf 15369789603) (lf 15369789603)) (lf 3539285))) (node (node (node (lf 13221666949) (lf 85770967367708) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642914) (lf 9150485880549023481910) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259986953) (lf 134702925938750) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960177) (lf 7969741127546529169444) (lf 16040960177) (lf 16040960177))) (node (node (lf 2214731785) (lf 109960223178824) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486540) (lf 1116998268758081600) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 828753600028393480) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 882806693846089776) (lf 3195139) (lf 3195139))) (node (node (lf 14563942549) (lf 1117019159478976523) (lf 14563942549) (lf 14563942549)) (node (lf 105015642841255) (lf 8412724223781565628506) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350227) (lf 6051225687487578062860) (lf 122610379350227) (lf 122610379350227)) (lf 3440941)) (node (node (lf 4228112407) (lf 7822239236948668891180) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305118384) (lf 1103492969312894996) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1099004218327990436) (lf 999890386673778708) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440993))) (node (node (node (lf 13490069641) (lf 954857684640038923) (lf 13490069641) (lf 13490069641)) (node (lf 1035927981061849222) (lf 8486484158687564480566) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972888033719779464) (lf 1103512765085892696) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023635) (lf 122058140057636) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 1008922873824018516) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 981894677043822664) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522401300) (lf 7305703361494888349704) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178765) (lf 104465953521726) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 7822239228152575868956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 1035953265735155812) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 6493992581253686394892) (lf 15101304989) (lf 15101304989)) (lf 3277119)) (node (node (lf 53330676293661) (lf 9150449846254446313516) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 1103475377529241626) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 828753600967917590) (lf 131407143297191) (lf 131407143297191)) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 1116987273641639980) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670170696942895236) (lf 1103490771363348516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 7305631313796454940698) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 774704907479523466) (lf 100064618528822) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 10994736874783114616842) (lf 9150485886046581620800) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 182526178525196) (lf 7969660047360073564168) (lf 182526178525196) (lf 182526178525196)) (node (lf 16712130791) (lf 122058140074022) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295474325) (lf 136348770959446) (lf 14295474325) (lf 14295474325)) (node (lf 864788446912544912) (lf 8486484175180238897236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 7453376393276635529224) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 999907981678657598) (lf 3195163) (lf 3195163))) (node (node (lf 1279038238836817932) (lf 9150485866255372320796) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592311) (lf 1103512759717183496) (lf 4362592311) (lf 4362592311)) (node (lf 15101305049) (lf 101164465848332) (lf 15101305049) (lf 15101305049)) (lf 3342667))) (node (node (node (lf 4630618117) (lf 116557292929035) (lf 4630618117) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 7379562420672666271798) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 134701583761450) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906676909) (lf 882806692772347936) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695883) (lf 1008911878707740736) (lf 1695883) (lf 1695883)) (node (lf 11068532857727317475340) (lf 8486484164185122619456) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695945) (lf 999887087333539848) (lf 1695945) (lf 1695945)) (node (lf 3113068) (lf 8781559997477323096102) (lf 3113068) (lf 3113068))) (node (node (lf 10805764245) (lf 1117015862219309152) (lf 10805764245) (lf 10805764245)) (node (lf 34638307581975) (lf 119853881704534) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930377) (lf 6124985642184786214924) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260711) (lf 999917877820325958) (lf 3260711) (lf 3260711))) (node (node (lf 6936696433977169445004) (lf 981870487788011548) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926223028256) (lf 1103512759985618956) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930430971973) (lf 7305604288900155785236) (lf 59930430971973) (lf 59930430971973)) (lf 3490135))) (node (node (node (lf 73735) (lf 1026906483658555403) (lf 73735) (lf 73735)) (node (lf 125355869642884) (lf 8412670160794827784246) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745161) (lf 134703328591940) (lf 57730333745161) (lf 57730333745161)) (node (lf 974947) (lf 7453250307880231714852) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 1008916274136809483) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 8412670170690432434248) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 7453232278088559411208) (lf 14698586323) (lf 14698586323)) (node (lf 3293443) (lf 7305766433879904206896) (lf 3293443) (lf 3293443))) (node (node (lf 12416458889) (lf 136347495776267) (lf 12416458889) (lf 12416458889)) (node (lf 135802505322647) (lf 8486529214475047567450) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 7305604284502109274124) (lf 122610245066907) (lf 122610245066907)) (lf 3309873)) (node (node (lf 14966595743) (lf 8412535047308448284716) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1103512760522489876) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 101165002719252) (lf 61029942616135) (lf 61029942616135)) (lf 3375461))) (node (node (node (lf 221195) (lf 1008900880973791243) (lf 221195) (lf 221195)) (node (lf 2617548809) (lf 8486511180285328752694) (lf 2617548809) (lf 2617548809)) (node (lf 7181262915) (lf 5682227753418909384712) (lf 7181262915) (lf 7181262915)) (node (lf 1728691) (lf 999910178957115428) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 1035944469373550603) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 1008916274808094792) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 792708308187611144) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 909835988728627270) (lf 3162383) (lf 3162383))) (node (node (lf 10671595675) (lf 8486322014807327686684) (lf 10671595675) (lf 10671595675)) (node (lf 12819259563) (lf 1103458883646619656) (lf 12819259563) (lf 12819259563)) (node (lf 123710025195679) (lf 999889286625263628) (lf 123710025195679) (lf 123710025195679)) (lf 3440961)) (node (node (lf 10625756967207516225552) (lf 8412616112101741101100) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5704851525) (lf 1103500666297057306) (lf 5704851525) (lf 5704851525)) (node (lf 1108012517094375590) (lf 747680008495218710) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506539))))) (node (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 15100813471) (lf 8043735273822407524396) (lf 15100813471) (lf 15100813471)) (node (lf 97926681115941660810297348) (lf 1103486373048336416) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274597) (lf 101165136936982) (lf 7047274597) (lf 7047274597))) (node (node (lf 1400971) (lf 1035922479140667403) (lf 1400971) (lf 1400971)) (node (lf 3288637449) (lf 9150611981338590085174) (lf 3288637449) (lf 3288637449)) (node (lf 113263322349706) (lf 7231754255613330292744) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023543) (lf 828759099599880230) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 119852807929867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 1035937872572366920) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 122058139828232) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326223) (lf 972888582535184458) (lf 3326223) (lf 3326223))) (node (node (lf 10671579283) (lf 8043645193033766928412) (lf 10671579283) (lf 10671579283)) (node (lf 104466222497946) (lf 1103472077786349576) (lf 104466222497946) (lf 104466222497946)) (node (lf 123160269275294) (lf 7453232280287582666764) (lf 123160269275294) (lf 123160269275294)) (lf 3178821))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 3422871587) (lf 9150566939844758159404) (lf 3422871587) (lf 3422871587)) (node (lf 56630151028807) (lf 1103512761596231716) (lf 56630151028807) (lf 56630151028807)) (node (lf 13355929156955920744490) (lf 122058139975706) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 385035) (lf 1008906381418037302) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 8486457142587358347328) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 7969669054559328321544) (lf 1695947) (lf 1695947)) (node (lf 66528440295513) (lf 999903582021468198) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 47832447049751) (lf 1117012563415990362) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499315) (lf 1008922871877861460) (lf 1499315) (lf 1499315)) (node (lf 66526963769429) (lf 7969903241739952013320) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391773) (lf 122058542219326) (lf 3391773) (lf 3391773))) (node (node (lf 86322065875085) (lf 954848890023739420) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575607) (lf 1103472078054785036) (lf 12953575607) (lf 12953575607)) (node (lf 6913040483) (lf 999910177346502668) (lf 6913040483) (lf 6913040483)) (lf 3490125))) (node (node (node (lf 10000343173) (lf 819740897712504843) (lf 10000343173) (lf 10000343173)) (node (lf 6778363941) (lf 8486367065097252634678) (lf 6778363941) (lf 6778363941)) (node (lf 1035941177349128326) (lf 134703329247300) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927759) (lf 999917875270189088) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695903) (lf 105560230330379) (lf 1695903) (lf 1695903)) (node (lf 103915728511141) (lf 1008911876761583680) (lf 103915728511141) (lf 103915728511141)) (node (lf 1843345) (lf 7305649318299359805448) (lf 1843345) (lf 1843345)) (node (lf 1941693) (lf 7453277332776530870314) (lf 1941693) (lf 1941693))) (node (node (lf 12416458903) (lf 1117018060974129252) (lf 12416458903) (lf 12416458903)) (node (lf 101717107957911) (lf 1117015860944044118) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 1071965570348154950) (lf 3162411) (lf 3162411))) (node (node (lf 8117414157133615890572) (lf 8486529180390187106332) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691421857) (lf 1103473178103300116) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134568226422340206628) (lf 7305631310497920057364) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3440987))) (node (node (node (lf 1237127) (lf 1116978478555529244) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 1008906378532274230) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564270279) (lf 1103512763877933126) (lf 14564270279) (lf 14564270279)) (node (lf 679987) (lf 7305703376888051138596) (lf 679987) (lf 679987))) (node (node (lf 1187977) (lf 109960223342664) (lf 1187977) (lf 1187977)) (node (lf 4228243499) (lf 1008916274136924232) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 6494019600652427411464) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3547567) (lf 891809490222497840) (lf 3547567) (lf 3547567))) (node (node (lf 972865490509791368) (lf 774704903586414620) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076626847213796245654) (lf 1117012562409242714) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253801626) (lf 6051252709085342334988) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506485)) (node (node (lf 14966579351) (lf 7822284272944942678060) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1103490770423824406) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 891794097059708948) (lf 61029808136231) (lf 61029808136231)) (lf 3539301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 954857686116761644) (lf 15100813469) (lf 15100813469)) (node (lf 125908377215173) (lf 1103500666699710496) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032805) (lf 891795196571336726) (lf 8121032805) (lf 8121032805))) (node (node (lf 3020136461) (lf 94567328989228) (lf 3020136461) (lf 3020136461)) (node (lf 1333091880531165192) (lf 7822320312737077985344) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 7315480645) (lf 5534689829625983565832) (lf 7315480645) (lf 7315480645)) (node (lf 8121147447) (lf 999895885439959078) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946329093) (lf 125353386082390) (lf 1946329093) (lf 1946329093)) (node (lf 106114751783085) (lf 1008922871206690900) (lf 106114751783085) (lf 106114751783085)) (node (lf 47834326425623) (lf 999903580008202248) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 14899675240) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 864776897476165660) (lf 1286173) (lf 1286173)) (node (lf 1548461) (lf 1103486371437723656) (lf 1548461) (lf 1548461)) (node (lf 193520556769312) (lf 7969759128750899150860) (lf 193520556769312) (lf 193520556769312)) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 9150593961442522431532) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1103492970520854566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893035) (lf 738678306798600224) (lf 893035) (lf 893035))) (node (node (lf 1187979) (lf 1116992772206690358) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 1008911876090413120) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 999883788798607368) (lf 13893198023) (lf 13893198023)) (node (lf 206716307046488) (lf 882796793409601574) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10256777044239291965446) (lf 1026943867054456843) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466515) (lf 9150611997831264501844) (lf 1466515) (lf 1466515)) (node (lf 12691900403601495457864) (lf 972852293282758664) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3522845) (lf 891820485338775620) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 1026906483659030556) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691372703) (lf 1103486371706159116) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 972854492306014220) (lf 7181492323) (lf 7181492323)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 900805696709787676) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 8412616117599299239990) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 16443179112) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 828753601907441700) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 1116998270033264704) (lf 1140957193) (lf 1140957193)) (node (lf 6936768500368374268044) (lf 9150611986836148224064) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 738665112659066888) (lf 6107603027) (lf 6107603027)) (node (lf 210014640652350) (lf 891806191687614506) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14564139159) (lf 126450951569419) (lf 14564139159) (lf 14564139159)) (node (lf 101717107859607) (lf 126450951569494) (lf 101717107859607) (lf 101717107859607)) (node (lf 190221619118106) (lf 999880490532110348) (lf 190221619118106) (lf 190221619118106)) (node (lf 3309867) (lf 122060287049816) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 9150620974244193681436) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 1103486372243030036) (lf 106115557171377) (lf 106115557171377)) (node (lf 125909316706469) (lf 6494001592850987663380) (lf 125909316706469) (lf 125909316706469)) (lf 3318163))) (node (node (node (lf 4899086345) (lf 819749693805658123) (lf 4899086345) (lf 4899086345)) (node (lf 127005875364007) (lf 1116992771199778870) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 1103512764146368586) (lf 13490495625) (lf 13490495625)) (node (lf 2007251) (lf 882806693040783396) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 116557292945492) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 1117002666804428872) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522515988) (lf 828759097586614280) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227913) (lf 882809992917844030) (lf 3227913) (lf 3227913))) (node (node (lf 972878685320413320) (lf 9150359765465805717532) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 136902151184567) (lf 1035951066711900256) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853205) (lf 7969714092754625363980) (lf 14832853205) (lf 14832853205)) (lf 3424567)) (node (node (lf 53328528793629) (lf 8412580083304722071596) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161600707) (lf 1103469879971020826) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 999887088273063958) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 1026915279752052780) (lf 15100813457) (lf 15100813457)) (node (lf 1026937276696404162) (lf 1103475378200330276) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61030211084363) (lf 6051252716781923729434) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 6346382602072256233604) (lf 900819990092513334) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 8412616123096857378880) (lf 1400875) (lf 1400875)) (node (lf 182523896823820) (lf 6493920521460625080328) (lf 182523896823820) (lf 182523896823820)) (node (lf 7986798679) (lf 891813892429758502) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312403) (lf 9329000534) (lf 10537312403) (lf 10537312403)) (node (lf 12953460909) (lf 1117009263874195540) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 7969876220142187741192) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 7969876249829001691198) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 8412616103305648078876) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 1103500665089097736) (lf 12684992669) (lf 12684992669)) (node (lf 15101321433) (lf 7969786150348663422988) (lf 15101321433) (lf 15101321433)) (lf 3408201))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 1035922479409578028) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 134702523826218) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 892973) (lf 999890387479085088) (lf 892973) (lf 892973))) (node (node (lf 1695889) (lf 105562176667712) (lf 1695889) (lf 1695889)) (node (lf 11068262641749675245580) (lf 1116998268757917760) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714439) (lf 6493974564656153624584) (lf 16040714439) (lf 16040714439)) (node (lf 1121531563521802424) (lf 891803992664358950) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12282224791) (lf 123152416636939) (lf 12282224791) (lf 12282224791)) (node (lf 20669825044) (lf 1008926169741606998) (lf 20669825044) (lf 20669825044)) (node (lf 136903762026697) (lf 5682263784414951669772) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277089) (lf 999910181238816838) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682637) (lf 8265123215508996046876) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 1103500665357533196) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 6051225691885624573972) (lf 15504007363) (lf 15504007363)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 85767678558219) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 954863182332723254) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 1103490773510832196) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958065) (lf 999890387747520548) (lf 1958065) (lf 1958065))) (node (node (lf 3288473609) (lf 109960491614280) (lf 3288473609) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 954873077937373256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 7010510420318724866056) (lf 5839151171) (lf 5839151171)) (node (lf 3227907) (lf 972878686393663536) (lf 3227907) (lf 3227907))) (node (node (lf 12416360585) (lf 1117019160754192486) (lf 12416360585) (lf 12416360585)) (node (lf 105015642841239) (lf 8486511200076538052698) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350219) (lf 6125012663782550487052) (lf 122610379350219) (lf 122610379350219)) (lf 3457325)) (node (node (lf 10805829787) (lf 819749695953223724) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305118368) (lf 1103500665894404116) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9003074083391570215076) (lf 747678908983590932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490145))) (node (node (node (lf 900799099506311300) (lf 94567060389932) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 981884781439172662) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 16443490408) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 101166076461092) (lf 2023603) (lf 2023603))) (node (node (lf 5570224147) (lf 1026937272333533268) (lf 5570224147) (lf 5570224147)) (node (lf 16040468655) (lf 9150566955237920948296) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 7453277314084833198088) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195149) (lf 972885284000301124) (lf 3195149) (lf 3195149))) (node (node (lf 10404368998033204142090) (lf 819740899860201500) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819341467) (lf 9150621013826612281444) (lf 12819341467) (lf 12819341467)) (node (lf 14832803997) (lf 828752500785184780) (lf 14832803997) (lf 14832803997)) (lf 3309887)) (node (node (lf 53330676293649) (lf 7822320301741961707564) (lf 53330676293649) (lf 53330676293649)) (node (lf 8338874188302428700867) (lf 134702523695130) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 7010510428015306260502) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 8265123224305089069100) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 1103492970386636836) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 58830516477995) (lf 7969714100451206758426) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 774704907278172292) (lf 981884780365135883) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 10994736874783047434250) (lf 954868679890862144) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 999880490263674888) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 101166210678822) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 1008926169741606923) (lf 14295408773) (lf 14295408773)) (node (lf 1466419) (lf 981901274113589332) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 7969885227341442498568) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244315) (lf 891817186803892286) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305586188) (lf 954848888681562140) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4362592303) (lf 1103463281961631756) (lf 4362592303) (lf 4362592303)) (node (lf 15101304993) (lf 7305766414088694906892) (lf 15101304993) (lf 15101304993)) (lf 3375437))) (node (node (node (lf 2483200005) (lf 9060401163) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 864791189785149494) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 134702523875376) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1957999) (lf 972878685319921696) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 1008911876090232843) (lf 1302663) (lf 1302663)) (node (lf 11068532859376786243596) (lf 981890278997311552) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1843407) (lf 720650714149552136) (lf 1843407) (lf 1843407)) (node (lf 2007277) (lf 999917875672842278) (lf 2007277) (lf 2007277))) (node (node (lf 10134659209) (lf 1035953265466703883) (lf 10134659209) (lf 10134659209)) (node (lf 11437512784544503578662) (lf 1117012562409111638) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272265) (lf 6272559594774731063308) (lf 15101272265) (lf 15101272265)) (node (lf 3309863) (lf 972886378143219782) (lf 3309863) (lf 3309863))) (node (node (lf 8117288054694580748428) (lf 9150566931048665137180) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1441187619047604256) (lf 1103464382010146836) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 59930430971941) (lf 7969687075554907602964) (lf 59930430971941) (lf 59930430971941)) (lf 3277145))) (node (node (node (lf 188423) (lf 1035913685262712860) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 8486457137089800208438) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123534404) (lf 1103512763743715396) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 974931) (lf 7969759141945038684196) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1026930675263766600) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 8486457146985404858440) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 7969741112153366380552) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 7969849220534656024624) (lf 3318163) (lf 3318163))) (node (node (lf 14563942537) (lf 136348770959466) (lf 14563942537) (lf 14563942537)) (node (lf 135801968320663) (lf 1026940568922259546) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 7453178237092054122508) (lf 122610245001371) (lf 122610245001371)) (lf 3375413)) (node (node (lf 10671579287) (lf 8486322023603420708908) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 1103469879702585366) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 7453367392674450538516) (lf 61029942616103) (lf 61029942616103)) (lf 3391845))) (node (node (node (lf 352267) (lf 1026915279751708683) (lf 352267) (lf 352267)) (node (lf 7046750245) (lf 1008906379203444790) (lf 7046750245) (lf 7046750245)) (node (lf 7181393995) (lf 5903588682303826657288) (lf 7181393995) (lf 7181393995)) (node (lf 1108019663920054450) (lf 999917875538624548) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161191059) (lf 116555346771979) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 9150593976835685220424) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 855785093397463048) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 972886383511928902) (lf 3211535) (lf 3211535))) (node (node (lf 120407194837147) (lf 819740901202378780) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819259547) (lf 1103463281693196296) (lf 12819259547) (lf 12819259547)) (node (lf 123160269373646) (lf 738667311682322444) (lf 123160269373646) (lf 123160269373646)) (lf 3473729)) (node (node (lf 10805829789) (lf 8486403088396713525292) (lf 10805829789) (lf 10805829789)) (node (lf 6778593349) (lf 134700510019610) (lf 6778593349) (lf 6778593349)) (node (lf 1108016365720617126) (lf 7010555464011580047382) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p37465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16643a6c1dd0b0d1c863a687208eef1f3c3bb479d8ef21e7238dc81d0e3543560788128a1a700ac20f50d1810a078c84e50cf80560054237841ca19b03ec01750cb84923dfa0ecc1d901954326016841ea18f08ac12c50c5826a041a861c0b3016e1622860c5dd0a1a2d243078b50a12b12dc84a50bf8d2a3e0285ec2fd0ca142ee032804900ed15262a48f808e0712d430040ad8e0602b285cc0ed0952032a85bc4d51f0d427607687138956032a380c05d015a0174380880d0e26427409450b5877207e2859c07f20a142c619e86daa15f1e2c37550ad87c612023cdc81f0f3542ae04382f101951e3e18c80ca8ebb02b43ae812a8dfb02b437e8701103a2034375878f00e2000c217448d81121232854c06905e6032a84ac3012129429e25c85888913022424450a58c323e02244c4a70911428e17e85fd0ca142862d084c8a13f119c26447078e0e02b2240c61d0901427619c8270a1371bf40564807904a201c3345099862e0f6284bc58b099142562fa8650a127017401c845b00e11dd63ff8774a12340dc38f502b801e02b481586d48e9f1f3c3a7508f845a0b523cac7790f29423602782c5211708b412946ff8dfe02b2844d07b078140d61159034a10f0174067809100e21bbc37c508581ea04a2841c4d50a994076034901c853301fc14c4761904a1d82840c30907811d363ff874ca0ff145c2d1443f80d612a41f2843e8df71d3c3e786faa0fb037c164831ca08b020c06f82c9208941ee409877c8dbb1d3c00787cf0db941e61798270a0ef1aac83ac6bd1022209441150738eca1d0e4018742a0e304f41eb506f8d5a135440887c50a991b9637287b2a03b0bcc80e506d9f96163a835d069105f20bc40750698d121aaa833c8330f8b20943e250658c7e17e2831c68f0d560cfc14183baa0c30c1c82fc63f0cb5204e40a88128e0b1c14056505d8956162282dc7bd0fb220e23d6c8250f59416634986d0905f20c441790048e171c2c40f86eca0af12b40654749853602b481587488e8f20743a35055844a179c134473b901a1cea829c7350ddf2034377505180be02b43ae8130a09f0224244504d8662412e80186aa8137020c04d47618ec20cc237bc81f0ded3e0633486bd1f022012824c6e90da1411e3749004a04b19a481287dca08b013c04b5043903e1d22370c795015a1b8438350418e0202b281fc80d0f1d1cfe39f87cf0f2540f607a86daa077022425380caa0731d7405646db8db602b281bc80d0e251d76389880d0e011b6e36d87028dbf1b7c3ae470f903a1c3a810c0ad20421baa81ac2ff00d20d2413850338ffe1c82818c08301c2026a38ac24916811b6e36d8715025140be0418098a05b0744094471d903e1c723c5c81d0f1540ae40f86fea05302cc18e473d8e2a1ffc39e50278e1e2074375502590622012811c6df0e7d1fde419825d904a1fda12ac255002e0972810c81d0df9407e03482ff203b08ac138501b80d20bfc1158272a0333dc4354501780d60f9422150158032404e01682529f23012c7c850118d22403e36786e9905e1ba4410c8210d793dd63448f748ee312b432846e78dce1dc2806c235046e19fa805c68106e61ad2804c53b0d020dcc35b46b38d0214dc35946e58dca2062803c10902cd401634486d0a0072044800c8250ec11b8e40986e30efa0eea7ffc0eb04393ff634f8ffb8d020dc435a4ff98d2e10a42884ff78d020dc435b4fe98d7a16447f488229feb08c40174ff383ea0664342858f0212145c2804ff18d2a1b423b5c8310ed53fbe06485869fdb150c7ee4feb8b1a1eb47f4c8250fa53f9e105811d03813f962908a168ec71d8c1de86e30ef93f8e41788310ebd3f861998fa98d7a3ea43b14809901219a27efc7290f5f20543d747ab8f561f0e41887c29fbb1a043594fdb8dc61dbc1a04fd98a221eac3dbc8310f6d3f5e1c28387065a0a927eac8150ec53f4e18d831301953f4617c82a49f9f1aa47e6c58d1f97204c40a87d49f931a0c2e886c509fd3f1e34a839d067d3f1628d8fc3899a13b27e0c015005610627dfc22f045a0e227dec3850712021c11682fb05493eee04484af07da12327dcc38f07113ede1c986ca9f6b01ac21f4fb38f223ec63ff87149f5f02f4061802e9f5b17347d5c6bd0fc23ea640a8826846308bc118867e9f4f01ac257843e9f4b01ac359869d088d3e8e25c80ca9b6b37a46da850d1bc91ae634e86b89f4300ac0914f9f816202fc10e46bb8a7a1aea7cec6810d753e6e062821c9f33019407280769f2f167c3654f958b2a1b2a242c08907ce12127c9c4a90b0701ac23083e5088115fe2c180c70afd3e4603280e708de01da7c7c1dd0b3612ac2c24f8d80ca12a42348440890b129c2424f8b895211a421f4f898d7a0eec41188250ef53e1e23f862f1f0b152c7c1c6bd0f863e0641888209eff1aac2e38f7d90221f7e41287de9ef718dc7bcc2b91eef1af43ab88031051130e23f8550897712ec26180ca9eeb1aac7b9c6cf1ee3203c7b7c831105d3db633a866f06e2150435b4f6b820a06327b4c6790cea17f42fb830104e13d9e309852b0d5d3d9634786ac9ec7137c270802e9ec31ab47afc66106613d7626a854a9eab147c7aa4f5b9eb614842918a949eb72a442958aae9eb33d64525852b14cd3d66290852314993d5e55b8ac90a3e2a727aac42908bd) (ReplayFast.packedGroup 6 0x15bc26e8500a3a718b48bb51d18f5a1f7c2e2866309d9473e201849aa39b1374282519da33a204c4a78804a38301f403d918e8c4b20843f48624a33b47044998689233a1ab28e5c5270d5947262078506a38313048e051c786420e741a051c18d1223948e086aca38b202c3fa8626a38719e42e985d100ae0fa420c51c18a46244a8dfc7e90ea146f628e91a909dd46ee10983d6a3730e641c251b78ae246ba8dac72d104d1e7e3f4879ea3671f4c2c651b187f213fa8d7c1850ac93f262078fc8a35b0c7c19951ab80fa020426584dd0aa2248a8d4c7b3234f206435651a58f5e13ba8d1c6890d59468640886aca33f16d42d9802ea33b1484489519b89ba158a3c7c3110f1d41fe0f6907ea3330e3c36551978f461ebc7e28912a32b145c8c9c11d0a01458e3159162a3231cb48c7c111033946363ad82bca31714748b9518780fa02042b68573230d462603e80810aee15c48c3c92322be23f24a7c62f129d4616318894ea30718b44a751818c6e221a8bfd0750d5145f63d287c8a2f718ac8b191798fd220828bbc08100fe45828bac247057945ce83a86aca2e3459c394516f80fa01ec8b6c1f5033545ae8b387c6a2d307b41eb516790261ab28b2c4ab098e032a8b1c08100fe18e449f894f22c316a4313515f899e1542395c7a50e55457604084a30f09456e04180dd0195456600a8252a2af0f942318fb4a2ab0144817515380a60962891c0eb224545460ee80eb0e251bd601d805f01a2453c401870f0de9453e0cb8090a29b1a0c12c514b8aea071a8a4c039089e10c48a3d0af00e115762ae8f6a86bb02441ae81faa28b075419e81288df70b9411286faa287014404d51418a8e160289fc4ab0b0d44f62bb86ca87e30fc41f7867ea2770fac20c51398f8e152a89bc2f501d20f3418e5135899e152a899c06703ca032a898c3cf0d9544be026809aa23b0ed41c8911ca25b0bdc18e41d980ce0762895c6590d9544a618e912781921322892c0e9099219647cb51238b360872890c011205d447e026902ea22b037c0279114a23b0c9c1c4511b872e18ec16b51198756032a88bc2f503d2427288ac2c90135444e0f48fa2a22303e409d510f80ae106286cc1e500ce43621aec6f70e650d5e1ae83570cfd3e8e1818fa2a21b12d4222510b8e1a1be2884c3e5220f12d47da50878dde1c3481b908700e1441640587a50935440e2548fb4a2030cc4800877b077543fe39e8268a1fb04ac87dcfb1001d43e625484c8837306e436541bb81c206ec81750f787ca3ed287ac3e5083143ce016841aa1e31a0436550ef89d60452876cfbf04a543ae00f8252a1d3013c81750e78db21d7a872c4a9088d0b4e022902e859f12dc06542cd85a61b1c16741b5809e037416681b5012d438e7d585caa1c3037404d50d5809e42e6070902ea15b0f9420e509b809a027a37dc0910df60a6a843c1150a3604aa82ac6bd1f4b1e0c1de4fa1836a06dc36543eb87d60fa433f4f5ba04e40b27abc331067e20c63b5875e8dd31ba4366482d904e20ae3eb858c905303ac2644825892a1e9c4134369899e0ff42764099809a06bc04c436186c219dc1b4473f8e7e10c2380c0690e01208e02a8fa0853f0b9c14f44818102120240fc081215920760319054902b01ec843480d8d023e92404cf5b1ead200e0e690d4900301ac85c47ff80a6094a35dc6810d7501c602e807082e701f40b9429b80fe0a6a0bac07d02e905e603e81788867018c219443180c610c2048c07b012110be031842e886f018c21b443580c610d20bbc07d02ed09a603082688263017c098412b80be04aa096c05f025904be02f812e8253017c094429d80fe0a723fdc81510111fb640a87ec8f7720543dd476f902a1dba3f0c8150fc11f6641288228f4320943d04753904a1d4a393c8250e4d1b5e40686d68e1b20343864785903a426a3c1c7850f051da63c287688eb71e143ad47458f0a1d12397c7850e5d1f5e3ec87d68f971f643e547bd8fb21ef23d9c7d90f651e9e3ec87a68e5b1f6439647f590061fea3f7c8030fdd1e9640187a48f33200c3cc47e390061f8a36cc8310db11fa641887f48f8320c43f447798ef21f023e7c7cf10011fce3e787f28f7f1ffc3df47378ffe1cda36ac81f0da91e2640f87888d7b20b435e482790561af2411c8230d79202e41486bc900b209c35e4669901619a236cc8050cd1003e36c800e8daf1b5c00746d58daa003a86fc1d305ce0e92816c0f500be40b27f3c5771fcd435e0e590d6a0f301a483c50dd8d3a1aca7e8c0871fa11ae634086b89f1701ac7c5409f8106027a2e9c6830ba509c60348270890f0224243448b8112122a13cc06904f109d6034827484e701a4139427780d209da152c087054914063428500888301ac220413b80ce04ea04bc083012d0276041809c8ba31a0c2e845d98d0617622eac6830ba9175e34185d68a0f1a1428345038d0a140a27fc68509fd1416342850480ef019403b46b58d021ad235bc6810d6d3dae0428f6a831b02140c6444380d6110a222c06b0889436e34e8fdc9f4f0fb47d34f9980923e6286cc30320ad435e03e80f3032205ca842c7650eaf200c3ab41bf87260b420dec1bf0d9206f214fc07f03a60a7c0b9477383a6018419e9084861b0ee418640998106037404c444780d6111a390d0370ee50a7e390829e8b33)) (q (ReplayFast.packedGroup 6 0x8640b352d790221f7c2e252d5871a1b2a872d0e508e94b4e26f841aa5a316a42e252778cbe198493b52cf8cc21aaa966c1db243d44be36386c5038644bc0e052cb8b621742964c7a70fc9477e2e985d100ae477a963c637011e4b1640587a509394b0e2058413005d434e00a90d2a58318d41238309057d4afe1ce83bca57b14d48ea52bb80a2027a95cccd51d2a113c74b52b79d0a3a6430e8ea0a56b099474f52b3900a3f5419852b18a761ada957c7b70a254ab634c85af1f014aae04480850ae2159a954c69d0d694a9e0128270a447488c2c752a5a32e4672951c5410d6d4a8687d8802a53f19a494ec7b309d94a6e23f8f5ca533023c15e529786661da440d86ac911f18bc44752958106004c04380252527096416b52918106021c16a82cd0c7a4982947c53109fd4a362e3928b8fc61d92934c3930106021c18b9268a5130c841995287810602142bb811d038949fe1ca8083010a49fa942c10903894a0e6e081931a7546168c286bca50316a42e3527f8aea084c0e1527d8ed218dc35e527b811202142b79270a4f311fc313527789de49d619992738ed21ed2938c4dd0ad149be009802504a549b605c8023027549ae8a682d6a4d318ec16a526790161f8c2e252658fea188a931c2d724c3004c0128258a2f345e43114fdb9fb620d292fc20d07ad497610781c2a4b71fec41a5259a34a201292bd19709d935be0ca8d6ea4ab0be41198272a4a7424c8138128a4a30bcc92542b5a0021f6415a8336a02318c43209010a49f08e411d867ea49b1f4c2c7524b845609ca924d031072e40ba923c5e7086949161468e9ea487034c06c8c7ea483037c161809aa47f1a44367523d81d248ee0ed80caa4730774065523785e20a927b0c3bd0ef61df480088131ec148d676085e71e7d48ce2d485caa463487c0658085071148be20183fd11bd48b683a8f64a28f451c217522ba0ce1532914c1d101ea05ca913c2f5063948962678f86a4471f5c41352218b361322877c04121dd487e04382fb019548762428d4aa4370bfc138470b88b213ac3858070a43303c407a8d368e171c2c08a52178c76026a3aec05f0eb942460e88173212204aa90ac057005d484e11182ad053148462db920f8d4219fa906c2dd04460aa414d520b894a17742185209819202dc139801700ed481e0ef8101027540e60e69039025d1cae047849d0e560672902c62324070e6414b8382a403197436642cb8596037c04d51ff9faa1df28fec3a7064e0e0a8fbd11707b547ce7b786cca3c715047ce5169873245a28e7c2190ae647da8e0c1ed0b1d46ae2d385c6a33b133428c84eea2c71f043ee494f899a253a4aad0590b1e1f5c41c494f8a32416427789338f5e20d2491c5410aea168a47ec5730d9521862b984fe892f1a7c35a4421892e253c396807d00f61084430819d02121f2c04089330a9e23f48ea8922929f1cb403d842110c201f40ce919d12aa14ec08888fc926710848e0886092271c9c3e94497929e209a210c91308421ff48b14421922618ac21089330aea478c24b892300fa020403d87a70f96457c47e91ab09fe24fe1fc849a922710844998575233a255434083910d9510868f18497124601f4040854f0f8e1f243d787f5084223f42679163239e24fc8ce89551fba244c33985190ba20fe427651cf892e248c040807d0a9e1f243d2842111fa460e03d8633239d1086040807d092e248c2a787c323c615dc210893f23062082210c4210c72103c27f91f18cf217428f1c49723c6248a8f6c39907ad478e8ce895523c6150449951e38a2e01f4040854f23b31f148d9518185f60ed28bdc57b090d239626e84fe892f0e442b8919d12aa1a048bd86ca8843460408488e500fa020403d8421092e23f42bb856f10c2248c2a787cd230b1cbc0ce4887871e4792210c421110e0e3c8fe4421a3b210848ce89550d02461447e91e323e546168f6893323020424472919d12aa1a048c291f1080247ce3658639127d47b68f991ed110d47de2d183db222e0f5a8f9c8e523ee47cc8fed19d12aa47ee34091e4a3db23948fb8421230204248fd893f23c647b447e51e389fe46ac3e4875723c547b620091eca3f723948fb91f3233a25548fcc68123d547de2b9849711f947ce21091810212239436386c923ee19d427f891311fa133428d91f309de221c8c29196a3ef46747ee8954a3eb1f843fc51f3892e46744aa8681233147c629291efa32e13d28f1c63523c547b631a807b00fe093415e87551faa1f8419a86650b9547ae31c86caa3d31a048f3c39723cb18ec36551e380f601fc8ba442187f201ec040894f2209105e20b80190841478602b8420a3bf0f9c20c51d9a33a255403d807f0d8e46144058757057a08fc8ec893f23bb3f7433985d2a3b301fc03d880b0eae45d28ebc32123131da4198518191ca475c47e8497233a255434091890d9647641c79180a3b346744aa88e523ae23f424b868123121b2c48984cd0a36465c2778391022221828cbc7b3104d462647291d711fa020403d862b07fa465c24d518786420e741dd8fc704f60cc224bc4971266461c2b685750f8e248c43087af07fa133c08884f2892f020403d852523b2462443083fd092e1e8c3d791db822213d28ecc08100f61f243d283fd092d475e03e808100f64754491854f0f921e944a78498a3ab) (q (ReplayFast.packedGroup 6 0x1a40328ce3269a01ac0328d1b1a4611249a4910b1f2a01ec2cd806700ca016c6558cbf0a1a07340688ced0cae34cc17684a50bce0032676c06500ce32ac2868cfd071e4d0467682ab10ed4d06060801f0549346e0358065086f348c2258d1a801b1d749a0800d086d4d360328d2f0b2a4d441c780650b2a4d443638b97018202c49a9934d063a33e29a9c06900ca0a0c66f535180ca2e5c0358d1f08921b2c697910b089a345a8f2c0b1002249248f29030a69f01ac0328b971726112c5c84cf980d6019467c534d80d601947ca83cf19f333f467a845119f14d2e8259288a693008400886850d0610729a3c44900d601946968d071a42112c68c933fa67e4d16010801109fa106299fc1530b45378e9828c8f00ca378c2cb815b1a0d48be0c28327070923de91783ff11ed379630089109bc74c146478de3089e01ac2cb8de49bc74c1464785971bc537960ad8f009bc7112429a8de302b63be26f1c0210022106264ec6610665326e4088c99a0024a22647cc8f00ca01ac64d8de5018602fc6f3845d1bc6324e2cb8586991f112406180b1191e11542298deb1bda165c26442298042004429a8418844f08a411386d8991f019464f8067191e326499f93451926058464e850d0b3624229a2c065193e019c0f6934382ce165c98253418f2240fc7d89041000a04aa99fc58b26094cf62d4862d0b8d4cee2d885d2a6374c6c671533990ce07d44655337a2ba1baa3cdc79b0e714cd680083368bff17fc33985faa667114c781530588924c12998c06b00d23a5c1428f02a24302c48904e1d8ac606326b6d3311c3a06546b65331832e06446ae532f8cce198428851eb8d0647aa996c6890d99442e01080110c72106a656c0c30042121a1e1c0c1017e0f0c1da4c918ec2204263fcc7d192631ec0c98c9098fb31f463f8195195931f60cb819118f904568858114a6571eb49265329848a18c4959531987224c62993c6390ba14c3e1c9831707b54c2699688d2a5b71a7c1b786b4a3e709648a4c63d0d95328e6f982851945440619091009ea71a749864f4587be4522454c06b00d2019466d8e51050e3a220f8c8a903e13b1613d827d19f13446945833086770e641b541f183e234440348ebf067622f41428f4e9a2307c419d8d1100ce01a46fd88bd050a3852688c33b0a1a07c445e806900d63ad41428f42917b01ac03380651a5a32a42868d20867722f406080bf1a220cec1b98371076a226444e433b83e222f4688833b06de227413290db12210cee03388bd018202fc45b833b06e20ed444e839d1c110cee45b88bd1a220dc444e828104fa0cf419d91009a23030405f806906e60dc445b83b5113a23ee1ce8ea6917b07c445488bc918b3afc2868dfa917b019c03580691e163c047028e9d0a1a3f7434e869f1222099444e48a9818602fc2c348a384d21cf4098489980ce0194654833d1a1d1ac63588ec31d6a177476246b18d623d0c2ef8f448d6317842f38f5283e3145c06080bf00d601a42a1853b118a0dcc358837102b605841da8899114607c42ff88a90c7e242434a88fa83e34c3c0f848a98d3601ac03485ff0c7e019447d88a9117923ee99186cc91530e7468848a380d601a4451889d11521a4c2ff858d0c7e47cc3e848998bb607c413288a311324b6c44e48c58a76150c28b84972552231498488a8918b4aa424b80bf0186161c2a1851701824ca447d83b51de62314993869908524caa993c39d116523161ce88c491f702fc0618587265214ec2a185170d6a1a1c34e932726564cbc214893111f616341c687d307ae1eb4106919d0222217a997c53b0a86145c46988db0b1a0e343e983d70f5a08348ce932d8222212a995c0bf0186161c0348909122216343e88f6f0d9a179c2ee8ec2a64f0e64995932d08524c9c484532da64e24c2995d32711b54ca60358f00a64f1a1c992c6d1264720ac41c4d1186421a547f88833106a40043b78331067e09f413f8d10a6430e747f8931f87764c763c1883aa63709ec67e53198ae206140e053178d9615dc20c53158506330a989ccb3050632da718c285051a38c26fece37197a0a147244dd9871a0f6264bc5710d9520fe6ec8c97050a373a213c33d0de90e6e140827d1cc907c6034806503e2238c49888fb122222a4266869b0b1a1f4c3ea87ad0f7613b4288844d089e338a0f8c06b00d2019c98988d5121220fc44e88b70c161a641908e391bfa3adc6eb858d03ee07c407884270faa1d743b7839b067d4c4e98988db11a64b6e96d858ca62701ac034860b08523ada96dc4cd0fa61f5480087ad0f7613b47fc83f9112e0c84198823f0492091446f92db262318f42ec5309912e228c44e930911314c3e49888fb11522314190858d0fa61f543ed90010f761e0c198827b07762444266869b067a144a986c06b00d24c2e2d885fca61313347fc93078b1a1edc3e85305818602c4264526b8d8649aa981c6790cfa08f2980c2a525ff0c9c97ec38f07094bee1ef844b085d4be64d7852113814bde2bb84fea5eb00640108027005a3d8c2814e3b9c760a0471c52f3816e02d432852f187ce1232977d00d04e14bb60e880f502614bae1fa867ea5d3157c7dd52e785ca09a2972c10302754b8e06d8076a5c312cc1fa8486a5bf202c3fa8620a5bb1fd43e451fd871a47f296dc8851ff221ca96cc06700ca) (ReplayFast.packedGroup 6 0x38404e5097844a4b9a70fc053024535be20192329ac335846b78e1ea11b15cc28050198d4216c42fb4fd187120b047de4fa395ba04444cb4f718222253a759c06501b63e8a169c0db05a536864b4840312c9367e51484031411095e11682569a5713742b24d158cfe0fac679c5b9005d33c634490190d99339e1da838d071133661198fd099af12c42af8584998709141248968997718ec18e4cb98aea479a1afc5ff0bee0d7c09d4cb7996e2a8c28e8ac8996f14642908aaa996b0bcc1394cab8c661712653c68b0b4e4b5c35548f7910a23d429088ee910b149c28e8908801b23dc006888500ce329c22984551c25329e0338065194e114465548f7a60a003444288f708aa165c0338e1491ef019c032800d0b2e32a244cc4cf09d908a63668f710d5900367598229001921462cb9140907b157c0c6400d995a0032212c59d0d9500364428eb3224220f496c8da102c20034078806900ca016c42888f709420f8c2128cd9197633cc68582df039a0364858442581e201a4032805b008210946598cb719720b7c0ea9145067a1b6c38892430daa4d3c1108cb5211a32c2212c04101e201a4032805b039a10946788cd3228a0cf417587110db61b549a780d10442339c641908d198510960e680f10892030c058806900ca016c06c889919ae0ee41708425212e07f244cc0d9039a03c406180bf00b60b7c36d8c93113123de0328d15089a34aa428cda11d66448400680b1002223dc92481610892030c05880650992165c29a8d1906ee214263ec2530bad2146084806518fa06f41fe885091ef3acc8908449018602c4264859d0b2e14d447b86cb00ca4d0468c48f780ca1a0c47b8b90990f1a143408544907b321c22480c30162019426485351b3e20f41fe8b90990f01ec0328c87089a3232212c7350e6240dc3c2842502554b668908eb31b424b64442533187920ed296cc449018602c496c806526621964895806526620e3c9a95331973611345c852d98b3a1322890c88508aa113c7598449018602c426480210022165c29a84191e69361e03d80811b0d42863d684ec9d670034084806700ca3acc0b34d61832e06446b04eb3a60a166c759888508aa114c7a74eb3801a3acc44284510a1a04240348067214207b4982859f25b2083c45b88552242246429488ef0a0219d433e91e5077a0e641b59221873a22728f2c77d234f204c83451218a1a042408888ef0a0243ae33a8fdca14304249a84eb3801a0424033806502ce112406180b11d661322843c3c10b261f5c3c04eb380ca166c6964da19b42112406180b12142019400681091913019c0b548859912221422480c301624282644c8851912112406180b100d63acc22e92211e853ace06180b100d6488479e4e67a69212126fcc45b18ad2216644888500d201ac71a82851c891ef634685110f7a469a6d0c00d0212364e033806502c9221644281cd00ce01ac706800d00ca04249a148858892030c05884c9191200346c98735110a448406a803500d601a40338da11bf230b407890871b3e3aca6d0c0650212019c13e88a902ce367e2ce91e4915301ac008801f229a3072442c00d0212019c0328885229636840b385170a6a1504428885510ce1a3430986a9102e1e641fe845e910b322400680d5006a1ccc37b806b0d8e1b0c3648d9f229e0a9c998935321d62214454827d1ccd43ae00890eaa6a7030405891310639367e03580691b0a0a146d24d938b16322400680d5018202c403581fb03fa065c1db91211ada36841c783771b3e0ee418e8d929b4302fc0c7801d00d6003464491211ada06342b6819708924d4c8858da108b636929a9c06b17661b2a890c18f22414d3e03f82250da94d268ea841899134d24032806b17260034084844901860084008934f0b3a14d420c91e51a26322424384911a394d3e9a7935180ca019c0b3534f80ca01ac2cd8d20a69b19e4282534980d6019406180bf268f161c690534583e224e29a0c63911ef112447b533f803a004429a8122a00718e49654f2d8f060eea114c44904524c12795c3910319378e3b4833699fb1a343564cf98d56400c1994c8f88a2115c68943d18d960f442d1486d90da3cac22e8f2e90db116422d8f3e90bf0f0c630845918ad0f0e227845508a63cca006cc8f260a378c00683c319f21124227845319fa21b422a8f3322161b2c034801f10be3a0468dc27d1d8133f69a285951e6133e66f1800d0786114c22a80691d820a047764ceda5161732436d34918b10f0e6f1800d00d601a41e18eb3050a3cfa42fc2c70ffd0f0e9828c8f1bc6003442f859b00ce01940b6800d08ba11649828c8f1bc6217c2ca8449016201ac01080111e5e3194676910b0d961064924811d1b4a21b41e18f1e90db019c0358e0f00d23adc19e8281108a09f4773808f1cf60b1c4364ced80d601a475b82811dce01ac63280691d6e0304058836d063a44ac163827d1cf5221618382811151217e224806b1e7a3c0422c933f1e59003664793051bc64d1c03380650b3605b49828c8f1bc64d1c2ca844900d601a4032802100224d34006845108ae2e4c66d8d1323ca10648858c891f2a33b432b85ff1a4a177c08e885f011e0e3c4424ced80ca01ac0348cdb050633e2006d34d089216540358065001a33b49a791e51912112c6434ced80ca4d248f28c8c801b)))) (q (q (ReplayFast.packedGroup 6 0x4d5400688dea7eb003447353f3a7460b629f8c68d24d54fbe0738076a7db0e6419f53eb87321b42844d0890d594fa62908b10a7cf14745a051618c5a45829f2c51916994f8e3338330a7c31a541ce86cea7bf07fc06553dd8f661f92729c821238a1f0c72953db87ea0f9c2e8516b8d12149c8b59134a34f469c41a53d98a3a14a457653d78a4e14a457e53d58a3a2d12873c32121ce4a229e9c3f90ba14f461b281df83be04040c653cf8a4e45ca9e6c6ad2797204480087ad26b54f2693984eea78f08fc1fc85d6a2e345c49b547638ec64a228d2d1c5234a20129e2c3a726014f0e28e89b2a7830e6436751a58cc646928e5d3550fb247144e588110cba472a9dfc7d9100a20447ea8c9d0d554ef62d893b2a77707d40cf536fa6de13ba9dcd19709e54ede96d82710bfd4ed60fa8fe8a7671a742fb53b18ebe0cc29d7c5210a562b5a9d6d33510214ea608893a88f57133c8af87ab09d94eae02b8258a75307d49d3d28923fe0f02865c60f219541ee1e0907b0d554e96554935515494e3e266938ea747006412c53a18cd61b2a8dec4cd23794e7e29384f4a22344440b6539d862a0b629cdcfcb0d5d20be41786aca73310a42f446298b5e19043145397822246729cac4011f894e4e3d988190d5d4e4628c811103ea4cae995919ca71f04448de538d8aca19bc8cc51bd8d1a46f264dcc9b1ec94e2e3da876925114e2612885d6a70f075c0655385900a3f5494453838fb22044834503980be40e29c0c5e119e14dfe28c8b52a6fb0db41b0537b8a4e146448c53798d123dfa9bbc8110d514dd63d6825d09da198c313447182d211c40b2537382224dc2425c00d10954dc627a936fa4e60cda9b6c00d11a54dae0fa8198a6d32c4428f8adc92270444489536785fa196a489c1f50b26244c0cc536588ce17fa9b1c0fb02454d8629285270a322bba9afc1d704394d76150818901954d563169354a6b713bc9abc66706654d562d491c4a6a304448c2534f8d1245ca971d0750d5d4b663469172a5af07d49aa52b586ea312a947c4cd255949ae2909172a49307d4911435d81a20d72653c603194d38ee35f926a9c6338c471d52478c124ad2395c6370e553ace07492d69adf18b46b7486d81063aca1e1c3c310d9485e07092169247083c491523d894a491a919c2f52479424607a9090a29f00ec8a751af89aa154a8c6c2e7053112062518480903f128440f481d85d2207240ac033102945de2b9928e9b5715c46d551238ade4d3a768c23525b1335e0f18cd6907b078c41e4ec78c5a48ca730c39d1fe1397607092489af30774891480380be200a447c637111d356602292e28abb078c2ae41bb809a06ea674d02f00a233a204fc63b0caa027c05b809d0136365400c848a813f18ec32a904f090e365400c809e8cab21ec664809a8bf717ec32a807b010218ec31c8d5904aa35e26acc6390c7635626b9d04f090e13741f385049abb413c24383f3235d195632a85fb00f601fc31d863904aa35646b94cc9802e0064474c2a50192121a32ac63b19b223a466480c905fa121c1f6865499933364152802d090e12cc25786558c56020403f85ff1aca10822fdc5fb1aba332406f863b010201fc76880b519b20a9411686549ca7198c2a84cc98c7618e4040807f1da2026c0278045002e336415282f11ab202047348cc90502394a6d5c1850acd35762fd8dab016e121c01680190c7621ec31c825b1ab936ae31d809b002e0064027848701920a946ae4d958d8e1b146c6c1851b0f159433e83889abb01fc31c8e611ab30924122887e91d31b14315808100f601fc9ab86391286093415e87510eb21f0c3d3849b07f2100c1ff88ff11d214e427f8cf789ba4d4a674c019009a4734245487b816a02dc152802d090d17ee362862b00fa020403d807f0bf64d5c31c8943049a0af43aa87510eb23f543e187a70a9e126c49283f9080623fc26e93508bf718ac040807b00fe18ec6ac85fb1b1a33a411f804f013e1af48c6887a99d3020403f807b1b1a397467b82cb1da601141458ce899ef01fc0408e5d00f6363431d8ec71aba036c67b4d5d80f601fc0408d8d0136011467bc28719d117ee6ac863b010201ec66c85fb016a0a94116865501be36a46c3827f1af11956040807b1b2a036c67b45fb8c7633646ac86391aba17ec12a91768bf701f403d80811abe078c66c8d870caa0bc46d48dab054a177c00f823b084242ac25a85faa2ef01ec0408d959af2361c13d8d949d1712e417e80ca9abb336404d8017008a013c15282f119ef02046ae8cf719920a047344cf784f609f467b4d5d9ca63a2c1438cdc9ab318ec363807d00f601fc2588487209e00b400c83f507da157c6ae90311ab135962d791c49abb01f403d8cd9054a02d417d82fd01360e146b28d5d1aae19dc2f38601084121ee362862b00fa020403d863b0c7221fc8bb87fd0f4e1f2c24d854f07f2100c43d887509ba4d6608e8504a6af18ec44653558d7a1cbc0cd5353810224547ae8924a6a314140848336a69f06146955349845609c29a1c80b0f4a12629a0c32706c54c1634986cca5cf181c12386352355451e17982768dfb1f7c3a040098052005412c40018dfa00040049146a5b30d1413a52d787a60872921c22b04e9479e33d85fca28319f41b35121a04e01c2219c3df08654446888816ea163) (q (ReplayFast.packedGroup 6 0x41fe1c791870ada4edc3388683070618bc1cc882710161e9c3f1907f1396100ca1e507f8d7a1e0c9a7907f0779461e4e286890c5e505c8b94913871e189404491871226186c1c7941d0c4a514c5648111284e32dc5574913871e18940448913230f15b49db8d870d0605c40c4862f26a2022c16a9293230d4e7ea13851d0a52129c26084c711aa48c28c3c4a70f1d244e30d838f283a1894a298477273e0444489862f0d7a202c3b487f506660cdc332823f0c424cec3208b709227044434493cd0a3a244c533862f2709244e1c783271f720e0c0b883990c5e4d44a1d8f888c370e3ca0e862528a6186c48989d1131e149c34486ad1022203c40d90010ed61e0ca11918712fd508e4e885270d121ab44078f6f071e0c9c1c1839920b226ca489d41d071e514c4898ad521130444a17491383ea42240888763151a0c9c9bf8fb902e2244a844c38f2111186e1c78625283a514ca20942313221a2429386ad101e3dbca27897106ea0c8430d89849d9b02d40648311090e0b5400c902e8c373dbc34484cd0db24cb430d8ecca8a70c5ca28c2d121aa0b52a27c38f064e0e0c1cc90591309508ea11862f0d7a20843c187690dce3dbca2791871301513e1c7832707060e6482c89b4a8831894a2094230c5e044441387b3233a2ada3b1c39d0ec50efe397878303ea0e3c7dc838302e20e648b683bf2877022c18382d4a73f1894a0e8477273e50ec5b589c3289b18cca25c40328930444a23c8271f520ccc3d994438cce13caa1dc38f0c5e510ca1d8b6ca88718bca219417269d510e317838f0d7a04443b48337066608fc18f82d71f72022c0b89350a73f1894a0e838f28864e7c5bc89d10c66044420188270f664dfc27a539f8a4e4e7ca22d43113914e7e8448acd022218cc20188270f664e7a844c5272111510e312941d071e11dca11862f288650ec4e554438c5e0e3ca20943b159d5106317838f03ea1af408887830e5e4dac0cf817101160e1c16a8399288150ee413880b08061e9c3f1849b28763b1aa11c5270c5e4d3a844d089060e50e4a1154218d125082a20c307077d50fe6558f7d0d5d50f66b7849b287708fc04582d6a87308fc16853c58c064b8a9adc64125bd4c0686d851726b5189631282a3278a4c0416085d3286b0fd49c6542f8a4e509e34493cca113044429392772111508e0889277280d50860fa906d0d594f169e293f780564e329e7c689279d4f162d885d30ba209449dcc3e71f5e121a9dbc56d2331422629381f52111428e272818b0ac9189615182a1071e189418b90a3276d46ae12491aaa76f11dc9fb93b90c4a0c5c9e28b350d1218cc8f786bd0fb21da440893b714c20c8435585c106614f1614b847726a9428e878855b278a428c98053f7a77211dc92653b9871e189418b941d27722cb44e48111276e2a1434a93f716f243c42b68b6b25121d9c3d9919d16954fde08892890ed2206c35685290a4e2c0c2608b6aa14750a485153b9871e189415193b8a7e714744d753b7871e4eda9dcc62f062e11dc41387a7094e1264243808b27e54ede1d393a586da0f52851c69d21464eda9c6c4a7090d4d7604582d8a14712cc970827121454c0632d84a72179493620191ef8c6620928d2c633194d465e9ab84f28c4b0a5ca14941d071e11dc8cb93a50c4a4d544d38b150c6620847b791a50a2e472c59a8fdd1cc21a7c53051cb8a46148457084c1164d46963499173166a43c42b69249164d18965968b111aca1a4c3178b2b0d7a471431287690b4a199431f93b3165e45cc19985230a423e8c2608b22a32f0a8c1508297283a0e3c23b919721e215b42ad91a50a2e436c8e59355080618cc8f789c30a3226ca8f7c51702224e347ee86bd0d3e1da49448a6ca397472c6b28b4b0a322daa6b2c62f1ac9472e5b485191691469614b91a526aa47bca1a89b2a34b46945668b4b16d6272426681f5284249328d2d1a51562262c561862f02224a928d2c297234a507c4d788330d261b447308399260225ea8d2c1110c5e46928cbc297283a11dc8cb935523964d744e88b530222100c319938d899a4ee29aed4230a3a14a42608aeca3974d548e591ef8222100c31991eea39727444d9868d285d465e14b941d011211dc8cb856d271a472c28b85a301d6129c26093f726b9472e8e594270222272c4d7862f25b1509ea1c8b4d0c5e133492c5197a3960a5c8cb942327cb4f945b651cb96f22d2c9c789c8a32f0a5c8e58111284e2ac4561919d0c5e465aa13c2972876472a9c6d38d284d50eea1d8b6d27222d328e5c9c10c5e472aa1dc111287349dc3179172a86f100c7e15435899a50ce201863324ad50c6344942f8c6645caa16c327242150ae31792e2a8530fb42578486a84f159433e92fca71b0e049c654258a422c8aa11c5270a3a2d149aa8b40a8431eb427784ed0222507c20189c8a83f18bc3ec541d8ae206149c64fa59f4a20eaa0dc32109aa3e02a0cc39d14b1505e28e89aca82b0c9c1d98382a8271a0c8cc52938022007c949541186ea0592a07c5a90c5a50367d585c6a8170c8464852df8b5218b496f540996b2148459e5407a75a1ab2a02c6852331500e3499048a803031c1da50cd811213fc28083e721994ffe8fa8ec6a7fb0f9c9fe51678d12459a9fec53b09fd4fee295852316894fe600688ea9167003445953f7a7ea) (ReplayFast.packedGroup 6 0x19ac33685f6813f090c1df8639013e18ec6ca853d134e283c0478b2d049a09546be453d877e18ec6ca82430a7a18e44d1847725be156432089a48ab318e44d1863b12ca09343158477100a4b7c7ea863f287e4f0c4ba453d8ab20efc31d82430c7218ac23b853d11d250a431c863b0d8e18ac23b8a110fb24d5496f935b0eda0a5c31f93b30bfe4f0c33d825f13aa0e0c190869527d9156612183bf0c5618ec31c85590f471f6440887a88ab311dc29ec8e91415134614b916084870efc31c863b0c5611dc6ca824309a227242ac896c89a318e431d862b09a214f408891ac89a323a4519424388ee090ca1d84d08dbb150c7ce44d3a4ea13d2268c3bf0c7218ec6ca84d1048618ac23b880b100a1fd47ea93b7138e134c4e5869d0d6a0dc44bd832119860cc2269c47727e513461218cc9077d090e12183bf0c5611dc9264243877e18ec6ca82430c7218ac4b488051faa209c3d9811109a24c0451a44d182224f9c34493cc848718e42fd863b0c5611dc9498243249e25aa121c4030c761b14315847702221e8c046840325be202c9aa88270c8a19043f187b3110635bc27982432426134426986dc86df0c9c8fe83a70d3e0dbc66c8362a52718e431d862b1b3e28c2927d3b70ff21f849494cc9811e4d0a2b0c6a10112472c8fe85611992493ca16802ea68718ac23b9342a8bf1a74805545d873a41226cac6c5047236529e1c6a128524f0a9e4c51b099a4f22a2dc3210d321b629ccc5af0c824e629adca0b26b62832a2cd3e91645515e9458336a8ab19ec7de54538b4a08fc2e9538ba7164672a1ec51d0a522b9aa1cc24d2817502c7b2543599b24d029f3c11121124f9ca134ecd8d024b526d0c3070cb5363624d92c90b9514f6047910487e714f47ee43bf9d9a36341df83f31b422594a1a89a1134550d623b89a70c62202c3fa93b7134a20143f094290b52093496f85c70c7e183ca1c89a89b430efc1f98da1141e023c23b8637268536861df89a107e60efc23b8da108ee18bc40587f5276e23a4a1484771416284450692df0d3a18fc9e1d4350bed368631788e90c5e1f644088a0b0f531a2430786aa87e73b346c683bf0f520fcc4b68da1134227226d0c6370ab30934201855913a2209c40287b30fc2172c33185a709da273428b90da8ab3209c40287b30fc2172c33193c309d90fce1df89a1077e3b346c687a908ee50f4317942908ee368440587f507e647f41c6943b13964edc34090f1138e15642ad869d07120e1c33d83a925de17f285fc321217d0fce317880b0fea1f64419942908ee50ec4c589cb276e1a0425389c7090e1a741f983f5285a17dc4bd863f27c1368631784771b422092a27cd111add50f66c693f328795106126943f86420cc29f9c62f28764fcc9a7543d9b1a25a4344943d10221ab428e8966a87b1f7c949543b880618bc413880526aa1e9c3f0849b055a35ba6c6c571072236323d4c3bf13420efc3d49187022211dc47491aca20b100c88252eb87e64baa8d6d1871466100c41387b309e6133450d4de39bc61af23d4c3bf13421ea26cfc80b0fea4eda3d4cecd077e367a3d1c11109361e8c3d487af0e5e13cc8c784cb02e215926cfc62f02221af43b48d9f28761b242ad91ad071150eea1d862f011e4d440b8856507e64e32a1dc1110c5e202c3fa88270f661af43b48477249a28d49db9301146150e6a1a93b2a8470e648234d9f8c5e367c241c8270f4e11dc241541d8a3a149c5a05417849a0cda6cfc6890c5e04446cf93cd904e1ecc35e876922e60ccc294866709e6130420189fc9b3f18bc41387b30d7a1da408890890666367ca2149a1a71a00b400c89a0a76f16bc3208620a6cf023c24d4d5d81da0c72474c08f2685120e0478498847323a4664865519b202246ae8391030a070c06480c709063ebc2b281c51fae08e433a813d02a608349b3539f872206142b2866f0d954d9e1b383b4a533093494c51d7a3ae1af2949ccc31add49362018824a3970e3419383a70709461e3198637146541fe1268d6e9d9b0efc2538487005a361e15282f126cd32de1268c7d8c6e023c7bb82bc91d300a401588e893430fd41f38c7c8c4b0444a1343bf871e507431283bf21e2156c1c383890cf60cb419389a11d9a514c1da49a18166031c243801907ce40bc16b85d104b1186e0fa9054877f186c1c7941d0c4a514c4d08b35134e2aa43448cb722e61ab4319881b165a0efc34193b7164d32de8e58b149343507430d8cb7135218bc3449173133e148c29089930982268265bd41d0c360e3c3129453285211dc65b8aab0c5e1af41df8b29276e19ac3368683165e4b7c31f86410bee2cca65bd42908ee361c31787d9102232dc9db866b0cda1a0c55292df0c7e19042fb8aa6996f1a243568cb7153d361e1c784771b0e4edc3388383073218bc4138f890f4e0c1c16a808b09310efe3b48783071e07d41df83c1063e0c1ca1c83309b0f0e3c6c3831f064e18bc35e87830ed20cc411f82d1060e0eec1e081f5073a296a6c3c38f07060e643179046922718bc35e461b8c4a507430d89131b0e27444e193b70d064f0ca224d87a83a0e3c766847720fe15b49db8d870ce21a0c0c4838302224e7c9268b78a0ff2dcc08893d5284d244e30d838f283a1894a298477122641fc4c88989276e1a0c4c585a90806183ca1f851d1309))) (q (ReplayFast.packedGroup 6 0x52561c891eaa92715dc08e85390a0d468608e91a0a92318dc512548f8c6e27caa46c47f1b3d522e18f8330a91305c41c244f78cea13dc7ee531fa63e1b3a9a1c3a72685521e1228330a8ab1744a2a85d8a8e317f42fc84b7896e3ed2a32c0c503d23f5aa22d3e1073a4c7a664c39925a1189e41087c310161fd42a7854b02e2198c32f862720920a5c6645435847e4132118c23104a54b4634f832707224b4215dc3910eaa1df41dd83c1073207b41c181c7052e022c15d4c9d8a763272942c80510163f543ab8335057a022c9425431821207b40e05421848a50faa02c7d926571dec1e0419f83ea46d40cf52d78a324caa968c38319b2521a8d8d1fd074e50d2866c2af066d428e08c811d03193dfe8348f7f102219943b04d118cc23442412c8250911345631988268dc70e643714c9d823a141a412c09f0ade209426e90cd0ac9209604f8825193a33a629d8ca786e63e7264ec09f0d0a15bc41288872246120c23b8ca70ade13742b28171230e522464e89c912da09348eb897f04aa0dc473a4c9d900a3f543f08ce90ade13745668c9d13e6093419a86650b9614ec8d84ce9904e1cb49b58c9d821214ec8ea4825813e120c64e856f09ba159434292d50c7618ac0b8912308ee20944e89471147520962b784dd0d0a4b54315847719d2145c27f83f9104933a6342856f25aa18ac9a74ca78c72501264ec483013e448c2b784dd0aca05c496892d70c7632745bc89d115aa2dcc31988270e5a4dac08491d50a2e492264ec38f0ade13742b281892146448c3428089193a329c28b852123aa13fc02a83e7090e030c06480b71f5e33a415182d705aa3454118830713662ad45a58b4f0d0e180c2b04ca7a88a022464e942128622b3264ec56f09ba1a145b589350d1218cc64e947522e60fe453f8517194e0c9c8ea8b6f00aa519296bc09f0906448c2b784dd0aca05c49688477230e5224a4589d115aa4b5c51d548b88ee027c24184dd0ade448c2b2817125a2461ca44948b0a2e14848ea8109136646d49b5819d011e27caa45c09f09064b448c3934ea913270ca388a2ca7fb14842958aec8907120c2444cad849a32b2241c09f09ba15bc24193fd2719521e1b89340a90b0e7482c548380ee05b2a40c2f30cb551fe53c839d158151f612691d6a8f31a842dc867ea8ef15dc9ac546399b20e0a8b0c6790cea518a300d46f0cee18048b08cd905fe0e1aa37c389070a0bec152448389061222a36c66711d141ee83d8386a8c709b43004d1580520cb468a83830d420ed283dc297238936360b88cc987320e1a64ec8051faa13fc2828517021232748b9456183ea41ea241c561013e13742b78d8d0d0a4b5431c863b0c56448c23b848312de272c12685a9100a4d544748297064247f44c044838ac2027c26e856f1b1a1a1496a863b0c5611dc24185a9199220149aa829723fa278c190824911d1332604f8d8d0ade1a1466492d4a76f0c84656c80511d33f543f0833528de172a241c56f0d0a4b5431c863b0c56120c51a45619b1a027c342856f25aa18e4656863b0c56428c89188e90d1251cc344856f09ba1a1423b880510163f543fa93b7138e1584a31897a91d3363404f86850ade4b5431c8cad0c7618ac26e856502e2428c23b868910161af43d2872f28ea23a42b0946d28e716a4865546da8e62772474c68525aa18aca3a880b0fea4edc35e872f0f4a18e431d946d26aa0a5c8fe88e913bd51d64028fd50d12518e944946322e551b6a398a30a8d715bc26e84ff23aa0f9c02a841a9fe704249444d8d813e15bc7f98d8ca80b46644d0c63913414b4631c89a10c7251aa7f9c639134218e4a024d8da8ea18b404f912328da13742b792d11b1a25bc12688050fc23b1c1fc83ff09fe14e44ce4d8d813e13742b794750b5218b4a3692d108ee3fcc4fa808f049a36341fc83ff09fe14e454e4ff3813e13742b78565219a51d42d4862d28da4b4423b8ff3145e09340478d8d07f20ffc27f853915fd3fce26e856f0aca05c47f95475813e448ca3684dd0ade15949688a350c622b3c4e58171219a2db496bc08f25ad27ee4fd85231429515e2918b40a5f3515c76352d1813e448c26e856f0aca4334a3a862f100a1f84968862f25f24d3aa3ad46d08ee027c26e856f0aca05c431790cd28ee51e440287e128ea13fca3dc3f904923b1aa3cc9ef28e3209c047872d0f4e51c2a3bc62f013e201441387e10e5a1e9ca3b92d1a8ea18bc2b784dd09fe0fe430792d0a8ef13742b7856502e211dca3b9473145151de26e856f0aca05c49b581090a0251d628b934ea19b129c243802d0042006429a90cca8e7023ca38c49b033a51be1fc81090a09519e28b9466a8db18ec04f946b8ade50127f9c62f104e1f5c3968ff2a8d314e4280546782124752a32c6a11a29518e08485170a0151860fa92bea7e7015c0298504a7db148458a53e7a00a46e60b891b8a79b18c49e1c3091f114d6e34083270d3e19fa9a1c36d26811b8e37186aaa6033d7458b529d864e0e2a880c39d22014a4e26a8b16a4eb4a743f2524f899a2cfa926c4030f55484e0d682d6a35b3eac96847cf8f9e1e4a8d0c20d038d458613886009ebf1da47af4e5b8806495a6cac6410d221b326bec4cf24ad220e190880723411ea620191d08ab318cc3ec453d82e20e1a1dfc2651cb5027e04f84888487) (q (ReplayFast.packedGroup 6 0x545e3ef8ec69f4b3e9482c55158d261ba2a89c6930d2a29a2942c24d250954467308fe39fc650faa87c11d0a761402a86c5a90c45542e82486611fc14a2e124928aaa1315c40c283912a0e19d433e946f0712005c66c90e1047251942c39181016e0dc404d8367027a070a11cc571030a08e42b355078ae206141c891b70ad25194a585505a8062c429dbc75b0fcd4a2ea1f928b25011bf637e8294a4cb202c2d49264a5bb09942f552b3a5ba1882167c06b059d49c612692b293cf0ffc24a8ec708ee09344f389eb152715dc0c292708f632a4c54789e5147a15c426e824d276d134623f840311321eac3d881710fea13441c45503880650f2a80c24d29d953f63db8820a9f7100c6be54f98c5e461aa77c3f1088d53b67d58d6ea9cb0c0497754d58ba2015c1294f73a06245440e14dab9ee61ab243dc571030a0eac1e592d5225e02dc43d85871b5541be346906ea923031c26453b388523cfa947c519105947668ec854aa40b12c482750ed8f861532808c5251fd63f122ead4970722481480885d5030a2d5ca7a94e496af19dc8054af587fa1494a7545d5a92e48148088b570baa2bd41c8928f21d92bd61c88af502e243b257acaf529be2c7c41087c329d92bd657a94dd0c6e2804a6683fd0a4a1f1c3d7889895eb2bd4a488525105917569029011072218bc2ea93b307224a3e96d920723f206ac0d294f88bab18bca4b85d5292e4814808862f0d7a1da496d8b57072205c494794d5293e535ea778a06a9ab18bc3ec87d310421f0c7b794d51b2a535c57954f98a860dcc0b454f58a86329a947c6390d3a400c947933aa97f199ca4345d58d7a1da41c894bf29ca0c7c7f08331021208fc2e985d50d8a438402881c4a02348141c890110ae247e2a72d4bf28de3ef400b802d08321752a29d2c30ba1404690294970c72404434e90db20064cec2a1928f80ae470ca4e8252a0230e449029453292e3ff431787d91066527c80894e5064253d455e928f155953d61ce93e120b2190459d54e59b2a29d2a71c5d30ba2523e02b9013a0261062808ca07163a2a84a0c9010a8a74814a4b83911ffa18e4a2987d9104e4ecc41987cb02e25394a668abf14ee521459e5453a922537ca4794e3099e0c8434a8e61106640044039453287d53965548e6114c153468c080b303b644ba8c0c38923020e12a2ac69115d543b6a5f863928aa174c02b90ec96af532c5ab8391276752fc31c94d10ba60c7c11f92b2a3db0c249904b57a40a525c1c88171030a05f4a7a836f29965394a7c81710fb220cca7d8a710d2a0dcc04291f916ae06948f686ce96af18e431f86410cb62d5c18985b110024ecaa7cc8270f9653e2a7ac18502e24814a4b94cb104e1f2ca7a94f91ffa53f2a7fc22b0bf953f63ec883329f62ae47308a70a9f7209c3e594d4a9f32c6426184d5161d53d6a6594e5904e1f2c59394cd16b14f3e05b8586a40b4f3c90254db876a3f5a9e7c57129294f1e2588486a6030ff47e252ad87f24c9a902d3c729324c045ad94971642481428c8b3ea40b289c5b38391240a29e492792aca6ff0c0413852ad8642495c95683f920062d92902c8210fd20c9c9028b65241e132ca729256a6034c049e7922526fe2dcaa6cca3b064e0e141cc86d10cc2521a9e7d3012932209c3e594db104e1f5c2c68b72a603525ca4c88270f962cd423f9300a78f4f1ca4893cf29b2149ca48934ea46f08b491b54d9a92e5244a6c93cea9df508452c54d9a69e148458653cfa92e2c648c58b36a78f53bca7a852729b24f1c9e754d98a4e0e4419394d90c5653440b891d92999536619384cf104e35f43d987cb07f213bc08494d902e25332a6cc39129b1462e346918aa9eb4894a7a54f78c724cea902d0110c8216bc90254f5a9964f549a754efa92e537ca7794f1141e2984a79c321298553bea4b94df072253bca78c47f0722189aa77c3270d12209c82487cb07320e140b894eda1062c52a75cfeb11314f1e31593c6a0671a3c81954e987f2539e31c85d8a9cb0fe480153c78d124f1ca71c6370c5e27829e3c4cf06421ab440890010f5a201c19888990b4a4f1a819d1a9113105ce0b99033001d53867e686aca9bf18dc3178a0ea9bb3e0ca6654db88fe44d2a6cd4bf1f7a51bc2eb80170d8a4382a6bc5250b1943860e090e10389535626784c2a9a7005c0168418a9a352fc7de85d2a41f1a0c2d8920ea99f1af43b483310cc245caa48c62f29215336267854ca99718bc31b8a2ca98f1824a6354c98c5e2c9a967d2cf0661531e3098adea98b1a3c3458a5ea987091495954c186421a3c19f54bf8cf616d4a3754b5a96a2a8aa5ec309077552d62958a8e9e832bfc5b98b4716e210a43208f40a8cb02e4a32543d899a495a9d7c085003652ba9b0d43d26c24ebca5a54b7a9520e0aa1ed4bd287a52daa5ecb0f1652148c56d54bb9f6a17faa5cc085004a51baa5bcaff0a362d1aa5acb170a3e2b8aa59c1c72287022c9624fe78aee04747f39143038952c62588586a95f0e141c38087295152b60428087070d52ae5139083143952a6196832f005d529e04280830389529610581c701b6059aa51c8210f86130aa50c3e7090d527e23f8626a93b1a0c19685b50cfd32762bb8c9ca07b017c81e549ba69e14ac572523f8b5e1904902923ea93318bc31b8a3a8a7b0a5c29e54978aee) (ReplayFast.packedGroup 6 0x4d0c50d86890c6a4aba9a1c53d0c5a53c2957c24d2092201441383991faa1f2c1c2833102e2199c2a64fe78aee0e444fc9493023a3f9c28081710996528a935c4d519e116fe2df82bb0baa49aa942d22d13c14a0631a8d8ca4d73df450d9167a30e4b62678ca230d592d8e96c922d13ad288e408880f0f8a3dbc9f3854c90f71a2441745bf8c5a4d3c15d453d8a7a0aec2df86850aee41bc3138689269e51cca0445bf8a7a0aec2df8f6122ce47f466c93430d4221ec5128b630c6a4f1243dcf610d1221ec6788a2290f718b4126887b0c0653b458e51679ec2459c512943914ed459e7b0862d269d33c6320860319e116fe15d8391030a16fc1c24a65a0b2459c41a45bf8ae2541c3378627284514f615d86890b7e41bc29e8a250c5a51ca29ec24d0c6a16fc83782bb100a1f849a785212812526c29e8ec68b7f0aec34485bf1ec22994512862d22e529965328f618a42149c5864a658c6a45ca2dfc2bb0d120e440c28571070a0e64532922b269e18b44f98f610b7e41aa915c5210a4e28127b0cf612862501a804d2af101d299631a90468a931524532926b142529967be852128fa29926c6c24d100a1fde3f08fd5066e0cc408486652a32141215dc2bb0a8e13cc2bb836f20fe0e4440288210f86363414b87f702e252ac2a6824d0996198ca3647f78fb220cc1c883850732500c3688a1d0cc24a1215dc2bb09e60dbc83f906f144e2d9c59f85a9049a402453c91fd052e33649a186a116ca19043fb8d94a01316a42bb900910090aee1b784f324560614513824d023a0aea915c4f306de41fc1c8838520de0e64a018b3ea0df1374a8346278c564b52300c52120dd1526346868f14c90aee1b78b67144e2b0483f857706120aec3f092811d8e18441fc949315ed14f61fc949289e70dbc2ea839109e628d45978b790c62152433e831f0cf60cb41938a870d2a1f64419860116c2133c31390a50a791806543869516f20e440c285710ad236543668b770c7e50a4300454989e60dbc2ea8b2f16f228d431883910fb220cc9158b610c4e14f430c8549169948ae1c88185070a0e6482c8b4ca0cb33649a144f386de41fc1c884f320ca28ec51385a90c4e152450e506586de41fc83288210f861af43b487d9106613cc1c8922b16ce5104a668a8d02e25362915c36f20fe540483244f389e6438633e950689e706141c8946f002e0e141cc836f20fe419440287af0ae2438408484032092197c279517d8ea61dea83fc6350c5a28ea833d4cd20ce3fc23fbc7f70c4541961b78b350b5233241c890651642189c2a48b16a0cb0dbc1c881851422093459a8cc90fb220848eb88330fd2298c193838928de48fc14b8cd904762ccca8686a120c93df631a824d299d220e3478882999318d43168a0e90f71aa47be92808cd31a6c19086688da74f747634495a2fa12521b7c5d5199221ec5b58a290c621b4c1b794f314f521ee664887b145a093431a88051faa50fc53f8b4525a20e64a014a4382e2420a474c32728c64d0243dc87b0b5218b46648a4306de41fc85b8a1514ce093434a832108fe20147c0943b09962c3c2bb88e8a273547489c507f8b5218b450f8b3714e209343498321245615dc83f8f80a4570c844028f81201241fe2668b1895cf1a4c26a922b0da1290e6648a430d3e4b441cc862d10161f8ca018a15049a35bc7638b0f07fe1acc5734a43999221ec2d4862d148641fc50a943d13b541fe664862d10f6093483f882123ae1f0c94d8a66a0ff18b483f543d873a500a521cab9155e290c349941aa0ff51f45384fd787225342664c6d30baa0e447eb887b20fe2d7c5a59187199141fe2ea86d306de3f5c43d95130c5e0e44a788a210c62546a804c3212a3a132c4744fd78baa1b4c43d900920fe461c83f836f07221f644199509291533261b787d91066522c1cc88210f86420c6648171010e3f5c178837307a941fe1b783910c5a527c316880b0fc650f4509907f161950f64028fd529ae100c28c943ca01315dc804551d86421a6c3fd487b8da61a041c881852a0e19d433e8385071221ec35a551ba09254261cc8a88a013402433a950ea91741647f88a6ca4031464a1b4a8986e6497a4f3d2010c451b4ea8485d50da653e41c889e715120e443ec949f10662d2c730951b20b12a2659c869320920e641ce92d114e5279e566949f15751b4e2ea86d329f20e444f3949f0fb21af441088330eb61f0c7308a8914da0c9c6c6829714360934a454a8990421f0c3ec883307221a4c82c8cc91eba420c366839919b215240b8863f25a216942d38385151219dc2fc548b86120ae22a4c8210f861f64419869320b2420c3d88548a1bb1a747fd49e78722279ca4f89f293cf0e44a4f87d90d7a208455a88330ed21f0c126905921060e640b8948b07091ec61cc8171063e0e12369c5d529f254243d886d314261a4c8248399073a4b444ec46d3a9f21f644198e6113ce2cf43698a7693cf53e440587e30fb220cc83f89e713d715dc64e84f72a1d279e58686d314b11ec655f89eb155a09342d486930fb2202c82488330fc61e941cc8d951ade4b4455e8aa113ce43743d84d8d87060e241cc81712092197c2a64cc9a106363482c46d39992416229ec7d90a7a20cc900453d8fb2208441987c30fd21b4ca668623073214f2a8dc39925a22a12a8cc3f90b95))))) (q (q (q (ReplayFast.packedGroup 6 0x18e43418f6d24d533ee67d8e8f051a338267dc283050a33ea938c30104e549ae26484ad0cb536ae3448daa84531a241144e739d3639cc13e8d04a46310642d985d2a32b01448ca51a7850e09ec66a417f82fe07fc0e05195872e18e434185d30b664c5a8c4cd09230f3b6c1408e9e82f705ec08b81ff03793fe626a8ff8a2f715dc7b1802f023614027f3cfe7159145ae09b8166a2cf459c54e8aab0a4a2b228b3d4b50a52149c54a4cef9d0e0e6c677400180c6000289cc76f106944be2ba90f08a931a242a451238aee14040b081c6a233082c03b50ed84164f7a870cf731d0e0a1467750cb8ae2158a85fc60912613f8e7f193e0a0df09947e34fe795822aac57a8a9c9faf10a47804f7d8126070a7b9c283051a33527b6c5750d953b1e8d3932c9cb715140b34d8d872e05f40d680cb05ee0b52678c3a9223132b6008802100ca01ac20f847496c7148c50d4b3fa7b22b842918b1495b32a3c2918a9e8f6b1ed4294851d15c91ed6586852315b116fe1268f7e847308e40b985750f6a16fc33e919293cf06142b445bf847205cc4f387b5041e05cc2ba85a30b7e12fc2c44a138cea13fa4f3c173072213740c2946f005a15d4891917b0ad1276e05a80b30769248e1268a388f6b05cc29a82388da712fc26392308c4316a431042398472187ea7c934e8bab0bd41da436f899e1334556423982e615d41c88239063e19c419385d50d960dbc369861f124628ec5b3824d080622648c487b49247248c26785a90806152494f4923944e0934a2746d382e62cd453185a90c3e2c8423f8b17057644e230fc213030a1346263912e86df05cc2ba867107221b2c83f832709a21b4c1b785a91246133c30f90bf13c5248ea808a268da72844a3e8a6286df28ec5b38a8d08060dba30fc24d080608ea2eac1730a8219dc7ee44d1864e19f40b98575072206148db85690afa0224a6d80b5041e44ba202c54121b50dbea209273113108ee3698898847353e411d83910baa08e41b782bb09a2101211cc39102e615d40c2946f002e0e141c482fb003e52e411c45d587222c5c2ea9343164117564808391297205cc2ba8185070a51bc1c4801705f608e67b98238847705cc11d85d502fa061482e89228bab05cc10983910aea43c4a5c838528de44bc1d5801f016e0dcc656423ba9f20e4411d81850baa187ca7d93431629187e59e9503163d175611d818502e20e44a7c85d50c3e1344502824d0d7a528c445c76927c5187e1c8934287e71a7c1f945d5a9f21754586950114251756a7c950302e6281c550824d0baa1a7c96883f307320c2456c83bb07fe545c3bd45d5940e0934a888a58847705cc1c8857521e20e14a3783891fae08ec7b6935a8b7f0e440be94648b5b43b4410453d8d2614f436645aba76e0afa2a4c6930d2a29ba279c69d07e5101672d8b3486df540c59f42bb899e4a4a0b9c4050a2e05cc2ea82bb16d628a4318836f16da13cc33e831f1fc20424a0e8b230aee1402279c1730baa0aec5b58a290c620e44279906f16aa4d0c5a044f3880a05cc2ea82bb06de2db4a0e8b22880b05cc2ea82bb16d628a4318836f16da4b645a042bb82e60dbc2ea82bb16f210142908b4a880b17540b982bb169617541b781730576459c5bc42bb8baa13cc3178327063e19f415d81732a0e10142bb91950a9216b434486ad09aa204440787c504ba201c7b785bf1eb910160b985d509e619f4a8382bb064e10142a4831f0b5616b426686890d5a45ac408880f04ba201c7b785bf8c3e18644f345ada45a29a22d5d22d14b915265108631245a29ca279c2bb02e617541c884f320de15243188a1714421a24290926a8a9313cc83782bb02e617541c893f1293e2ce2279c2bb02e617541c8840509e64d3c3188a0b142e2884266868919e113ce2ea8173057610141c881850ae20e141cc84f30c62282c50b894f28622552279c391030a0e141cc9507099615c42ea81730576101441395050f6613bc08481c103da488a202d41d27d10aee2ea817306de28d43188391057619f4a83949f16c10aee0b9836f0baa28d431884f3072241bc5b09343169905ce0b982bb080a28b431a832728fa29fa202c2bb0cfa432c2bb91950b7e432c2bb85a902e60aec193831f0cfa3b1c5b189db143e220c26a8a1482e70aec33e81730aee465415d8549080a0c9c18f85d5230e1af43b48331049a4a12202c1730aee152415d867d06de41fc6c68a3a82e7152415d832709e605cc2938cc914c251f4507417385760c9c27985490d12063c7638f7d144a22344458a0f13c2133c44186ad0b5616b4408880f0f5a1f147b7889909de53348028405021a074c0b94cad9fa60f6a5b1c5a90c5a32b22a4d0e10aee3b1c2df85a90c5a0aec193831f0cfa15246568b630a2e14842958fe6a1c316fc31682bb064e0c7c870922b16c5438631692709d8f438415d45bf86de16a431682bb064e16fc4f18a1d0d364384a0d8a268b7f0aec33e84f3063e09342bb83310eca1f8c76383f926b10aee15d85bf145a18d4957906f16b20e449a18b449a2334442e345bf8c5a16fc9e24cf38b6e33ca9e2c2bb06de4abc8378b5b216e2d1a9a1c4d5104e500c3e5839929121532957c2bb219628b4126863509e61a243078f7ea19713cc82dc62d0b7f16a434490ca8a7b416c28942bb87220aec29e85bf0a42) (ReplayFast.packedGroup 6 0x42fa9a2c33d25121d7c7b78ff09947003465188ea9be300344758df112324d1429c806b00d20194008801f08ea103c4a38259049239442868e54a68b003447580c3017e01ac03480650022007c29c836d08ea22bc2078265128e09644a982490bfe161c32b8cfb1d0537c629c8ca380d601a403380650022007c23a840f128e09641248ca31be142fe3438673209218cc4a38935881e4c9a498d3e122723f1a496c0691d39242603480670cf619cc1b348f5a2c617b2442c8852689236e31d83170cb5221644290bf12621a2c355880f1ede365449a4885801a525c46d860f28c624b447a85b1264e221448483f929af468c40894b98f5a3f0aa4bc06b00d217fc31f8ec6a92b1a84105867b06d54d369a685d6a8c7183c496944f8c724f7e20792ca927323dc480851912711886316862093cf15c44f353d78aee543a995c62d2a1921b60f4886ca29f03448a740318c7a00c2472c56f11c94a8e34f837125451b6e02f86daa19b01247fa42b5a19a0ace15982b5265543363ec88050ef63f5486683c0861f0c5418780caa75f16dc7da539d80aa10629acc0eb20ad493e29a908ca46307d42c74d2fa7ae2b842958b268127024c9ce4d1f810a02242b44d178786345c68f8d2ea23b0d3433f51198cea19dc0834fe78722021404380b9017644749d74f4181b6026a783c5b3081a1742747d2310bb1363654c86411535359638e86ec8be717cc33f4d27872a084c8a5420b8d4217f20d5c62f27e100c62da824f0ba50086a4b943d282600c42d88639200650f499d825108320f948e1824f1a4e3a3c34185750042009c1cb942d06ea359416a926b0542082c07389db04e217f433b83850a8a06ac0b74d65872e0c64160901d0bfa17fc33b864d1b1a3f42018cf07287a3a3c31c83971aca0b6412882d524aa00c4693868329f615149b0944f030a0e042bf8fe71dd63afc9ef8281223234b2783c5750c7252e46b2c639287a3c1c12782511aca00c49fc83970ba219ec2d98e5f2a353c1ea738d65a87a0e5c31c86831aca49447cc82511eda349c20c82c10d064d642a293611e0d3596a1e86390d0646642ba85710c7250f4747839705ae0a5c1fc80311aca174c2d9924f0a8a4d8422184ed0f5a195c8d98f409acb2ccc5908b3508fe3592a27c1c50386535c0a8944e806300c4a4a54138c72504a783cf0d1a0a0a1474d4ef78b6a365a018c0310aea15c474794632a3215149b08d9b1e0e124477b551ba95200bc0c08fd0aa33481404f5517805e0604a575463a87a00c42ba82a71d1e18e40c794630b660f942a293611b363bfc2e994b91e1a3e64682951388aa2052a31c57526c218e4a1e8e8f072e106412882d724aa012c01885750a8a39ca018c0310c72518c2d985d0a8c750f46938375006215d41cb86390bb20944127854529720c9c72f8fd11f3206ac0d29462a76f06048b3c117218900c6693943d0d06459c0184d1b9d02346c697516786ea0c9c2ba839707d60d341c281ab034a3e449db4031a87a459c2ba8571072e0a9c7478639031e1064018825105b20c1c9b085452346206c3c18fcd0afe0f041dd81cf06ba36b27e6cfcd2345459e693857522ce468c4078f6f1a4e15d48b3857107f20dd4a1e8397064e544c1b78aa71b2a2aa2a89c8110f5a13b45118aa0a303076c8c055098c122a62a83d4c70a3a14a4a82c60915d52b6656c851d0a522a42a81c07702cd540631c868329f70e447b654f18c6e1f62a6dc63727053b2631b88049cbf021404383889b2f18e42e94d8f83d20e126bdcd7b1d92365c1568e6a9af735ec15482af1b1d35ee6bd82ab1cbd536689f8566a9af070c0a981c4a9ab02bc05d831ca9a3161c2b35035819240d2a66c6392006523c99d549181665242a5cd26b296b4bcc32d54aba5e649aaa4dc0570ba145663048afaa0530314814512981da44a2893d2f3225940d605b831c9a4f18e434183951eda18e43418d270aee4b52693c6390d06349c96a422f8cf608bca6a4d27841a349a774c0b5224d3ae601491589a4f526c1ca8e8f0c7205cc18b930f05aa0f6481a8381037a055c08b815b26c23a3c1ca8639062e0b541be83990ae2526c244824f04a249a434194ab27f200bc2d991c30cfe1a1c9928b7316b611fc75c8d2705023ba2a55c639293f1a248d1880f1ede417c367549b8c723a3c1ca947302e5522e1328b24a91303c40955473862e0b62a36c65b097e5022a32c61d0535508e02790309f5f508c1ba4e8f9d1e50f404a80930c721a0c1c88f6d0ba2176433d85b30b6a0b147dc81811f5d518e8d3816700ce00baa27cd051dae0a0474d543d8c721a0ca1dc3911eda05caa1cc637269d50c61b19423829e0daaa0dc2ff04e550261818650a7d30dac1ba51c78d2a471a9efce471e460ee47754faf9f5e132268fc44d1a3d060e2b884e503064f7c9f3d3c70ad1493e15d924ea7bf15c48658565090e060c7d753dd8576493c59053d98cee4c34a5453c58c1227fa9dbc375064e15141f5835302cd4d661ba832707d60d341c1417d82fa0ecc0ff813703d54d0e35092850cfd4c5e17985f899df18dc15f439b99de33141cd8e4e85230914148528586524a12747ce8f25b3014481852d183ce05b28d3c13502cd33be8d38ceea55f129ca5052938c5e35f2942c32b005d465625584c89d1f46541648093072e)) (q (ReplayFast.packedGroup 6 0x434457832706cd04360ad81090a2e179430c894f0a7a0cf4496405b844e030c05f858703ee221435181f102c2145c035806900ce019402d884127f21a4c29c8901021a044c46592a10d26145c457932500d20e641938fae822714f4006806900ca0edc1b688af024e044c19e8ce11be23752089cf71129e044c313453d899a1a4c035806900ce0194289853d195237ec70687b9094a179c06a87ad1e8a3f0a313c12703f23384349833d2649043665e8dcb1c6e390c6f78035021a189a351c2270a2e030c05f8587110a019c032816503da07c430c85e58bca240230cc693108201a4033805b099a163c3e987d50fa21eb43dd8f6f1f864674289851120b2010482984d90732232c313836111f5089e30c80c3017e161c035806900ce1a8c34487632346203c7b7877320b23cf475f8e111b6a5464175850f268a03c40ea8129044e43fa3b9c6a30ec6186406180bf0b0e0034035806900ce3cf475f8e111bd208a443d9345094a10d407881d50f223ec409547638d462214006861900d6019c032852111ee23540b381ed08ea103c433890e8d47221430c806700ca1a8c3b1851903e224049fc816723aa07b44938773073216443e987c5210605c444e85030a0e19f43648384913b103c4a388678c663fa23b9d05910721f5c2c8476383ee1d8a351c619018602fc2c381f70d461d8e7ee89188d472214035806900ce019402d869303e222f479e8ebf1c2236d442080350a1e03c40b381ed0c4e24048ea89270b1e1f4c3e887c51ede089c7ae908320b20f8c87d87728c4f143c349858f0fa61f443d68f6f044e3f0c82c83df21f6451230cc0c3017e161c034801d0022007c30c8123031e189c45e81f112723afc006828104fa3bac73f8253054e0b2440a8dac8c4f186408488ef110a07c49bd94271231186606180bf0b0e07dc442862703e2186448c86a3113a1d8c0849005108b326441947638d4622743448109017e01ac034801d0732328c1c6811d031a4a241c2875f0ed219ec7b7881b265a1aac31f86091bc91a8e03480670d461d8c1cc832706d51d8e80288390fae04741b68855116e1c860fa85908d4701ac03480671e023a741b08909073241ac2fe85e11221186631381f1018602fc2c386a3124e030c05f85870e42135434981f1021204743b188af06424a243af8f6f0f861b643668f5d0c32256a390c06b00ce1c84702476383e2030c05f8587110a054c1b693392442391a390cf0b0a1a3c02351c8bd0d26221408480690a423afc13e94068c4f030c05f85870c4e07c426e856f0ac611dc47281f7110a1a8c43381f107f222140c787210a3e23ac20791ef128d1c860f8888502124fe4785840f02a6251c723863326723f849be8321115d1a8e34984dd0ade15940b8810900d601a403385211e7a3afc708850f20121a8c8b8929710f60c9417581d5228a1c841d246a380d213740339193108a0c9ca87836a8c4f07c426e888503ee2464a8e868909ba15bc2b28171021201a40338627116e07d49b587630d461c9444e831f1ede4fac1b546278d0a4df444e862728e91a8e199951d0ece1cb49b541f783e207dc351888512a6148445b86a3260e3e7c44281f712a6148428b806700ca21540b381f5234a04243b189110d422272983c1f712a619d44aac517232623da4a9c1f70d4619d4442895512a64ce24aac6a303ee25547cf92219232030c05f806b00ce161c6f7850d1c8525560fb867512a7246428b9193127107dea92922103e2221434381f72a4e240426693070a21179629c93f883ef488499181f127f214e4a9281f124421a8ca8f80c3017e161c2f288fb0d42254c216833900d2019c6fd932310822214032890112aa0e641cf83a106c205840ad8e371baa07dc08686da92ab25544a78ea703da04241a6816491f7030405f8069115e0ed447d45e5aa4a07c491086a32a3e221434395271202179445792a1873a4c922f2c4cd10821a1c02d83390d42254c21585e70bca1b3429e883310721eb440387d7233a518c191858f02264a82a93d22103e24fe429c9323818602fc2c381f126462212433d19310cd5496910952383e22462a90cf0d1dfe178474d551f83e2232aa8ed1b710a94886442868729c1136607884d90a25328e91088b690ef06141c883848d4721dc65186a50d0e1ab4351880eaa37003446a487799462214290851711ee14ac46a80c3017e161c35291a512221a8444e832110ee0424199875f0d473dbc35148778cea00440589193205e1a1c034806700ca007c280850302d6059c36286c9081e0f4c487825905b218cc67d85bf10ed464e2bb9192aa3301a40338ebf067a3842a87c39910f54df61d3806900ce4df2a86d4f922e5525e0889288a8d315dc08e9468a8c703dc07884eea34b003446a806b00ca145c47b8475001a23541fc840f234a243a9c0c63f04514d162f39380a01321ec19e900919f9414e0338065021204440b2820d10cd37c6088811303f303540fc905300e1328e65181f11232221449c8df0a64701ac03480671d7e384479e93230d0e1b44366833d0bce22bc35089529be34c8c351c68700d601a403386d10d9a0e6431f85ff26fa1a8a651c1f1001a01ac0348067123223ac6f88ca31bea3a5c28690bf8a723a6a651cdf1001a23ac034806700ca14e40b5810919464d1445783610732) (q (ReplayFast.packedGroup 6 0xe1a689c38d070d331e9458cc71a26257a983c0bd0172162268ec0bb0172021c042834919cd344e0448d1d12964c1c260934511da0ffc6894cc78d3a1ad41b880bb004a09c466d8013198d4d160138013083e11fc93d892aa60f02f405c9346a59f34942ef8cdaa51702ec009802504e6336c663c27f04b2331a622d3ad20d126b6316928a92ab0e3c48c82a3296d2466017818b295d243631e841527111c5616b80df205d0f4e192810b066507fe33886c31cbd07660ec816a825b07fc983812d189d07fe9f586810cde21544aa8918825b1c5409683d3060e07b498386810d0a07fc58b951f153e0f043bd877d2002204c96741ff8e2a04b41e9830703da4c1c341868109d607fc2938b4d156e09241e0877b0fbe1d863b086650b9107fe9f58715025a03a4a6b9345135a24340ff84bd27d104b638a815d2a5a4d14983868117362fb4622803501e2035c09654d7a7d654aaa53c6c10d863acc07494a727d104b603886eb0e1e535c0968c5506720f2c1ba53e98cd619c4340923307a642a49f4552da7d61a04342844926c154ae340868526c1548e1248b2ea7d71c5410793eb2a4614a408884c11329548e38a820f27d64c1c34186852a4554a6347904b287d54961ba8c4ea68b1c549838147189d4c5e124824514511c56a9293070e2a4fac98b92c9849254a238ad52509d64c1c34186810e2a149c5a682490c663eb238ac1092a4a13ac98386830d024b2438a824926894b2636186c1038e022ca9586830d024b249a2cb4d0a524d12964c633093a4b242e6552b8d061a045a08b472a5318cc37255278cca0cc2a92d3070d061a043428b172a472c44a8f86e50c5a2c52a8fc6830d0a0924588551d8d06012412c822d04aa1b0c35f8d591f320b52a8cc6830d0a092459150afa15e1a8a812c2130b45171681285c4a63b1a0c340931d1395535e0ea9488a967169c93353178d064c5aa31c6810d0a2b8c088899ca35b18b48d653eb8d021a1458b8111136923de3408685019623dc48c50ad809642b29c9d0ed0196078c804537d8c7e4cb29bdc6810d0a297c5458527098229f298ec6830d0a268c29389c0a62f04444d753078d021a1498b84eb260d4c5e99c81090d061a049bd8b4d0222181c30889b516a22bbc34089190d7e2474336866b097a4df40ff931d21da4c5c32d537d8d061a045a686330d821b0ca59537b8d0614a4293860f16824d162608ae8a6731a043429307a60e2c5a991c4691ab14c763279358a637193c32d53078d061a143078b10935b1a144d68111161d215634288ef02222152631c50d18c54b76350836aa0e71a6496e4ef592a6451c32d4e079d3e381c19e8ef4852341cc14852e586421a6413294870bd61f043af52a781f620f289ec685072e44f28e8d1d126ed4a861518fb8a1e7005c879529786aa09c292dc63d0ba5363e0f18d8e9d233a4498d8cce9d233a44140827d1cd93a4672c82871d21329602e8ca4a4430c8c1994ca580be018c65251ef851209ec67151a5805a009400f8017072252da8c3c22b22a516fe34486350b7d45c6342856f0d9544863468fcea21714d428350ff8d8a1b2416a48fb8aee23ea7a0c0451e8140ce2939032a1f7015427f4fd99f8613347ec50998aee1412829c08705fa4d62804c6c30d8207026abc1970322355a7a6cef10bc23a4a79dc4a908893b6e75e8e771db609ec74f4ebd9d7a0a2413f8e869d7b39941418e4e9d770ffc6554eb1a63a4afa70dc5331fb935ae6b58ebb1e72179c7a64d6b9ad63ac42ee8ebc9ad717842ef8f3a9ab7356c0ca81911ad5356e6ad81971c3536f66de8d489b7336e469e4fdba206372600c80769b7f35346df81931b91370e6dd81931b8936f66e381931b7936e66dc81931b853e7e124824513b908c602482309eff4a9c0654f3d8502362a723c03700e1379613b827306a240326dacde5098207b42b98db509f6168c02a86850d8e44ac1ec81e90752442c31c9165004e106a721c033012138de07a812a9c2318e496a4dfb8a8e06326f8c38d07ad0f3e1e7912a9bdf14342964de988c210fa6f2c5730d0a4b526eac3e3094210c26e5c03300e136d60f68f911acb15cc29a816f0b46059c280836d03ce4b92695c0151a55251e02b802f081a251a695c02b08353446024825904a6328e31e85d0993308cc17c827094cb2da4595852716ed12be25783ed088d256e07687cf88d201da36bc3e7278d192e3e7864a837f18ec0df44d7a06e1b5c26b948892a70c0413b494f8af6129c2b146e59efe197468844f189e21b9467e494780ae096a418c831287d24b602b9471124f09b412949118a422992487c4cd0a3a4e4c27749018cf215942b483f5278d1b4692d86d091f73d8c27f48378fde20da465c393213122f631d92d4916f1474a6b48af80da43848c3489d80ce52bc080802e90cf179c2ef8f0290831a547ed8ff08f7318cc5bc4797854205ca3b9c3e10086003a3b1c03501e6064406a81751aca01c2385c0e700ca07a438946a389420f8c217462788c2442230cc101107917be01a870a878f0f1c36545e588e6039c29ec5972329030e2f780c30685089e2b78d2a83e31eb43cb41278ae243c2089c40f0c7a4b2a086c0d5100600d489040c38a1e1b6202dc22700b6221428b8fcc80b7548c11380c3017e161c0fb888500d2019c02d815b03e2) (ReplayFast.packedGroup 6 0xa2c66a4dc19f7207841c14d818b3e20a2641c2070b4532066e08d8119060a0c6404d81850a0a346c04dc19b323cf46464dbfa1c24622689ce31262632fa669c22f04a932ce0b18830996303848ca495192a238b41428cb092a30a2c13f8cb28b0b161405e80ca907f20fc4a88ca10502375a4a8cd1305063252418ce9119a620c44a84dbd8b822b72669ce9105120a2c13f8cd29b6f18dc15e4d6d8c664a62675c4ab2922161a4a2c69328a92476499889891130394440c04b00ed02ee2a0857e804b0444a218fe08037009400980af0176006c35288810c72251444482a7063a24741398ceb04a60dd475e491d911222041538013004a2472444c945111202ec05c8cbd076a4a2a444c013004a094c4444d698c5e528a4a2d269110218e4427c013004a213c45848c388c21742440c01b0c1e230c4a29269110218c4458831f2985230e0438945010a230c6b48cbd253a22041cc93cc9ad3006c009802504b21a9405d80af0106021c13883751db60c7465d838f05ad359e266851d09dd35860448087010a0e1c1c586c90cfa15a2694c1111fc1349623f93549a3b35846df4d0b881e47c48bb45318ae614c48e448898036183c304888129ee222249ec083010e446a48ec25329ed24167588e608037342c00d927b1256257c317847f123a3e0c7ae43bf88fe18bc959854a8037342c4af801b077e241449e84cd123902f605e80b901120214a68493d927a2414211862f123a146434994fd0a21342e00d80bd004e342c2234d19804e3ed2689c285051a373a685c0bd004e006c7da8c858d3a3fb25abc0830046004c042812302a6070a458c38d1cbd0efe00d80270982440a12dc6770cf617da00dc25b00360efa457d2831b6d218e6b38e17032a370200dcffd003602e405e80af01763dfc4318013004a0ed4945831d04a620c2431c0b901764b6c04380851a262d5c6734831850a0a341458e4c877f096c145828d050a02ec0578013010e009404283bf10624a7465e831d04a639341a48e649063096c142828b077e02f405d80b9003602bc7bf8375115e32ec18e8831190a4a2a1dfc0852396344c458839906421a547ab428f83ea501212dc25b077e0a3c431863919d533fe1938e5e99d702f40438085253a502432d4cc78bc2349265ec087010a32f2431c3bf017602bc043808510c60c7465ec3271f71255e260821c919f06546b44863877e02148e5428f84b6004c01294f704a6096ca7b823f077e16c41058863060e097c043808524d24374467828f0e861dfc1dd83992539218ea7b8cff24dd0efe663886304b60efc05d80af0026021c0128085063a18e468983c50712213e129867b0ba50efe12d863d10c60efc4188ceb010602147ee86b51fda056c0b081bd18fe213a1dfc3bf0c7a02bc009802500ee20c42a18fed23ba19cc455cf911a2120c604180871162255c34c826506424a2c1c7839905ae0cfc11f8830877f02ec057801300ee0c741df8d1290c7096c4318cbd1a1622aa686cd6d1b79342e67f80bb017202bc0098077076a0efe012801304a602ec13c80bd29ea5024458895f1126255c1228641077d33fe04180870c7a3342455ccbd10c602ec05c8087010a0ed467388ab0cee402c4ab4cbd90c602ec0128271190b02ec05c8087010a3304673486390c6096c4af88b1010e02141c58387251619ec36388930ba618c411f91d690c7096c05e80bb10c6194431c865a915702ec05e8651004a09e445592ce90c702ec31c88629157178465e48638b621a742fe93492675213e431860b109d096e12d88ab190933461c782d4990b32144a5860712ae331e05e80bb0172006c0578087010a3dfc6688cc18cee479a642c0bb017202bc0098087010a01dc7f694f50cee0ed41c549418ada15a2455c25b11561a7c057801300ee150c7fb48ab929602144af862d268a22ac8e588ce91570e640438085064e3ee49e1889284b722ac6428cc70176004c0438025010a0c9c7dc825b128217843038881048a09cc6604941802600940438085064e3ee412d91fd017602bc4a08889049a09cc18e8951a62a3302455cc85198e02ec05c8ceb197a17844a08957115625443168cff20160ed267fd28b28fa222266ec0bb017a194265ec0bb017a194405d802504f2022466e8087197a33942ee895099d719dc05d80b9010e0214668cce7071532f6668861d19c9321605d80b9010e02146428cbd0cee1a846734cbd997a4c1c64280bb0172021c0428ceb0cf6339c7fd80891256257c23f8d2899d7321405d80250bfa4a5c2fe8c851a3a32f49838d06997b32141cc8089010a49ec65e8ceb0ad64aac33a86790cfa17f468e86b5123a24f44828f7110d533ae6429347197b0224042856d0ad219d433c867d0bfa347426086b5129618444764caf832607ea642ccc719fe43749368caf190a32a2657c0bd0172161c34e85971fb932169548c8503aa176c0318089010601e404380851a52322c6578ceb09420b9c685878d207e1c74820922901a2065465e8153193d342e0448d2907c61284013801308621124226841b1a31321668780891a1a020c642869d004e004c9a384f31c3610742488d0aa68f02f405c858699ff33fc9a2c085010e4a7267fccff1a260dd267fc087010a4a744588cff1a26233a67fc39d19fd344e04380851a254a2e0438085071e)))) (q (q (ReplayFast.packedGroup 6 0x7244008bb28067305461382c11c761cfc0218319062e0a9c04f8033092220540c78d7918b500ce019807b00ba1a1461c865718da31bc1748071102a1bac0c787851c3e07245ea821d0982305a04fc685278e027a613cc150e7e0c5c1538ba718ae20540c78d791845307e0268122982f1a0c34294630c1e3e8a5f8c0510d061a145f84c158592020c39f83111fee01a48a88c228e7f0c4418b873f01aa033c600907d1749303602b841e97fb01540914bf187ce107a3a4c5e118291cfe188831717fa1cfc6008c0920fa0b045d28e3b271a1244606473f97fa315c32b866d0cd60c4418b82a70e7e17e42fb806909522fac3a4846717e2306c83e822b229a2ec40298815032e2f425f8c1c900ba00e45f882c30592305c61382e92852307c99b807097e301b45f8822b203a4534029916a97e301a41538ba7102a064c5f890d118451d2625486831f6a3e9c016801904b2306c60f8749058612445d34749984e1a0c3428c172852307c30e8b0308062b8239fcc570cae0174341868106221cfc034925104e649546128c27005a087c60b8749088630742ee8c2e8e93195c61382e900fe0a9c25e938d17d6307c0e4861d09461d2239fcbfd18ae195c18883171fee41f41608e3b1856110c8648c5d1d2231e46198c3d18ca0ce41ef84a5103a179c39f50c98d061a043b98c2f9612183c5804c2b97fa3fdc1608317062241f471d84bd090e30ac62e8bbb092231b2615c28518562ea42488c2e97fb195c341866d0cd61a14188841708c217dc5fe827327563fde612828518292ff63418685002e43225f5c6830d860c6431d878f2156020c93140438d061a0418c8317002a00240218beb01f203ec7fb837502a6045c19c8bfd17c22fc4600902d01aa3ec43788c571b9640bc5d34bfd8d061a1486980431fee2fac08b8153002a0c647ad8bfd051631727adc0d5019e40bc5d24bfd862e1a047fb837506722fac07d80f900863d6c5fe517785162fb27adc28b22ed2ff618b86811fee0dd419c8beb02b603ec07c804317fa315c5f48f5b1c8d45de22c8e470dd61c3c870cbed205a2ffa7fbcbeb01f2010c18b831921c20074011878f22ee01b47fb816ca2ef045c88dc4bf043943865f580f90d06002460c804300520c4487081e918994386335867106ca09c4631c27d18512fae021806d0d06002407786710d0219bc18b8c63039204cc08381d702ca0dd419c8beb178a2f84600803502520354867cfb10de2402e62b807097d7318c338866f0266041c18b8681008601b40eb816506ea0ce40f180ef18ae2fac3758e4701aa3fee1458c1297d70724387812917d5318e631801d00461e3c7fbc6810d0a12f425f854498c7318c0218683001230841458c729eff075413e8c53069230c2633c6812569318e28b804300da00740118319062230d406586710cde04cc08381d702cd30d63408685097a12fc9b04be791c204b25e9cbe10a1a3072470c6830d022384a8c851d04922db2470c6830d021a1428c85212a4510763418c1918a2312c5f28c49185214342f382491691010e18c841d062e0c4402147f38a1a2faa30acbe718c22f4c631812c8087005403b86830012007401180290cda19ac342865708d2433c26084bd08e617dc0658273039204cc0218c5d183609fc61540438cd619b42fb8683001203bc3408685008630945f08c21183a1dcc2868a6508064ce2021c66d0cd617dc02186151d2231e45f68c6518660ce402f812907be08842f38fb10842003a30ac5c10c2a1dce3b985df0bc2319a3b9cc350bba30b230ac6830d021a14532827f1861107618b80150d060024077802b00521a141888b871d620ce409a8b810cae315c5cd8f7f170a073409487170fe61074260841f1722170430a827304fe2e2230acb9b0d0619b433586850bb617dc30a8467172e5074a12951e883b03bc18b80151d6204d45c083390622315c7bf8b85039a04a47d88b9b0cae017c3418009170e00ac336866b0d021a1420e8b910b822c1447082410c121dcc5808b951f4e17da7bfc01d004645445cc4f718a3a2ba2758c68106ea2e32732c133020d39363358671026e0daa62bc3171cca393475884490cda19ac33886c30c76195c2fb8f7118ba315c228845518b22e440b18d59029a3d5c1b34f718892385a7abd25524a20b5a758c68106ea3a446248c4708aa3e445c64e4d9c9a39942248eb1087e2e42758ceb108ba399422483190d061a1420b90f918b2165c62d4eb19cca11243418685082e3172732c317054e3ac4036805d08b2113c22d8c7318ca3a4419c8f57029e056c0b08e6517b6304c07888030dea3ec45dd82c3059230f4612942900fe088c3b98c6c9eaf3ac422d8c4e9e7b12a409b8fb5004e2002758c4490cda19ac33886c3062e18ec7588b9b1d22195ca8e8d591c9a17dc16b8c6524aa112c6398163029a0d9a758c681062e11347588375189239345c64eb188ae1134224866d0cd619c4361863b1d622e4c630865702c654746ac814d0bee0d9c92a82d69d63112472686571d622df47d3849117293ac65ce86830d020b0c1648b8b170e1704a148b950c3a184c5bc4e918d02549271dc02d003238ea732cb8108b62fb2726c44906323f6a718c019220538b60b18c4e9c2f1a0c34284169b9f331473b8e9f04fa3422662cdcf050a09fc6624dcf9c9e) (q (ReplayFast.packedGroup 6 0xc4431d8f570bee20041ee84c108c2238414d8b9087bb1b0433886c30d021a149b08d8f0b4505fe01b866d0cd61b0c31d817f0cae0f747ab841d0bed0f760ab8f9117a22f6c5eb86810d060b246ac8bc50982238414dc5c1267250745a6417f82ae1a0418b803706ea0d241a782a708822fa40bf8c5300be03c440182c305921c4461d8c21208601fc11182e7053600fc36a83dd0cae4e3463a861d18d1110618b868106ea0d3c336866b0d8618ec0968657083a17dc9288f571ab213045f38bd2883b3e2c00c895a813f1a0c863403780660a9c01b8b89013e30c4614815702962f1c5f1812d0dea14345d493231859027e0b18c28806f00cc01b809f03ae053c5c641d780ce0c5c0198eb1026e2fac61a8b96813f00dc09f814b179a07b401b8317027e05340d1814b00660c4404f8c4a8347019c36085a3097e079c5f5409f83da1b043618307054e2f9c60c907d0582071c5d68c3701a2065c8a7803b0df64c7437c873b212e181c37e933c806f0a9c01b81a3013e075c0b18be50dea05640b18bcc83af058c5d6409f834600dc18b82a7013e075a097c1cd0a1a04ba0ebc66b0ce2319c0bf815706cd027e62b81a30cae19ac04f80650ce20c641888317186a2fac05c841d03ae0dac38586150fe604b45ec41d78cd619b42fe8e9103ae432220ec66b0cda17f43388157008e0d9c03b8e9103af1dcc9bd41a3813e00dc019866b0ce20c5c1538eb117022e4c5be8367039a1bd45bf815b172e143409787190f2a195c62b923d1739027e01b80330d8219ac33886c30d021a1418b82a7013e0dd41b581a317022df437a8b7f16ae01ac88b8b98834719ac33683190cae12a423485f900ee0064220417f976e2fa437a8bd6813f00cc335867106320c5c15383671d622eb45f286f5179a011c3e74037806e0b24019817f2646027a0bfd323170d00de32b866b0cda17f433882c9058608f4019817f1ab200dc239841c82ff2e1c04fc27f173500de04180430d8219b4361866f063201940228d5902ae3e4401784bd07ee2fac817817f209d00ce0d180d503ae0c5c3408375006e0d2c1a48339013e00cc0218c571c8e1bac387827d0d0a2f8c401902d178e2fcc0d38c1e8347075c18b868106ea00dc1a481a3006609f46014037834600cc7fd81d70e7e053c01b9177006500de01981d70e7e056c01b828b17b500de06a8033062e1a040eb8375067200dc86788028e7f027c16180330e7e0a2c61e473f813e01b4340831703ae068c01983750e7e21540b386850086307c0d38339054e088c4a680d50e9525366038bdf11ee2fba3a5c0330e960a2c62a48f791ee40b23a5c033044600dc153918d0e961bbc805485582820d3c4ab473f83460c5c34081d706ea00cc036810902ce45ac033834f17d630d413e8c3083470c5c34081d706ea027c16180830066010c338831902a605840a381a3040e083c39f8fb90d8219c4361866f031a0e0c4a7834927d201ac42a827d17c630b42868c308e7f19c43618ba10705068e0eb8681062e051c0b0815306ea0ce404f82c300660a9c39f8bd717922efc4708223129a063c0d1909117812e861a4895784fa2f1a4a6ceb30392076c0978bcf11ef1c44821918c8e7f075c3408317028e05841ba8339013e0b0c019803700ba0a9c5f38c3b17d201fc11180f11efe04a438890430daa1cfc75981db231a314a39fc3dd0d061a1404a841f18b20f7c1f08c61285231a20ebc0330516313a04fcc570c761b0c019823f05ae010c342831906220c5c153809f03ae1cfc091801100aa23dc40a894d09220a2c6368c13094e064c8558bff03c631da4a6cc0903262fe48688c5a91ef0a2c5dd473f806e1b043618681031e070c40a8ba501aa01c437586f10e1e1cdc1c08baf039e07ec5d6858b06ea056c0a08339176e2e84470812e83af021c0aa8153027a1cfc0ed81d7031e083c40a8bb711c230d447b41d78d0a048c00881d68e7f19ac33883651932318a0ebc1db2236487a04fcc570c761b0c019823f05ae01740218317054e027c5cf8657019e20546e58bdd031e1bac0eb8bc31af22f620ebc18f03262f041c08bcf039e0bbc8ae8bd5107a2f6204fcc570c761b0c019823f05ae01b4360868106320c5c153809f06ea0ce40eb81c70e7e04dc8b5894d182e304c5dd86f517d9253636086c3038e1cfc19c865718ae00cc01b823f00da19b433583190c7611b423380591eb617dc0388f570dd6393438781e10516438239fc6570c761b0c019823f05ae021c336866b062220042fb8f57051609f461941d78cae021c336866b0d860c4431d8161028e075c40085f71eae1cfc8648bed18e63194454c50d02591cfe3418685098212f465694a683af19c40eb81db25f9027e5d68c4f102a063c0cb8195182e30145fb81d712ad00ce60a8c27058238ec3418685181a1a0c6139261182a1cfc1888c570066027c32b8bbd094a2ee44549150813f315c01983170e7e309c60a82c11c760a9c40a818f013e195c6bc8c6b0946124462f4033982a309c1608e3b0e7e00cc4a6938d1769253632b8bbd058219b45dd8bab0d06498433583110c3a2ec44008bb30bee1774928894d219212f45f54bb183ba2ee2019c0cf182a309c1608e3b0d06498402e831100662eac5d8865700fe00e45dd8bbd271a0ba45da83e100e21bac3c587852416) (ReplayFast.packedGroup 6 0x34f2454c237083b200c63d42df8046107416f8b7f1a791bf637e88a896ff1fcc6a84b7d82f212842a3848d1a951fce0018283050a35043f98c7a96af0a0463d495b819a032c20ec4ab1a9d0bb697e82a485bf1074014827082570b7c16d802904e20b7c1768d5305de04aa176c94f00460b6c00e82df005600540148b9f29520bb413985f38be217ca176c00309ca16246a742e5a5fa33641c542df85b600740118029000634f416f82e51a8234fc176878f05490bb669e82ed12af354c4a7c4b91a9d2536350826d0bf123de194916128f122ae17b90568e770354038444185d25192134c2691a82354407390bb051234ea134c4ab01ce000c6a8801b215209a469e4435a20e039c6e4426984fe0a0c69d8f991a8104be81190968007000c69e80b3086a31ec1df8d391aa209fc6a18d3b02c642ec0a58d4d08d2110469a8d490f223ec40018d3d025e1cec13448a9846e31ea220cd51086a31ec0018d3d089211cc234846f1a9a35246a385e1086614346a781e71a6910d66a8800307bb0a1469e4269867a3512119c0d901ae34e41df8c7a82570f746a24003825634d411b8002825704ac11980028257031413880170166000c03b8469018a09c41158d3b0256354414488f6825735240628271002e02cc0018077089209dc2ed81c91aa612946a181631a9a143421a87911f6204ac4a69218846708cc1368d5104d235041448d3b009209642d888aa84670efc69c80b3018a492c13982771a760ce46a882891a8635040b1836d063a35341198d490a1a04bc38c87950882195c2528d52800735446a781e703ba34d40018d388beb119c7d3400398f603540e480c5017e02e45cf88a91aa6253c1458d3b1a8608ac9a492510bea0d441a283390bb617c46a4867f08aa353c0f18d37243240b492987191f62351c3ca86f10daa01c427280030862128490e494f98f60a346a048a998f603544548d37129b078c6a745f5818a17d492548f78cae3502454c8a918f6253c6a484a511ee25324a7cc7b129e23de11588f6929f03d44548c7b129a128c6a588f707da072406380c518f64d2419c92531a8e11847da494d81ea01f40e480c50e0122a663d82ef05c635146a088a911ef0a2c69d48a987664072451c4b51a9d1cfe25e90a88e7707a46a744e783d21cfa1dcc0ed1a810be60f2813a84d30bcc0348d4306920d14072836d063a353c86892fc820701a41ac867f07d6040c7b184e683fb11a46e48f8c800f0be469f807f05e6350402f82db0f0a1cc406480c51a9e161c2c5859b1a720ee40fe400583aa017c19e80052082414439d800b04d10016002800711451cf616d82f305ea34f46a28225067a09a439e92ec90ab07340e78d3506b63512401c28d1aa11fce03280e501951f3e0e782e10f091d2e03f82e720811cfe2568c928e170fc47c546fd850a354237dc2811a811be61f68f8a8dab0fac90a46158722452a119c23304560b3400b895a896734ec1448d4088834bec7c88d46883f0bf42598487209e00b42ad8887054910761a78d4287bb0d246a143bf82ba350a164c2831aa10a6e25292e11aa508de0a58d4283af52f48ff948683470e3c6e0417f955604444c8414d832e205201fc4d5077d00de01682371b2e107a019c033006e00fc5c2817f02a605840a38b7f172e2e04096850d17262e64035814c82ff00cc5c6803f806e1a0418b817f06ea301401f815f18cd00fe18b868102fe0dd401b8c05028a2f9401f8bcd00ca04b42868c49189a05360ee814c82ff00fc03280370cd619c40bf815d02c6052c5e18c0f17be1104096850d06d6302c60881e9029905fe01b8c0502fe057c625417f807e2f3401b8c0500ca04b40a28037180a19ac3388be506ca14340ed8c49189a053625a8bea813f30845f08c1d11522f1201fc03702ae0544602403780660c6418b803706723ac401f8047027e01dc0ac8c670d020dd45f286830cda19ac32b84691d22314462485f7218100fe18b8033006e0ce4758868106ea07b436086c3054e2f3401f81c7175a453c37c903f0cae3e4462b8e9118a2311c60b84691892010e1ef920a807f0c5c340803706720dd45e680331d620b246ac8c1909822f9c2398c66806f010c01b80330cda19ac18883170cae00fc04f85f704ee05341a78b8c813f119c20e8f3d1d6100fe62b8043006e01a4019866b0ce20c641888317007e12a42338beb0172027c0bf895b1d622e6c1b2815b16fe305c9c98b98813f00cc18b809f02ff119c718409f92b63ac41a48b8c807f195c021803700d200cc336866b0ce21b0c18c83110c7617dc9288f5724aa09cc13b8083002e087c01f8365222e027c2608077173100fe0b1815b17022e4c6528b8717162dfc01f807f01e2200c38886d507be0f8c5c88bf11729027e1a48c8708e62e32021c03700d207b4021866d0cd619c4342831102fe075c32b81a302d2011c091809f12b624f42fb827706ca445c62641a38cae01a4336866b0622068c14d952b097a11a45f585f7026e09da14dc65700d2010c3368311062e319c639813700362fac40084bd06be48220ebc1ed03ae05b20bfc03703da00cc02186c10d061b0c3408685062e0dd41a7834902fe2e040b38b8f16ae461c5c3829b0d0a0a9c1618c1f1716069c11188f717050a6e0198b9b0cae2e1c0f68b970d0619b433586c30d02))) (q (ReplayFast.packedGroup 6 0xfc61f88fb490070db492f4801891e20b23f9c0f30bdd1e6e029804f03891e4e85e940907050b3e1c982ce8eef03ec0c6474f809a42e23a5c3f108851cfe31b863314411cf631b8a268e73149c8bf46e18086129437045ab8b56171a1fac3f509151c8e31692648e2f1c04389c7131cae0a146664713851609fc67047019d0634c413e8ec28d6f150c34f86b68dfb100c65546fb872e070236dc38f05a1166679583828b0302242589238800b00146cc8d7f05523642259c6c707a912561ca91ba886b0c5c1ea441d8c5e11fc24a929a826301a409843dd856e421419843bf864e0b7a1dcc40f0a0619e4993435f854e05ca1a8c4d514450b7e1c882de85e31474a1b42dfa36e0b244f342cf8c7645c2164cd8f29610a6e0f4858684d319ec3398362846f0c0c91d423381b20a6a112c39507b100160028ecb055a39b2002c2af0556398a001c003000a0ee2098c22b0da904ae2908527153d03362248fa68007000c002c0cd0839000e6a08d51003600140018d3d026212a46a485dd12ad000e002801b0006177c2f08d531a920bdc1674005819a31ec002806907b9001600d80cd18f600140018b9f050a0a2c69e8d3b1a8642a480e822b06a2127c1a2812b0daa351c2548f451a9105e68068272819b039c6a8822502f2354c00d8065000603346a082f7129e032a112c1791aa6354400d806500060c0407380cb12ae05e66a881790bb617746a481fd81ce07f20bcc1791a9212946a88f911a8e11341ef84310f26408c11282331a7a09a4073801b00ca000c1648d41046e34d419e8d4505ea12f4065426981ce35440328003212e0a0c69f8d41097a42aa119c269084208940bc8d49094a35447c88d47089a0f7c218879501ce018c00d83bf1a72000c92a8d3f05d20b7c42a870704661cfc6a042df9aa2451c92184b284d305e46a484a51aa23e446a3844d07be10c481f80630c7e006c1df8d3900ca001400185ff04d20124115802f0b6e17dc1af86a11a6a407464c901f039a350469f8d4504661d2a134c63f02f209a42ff429b85c64102134cd51044a039c00d80030e7e12ca112c2691a9d05e66a78469086904c6001812f81da42a2095c01b04663504001806d0256353c84e84ab00d21fcc69e412b98f608cc6a082f307b9007622a920a800f03b4455400580561bec6a481791a6e001424f84a1044a353a002cd4f000a05e469b801d000e43446a04007800e03361648d3c800b03340038d3d0df6352416f8d35025604bc14d8d530bce001437e8d44825f032406680071a7a353c37d8d4905be34d407780a30466350440182f705e204c46a98d3f0e2e179c097429b819a001c69e82df1a6a04ac077830305fa351469f81d5067a42ca066c0071a7a353c37d8d4905be34d4001850d1a9a0a6c11980cd1a8203242cb880305ee0bc42c08d531a7e179c84b879b0e250a6e37d8d4905be34d42868d4d1a9e0074011829b039a34e48a880c90b310a6e0038d3d0db6351414d86fd85ea1bf214dc2df1a6a001c69e829b1a860ce436d8d450df635242868d4d00061c049988d408e030a043bb46db85be34d40038d3d067a0a6e16f8d35025603bc38086da844b0a6c6a54007844a0bcc6a0823305be34d417f8d4503aa001a389c1791a6e1bec6a485470abe207c6a547019a9e05e469b802b0102352c246c4b10537157c24642259a9e03340bc8d370df6352416f8d35025603bc00e80230052000c8a884ab1a72032c0e680e718f608942868d4d0b2e16042af8d4b01021c02112cd4f02f234dc37d8d4905be34d409580ef0eba0004040844f1a96351c2af8484819b00740118003019a1c4a0bccd4f0e721cf439182df02e2446437d8d4902f212846a5829b0bf905e601187391a82089400e800304661d3c06582df1a6a074403e805f025603bc37f871d02f2151c861477782c631ea39cc7391aa60074011800305ee1d3c07680ca8e9f1ce44ab473d8e72354c4a780030e72354c6a082250046007497980ca844b08cc39c8d530e4634f416f8d3503a21bec6a480ef0056032418182fd1a8a34fc19e822516fa1dda39cc7231a7a1bf43a780c90df635243918d3d0bce0b7c69a81d101de000c17882f51a7e351439e833d0a1a20746a78d4d0e721c7442881788e9f1d3c3918d3d0dfa0b7c69a87231a7a20046a1833d1a8a228c001933090031bec4008d4891471bec6a484a505be34d40e8807d025603bc19c86db0e9f0074011800312b51c8e014874f0e4608cc65a8d408e4705c43a788a300521c8c3bb48a38df6352416f801d004600a4001849f094a354c6a7830104f2032c195810709ca430a400c4a50eef0b7c69a807d03a203bc09586da8e9f0b7c37d81710e9e0c042f8802b002a0074011802900062e7c6a784b90b1213949a182708e9f446412d85f70cf2041a37dc7771a7a008c16f8d350e9e0cf46a288a318f61bec00188a910023502454c8a316ad1bee17a86fa8eef228c63d874f067200a483c8776914700ac7c5480385be34d400e80230006445c0768d4521520cf469e474f914600ac7da846918f61d3c3bbc8031a811d3e16f8d3501de1d3c17b82f305ea0bc46a98d3d1a8a34fc6a885df212e408c38b91448e9f008c00188008e470ce413a42258e461ddc3a78225067a463418490de8dfb0b246a042df85be22a46a082f30dfa) (q (ReplayFast.packedGroup 6 0x30600686a1261a237c9fa860f281d02c60fb800d121223ac06080b100d201940088cdf106232ec6a0824911be35947474d41801a07dc44b890911d601a40328cdf10620c1c88088b299bf003444b83211166004400f823f04b250fc7a9875f11c632263b5906e989b35047044bb78a422eda5ead02717bd2f463198bd083ef01ac1ba8fed098207da484cc4d00d51aee31994b280d701ac02d44f18c6641da05fc5e70bc23b1a035c4c1017e364c084806b27f2019c03284f126da05b428b942689e322cc05f806b27f213c44428d93001a019c032816d023a145c42588d503ea2eda278c06700ca14d40b640bf80ce01a470380bf03da01ac9fc800d1166225c4698f6510361e0ca0583c1047e0c1c35d40bf83da01ac9fc800d017e225c66f8c890a2e14d47b2906d110902fe27883f900d2019c5ea80bf11df14d443040bf817e02c447744f1916601ac48484f100ce01a4703c361073207b400688b3077a1deca0f88e689e34fe403380651b2605b4278936d0a6a13ec08e88851c7a07d442544f18a2e042400688d5099a13c2484c06700ca24240b6800d112e07b4033806502d6337e084806b27f21a3c459806900ca0c8467c8f73274d2426006806b27f2145c48481ed19be14d44428bb711a9337e03593f9001a225c34785170d5a20443d6936d1f862352484c06b27f2003444b868f0a2e1ab440890011fe6364a477d4770439234e46985290a4623ba469c8d50a3a234a035c06900ce01ac5ea890926b51aee0348065073501ae35d80c1017e0ed4459806b00d2003444b839d19be1ad434e8f4d11c51aee35d805a99bf01a40338e06850f0a1c66f48b3916638c6260805a9bdb08447be4dcb847e4ffa6e4c4dd1ed537066e08b770c222c226e0c60b0c0e2c126d8c67b0cee19f42fe94e504b532260328c889b3318fc7f14d918aee141a6bec0e302be22042834d798ce619d429b8fc89acb18e429d91dc9abf14e41dc4d558b6a08ac2e94a15a456285428e8a089aa747d431048af808e01da431c863115d3546042938690c7218c0cb81911aa91bd670a8e491b621bd46f6410386b234f40814d4f80f602046af4d4d80fa40f2688c38f070532d61158d1124e2012412c8cb504a618f432d4d4b88fe49326a4c5730a0d351e7b185049a8b3b7c2868edc9a8714347724d419e3a14347914d3f985e140a550c4d51541101e2758041080d34f633f84e389ca138a37dc20f0aea1bea271c4e3005d34467c8822b009209642d88d10987319e461c40ff81fe483c12c4d3b8092096269cce4b1c8a179c71c4d3786e21a7c9584d35809e0962658c1111bc516662cc838a995f021c74545c98b4e09242e44cad871a0e0a652c8251829324e737827f1d2931ee942911c85bb01fc16e904098a718f46298031258531e68da936a8b5718d418482470b5531d633b867b0bf1117e83f8a350c622de20f8c51b1f8a07c422f45c98c0e1722637c32b218931b607190ba98d71a2c30486aa98d318244cc4c67811645b2631c37502d12e0e6088b82908b21147304c5fa3ca0ef2629cc530ba1316e319895a98af00ac00c812298ab183c3098a9698a7467c12885d898a300c4a294c3d987a1cd2626c6a506e930f681b8bde98773f045fe4b8da36a2e3261cc10719e530d63638c3496af19ec5ab4c37964618b45934c358f1e196a175caa70c822aa2173c2eb05ce3a1219ad273066930ce1ba8dbe985f046408f802e97c3072c5f04ba58ade2e923d4c6330f512e7e0758b9e97131a445c4476383961d8a616c28723dd30ae10c8d64830700a40c14093872a024a11cc5bb0471309e140924497df119c5f74bb18a722ec23a5c66d0e951ade1b886b6982f16546584bf9819e372a0dfc317037d009e0138bf897ef18ec5fb4c158ade466a608c0e122a9303e03290cc98170e44a8b4c098c6653b2603c535239d060e00a8182980b04748914c038c6a45d25fcc0131fcd2fde1c9947297e70ca4a3c4bf18ae24e7a5f7c4a917012fae1c694ae97d3095412c822d21fd2f9e06e915497cb118487c4be380a63fd25f0c0d1195d2f7e0e88e3697bb0aac7214bd983c2487a1e2c3c50d95010e226804297ab19d48a0474b8ce619ec3a54bd385fe09da5e8c4030a4e4742400c60f1659152e4138d7d0f9620042a5485190a20b625e7c3f91ea92f3629c91c89793132c33c92ad09d92f1e0fa9086978718ec89e4bc18ede0cfa5dfc27324a216d42e94bbd8cb640745ddcde90bfd2ee63499324976f41b467e4bb58d3a4ef4985933b06024d22401c39510052ece0fa89049763047c5d7c4110a0508f6136823c975b0e548fb8494975714d48c94ba98aea40925d2c8e5255e466a1b4c52906d12e863419148973f12b411b4b9d8c5653ea5cac6050b4e18cc7d58eba91fb1a1447e4b8f8c16099475b4435872610d25c6c11103312e2e7c88166971316bc32085ea970b023c7bb82be97070e3c16c4b818b4220a25bfceb91c3d2df664c827705fe0e0a5abc36506ce0bfc0bc46fd8b4e1bf2511c68f20ed28863a0829292b709244a747ed8fda41ca4a7c80b0d7a1f8c3b4894e92af18d412687df2002253ea9385c68dc3018c37048ab84d217e2454c52119f9228e0f3858690ab3f4c112485184aa096431d908e903f07340fd481d8cf60cac19492c3264d180e301868b2099) (ReplayFast.packedGroup 6 0x78c480435b8d42161c14d8ec685c719e42db850482630d640f586a10262145c43d83992862145c43d83990c261802098c6a1026207ac1ac8c551f1609b43508ca5093e031c00d82e310f60e64172835b0bee19e42db91931a7e34ac0c6435b816e43e2171cca506721834300839906920d6c8028f111c0a20ec3c183bb077a036417181ed039a35340b490a31c4d18063528ca505ca05c430786008a0b30bc280413186b207ac34286a100360fc42ff85f711ee19e42db8c2f110a1404282851710f60e641728685003634ac20d81310096225c73a828b1a0d225e65288972922063244bcc0502e5221600d8f1d292204ba1acc1eb0a6a07ac44b88af1a6a193c32688850ae6006c790867d068a0d647b58cbf01660774a414f218d0a1a842f984dd218616246558ec6915f1a84a3888af041534d635085f7220622be26f83e510c1225e2b986790b6e3dac20d8860910b15cc00d85a3110a193c1038e3c910b15cc25f84c70b461a8400d8f8b04de081c06541eb83d618fc21e82288b7b17fc2fc84b5275d07ae0f585bc8f6b0b4469a82d48b7b183c309888483d710f4a8781eb0d423e2c137801b1d8e32fa21ec6130c1e3c820f5c6a11f1607ac2db85f707de10f47bf942c83d71a847c5826f0b7a31540f5839906921ed428b91a310361e0c1dd83070cb618ec7bb47b58036131c25f80cb040e05a4457816c83d71a847c5826f2206096c2de81eb06c916f600d8137098e12fc06541eb8d423e2c13791030bee19b42d2825b082e006c1a785bd0a2e16740b0816302b6131c25f80cb03d61ed43368887030e095404e805919e51ed665c861e8b7b105c352801b098e12fc0658c830aea15b478e90290f6a3cc49a785bd1ee2184c44b47b5967e1ed47c682971a213e36317847f23893e2e2ff85f90b6e440a7bfc01b0d7e196c0978f7d806640a27bbd4f920e93dcea0f88009ee318bc4004f6ba1f614025f1cbe30a0910ee326843b0bfd1836295860d28ad3da60f480ca9ecb0c9c1d393d123953d8e31b8b849be30e9c6f844bb8ada168c2be84ba9a8f046c6a34f5b8c362a5a277c3af01950cd62668111066a13ba7aac13701952ede0fa8bb69ea72cac84489c69e9b0c84a1a4f3d99e2390a795d42113f93ca631986bc9e4714d42b985a29e433dc456e4f1d8d8a196a772c60f0b7d3b7e526891114953b7610982249d97083c0e04bad842649fc5d68ba89c9b39344c94ec7864e079c0f182e506d53aee0ef836a8c430cc43b287f50c42236a759d421149d3ac65e1817291bf18cc46f4eab8c6e27f2745c609160139fe3ef933c9cdb1f743f4932a9cc702d47cd4e5787f23642549d46b152527ee4fd852113f1301608e85770a0a0e5c602805108352bc657d852115d518065828af915d218045784e4d933a14744ca41038d1a41da06fc0df0139003600681029a8f00346a34caf801a32ba6a8c00d1aa134f60068d3c89c700342714c39801a30e269fc00d1a7d2f8e0068be2986b003461a4c2f801a30ba629c00d18a52fae0068bea98f7003463d4c51801a31425cfc00d173d2f660068bd8975b00345d6481d801a20722c0c00d0b0133ce0068cf290ab003442a4e4b801a40ea36ac00d0da9001e0068006846f003411b4955801a2552724c00d2685246600689189c8f00348cf4585801a16124a3c00d128d23ee00688fa9c8b00348294e43801a52da187c00d061d38f60069358981700346054e3b801a43b2678c00d19e138e6006917a8da700343694e37801a4a12718c00d2951382600694ae9c0f00349614d93801a4b326a0c00d243d33f60069232980f0034603478f801a1e3a66fc00d22b532fe0069164995700348894c2d801a445a4f3c00d21a125460068fd28197003406544bb801a12ea017c00d005d24e60068f62921300347b448df8c5e2c0a46accb90471234e31a824d196122a628c9256912f2c145748fa32379221657c8b030c5e4fc457446218c7e188232fc40317a2197432f927519551ea63d4937690e709242d3832128b64ec2425c6350c5a280224ac67d13cd01ae8e1856280d30e4464b405b95c6100c582400d80d600341b9800d185a016a033c321021233e2032c21907ad00463198804801b38c49fc8065002238c4469806b043200349b688d519fa204480080671212364c99f8109092a0e9c1998321112d019e67e88110f5a4004006806b06da225c3129421109621cc1ca857517420bc446f4065802238c4035806700ca22144a889390a8a0034454936d102213343d684ef021201a40b349519c62546a034c20d2611004602d857300d61a1403480650022254265dce7f1a5a09f475f401f9d860cf470a40118022007a1e7c1112715007e1e788308023004400f825300d60e4c008801f229a47ca616c5411211254629a8908813732e404d490980d6019c032821902d923ae2b791cc91cf386c29986752119238e4a88e2f197e09f471c48b39a26065c64046e3872248ba0fbc39910ed03067948eab0bc23c8205fc39705a102c6317907680d738c403580b106e24fe405f800d0492237c12288730c7a08fc459806900ce0194616925b267619ec33988e306d6182434586e2817f01ac058837127f2003406088e30c1231ac3458811102e40043f783310cca07dc2f480bf0bd507de32088e6817f003447180bf27f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c1148c51006203fc09542ed88ca32d4985412b813a513c09585b1003618e462886832596104c2058e49020a469c0f68e63013a006c40e8031084618fc996883b0f060ef41cc82ed1a21108e31c92cb08c24062095c12b155e14745514229813a003425e86392596006c40e86a10d0616c420986a7006234f4978944f0afe2bc42058e49045218fc80c84230996468c40887ad17924d3c7a486170f7a2c52353c09d001a513ca7b86392596104c1fc85b100362074129894d0c7e483c2658f210d4e1ba4798d4cb0a4e537a790d1a3269e204485094de9e2318e49658413097a53dc00d881d06da131441182e504a60ebc09b8d5525b92bc6006809d0c724b2c28b8463270240624b1c63712c508be31c9327221e174a006c00d0d4a0274010822f15e21a243568613103254243eb860915f648c44cc4af18c2618245784eeba9223ffa763d0e905a93a2e1398cb51cc60592607c3990792527a117c6a5013a00840068e8b1d8e18e409a822f1c4e0db441183cd00ae422c8fe43cd9e0e006c2e886790b6a34fa117c1350c72470c1b688231dd640545bf822f079a443c99343cd86da18e4341801b0ce616d460783cc9dd70db431c85d90ba63a3c77b8c3b0cf619cc02583cd86b605bc10a83cd24d53b1e1b686390d063b1c69a93270ba6015c6368d4b09fa0d841e3843a9a6b19ec69a4ec78c720db44118ec70bb23a3c61d804b02d53b1e5bf8c6c9d1700341b685171046184c3048afb13fe38e6a7891b29c4f006c2ec85d31acf10547234d2d8cf634b236ac6830036391c36a932686b70d8c139927106260d6a6a5c6391aaa49c446d82529a6b19cc1b24d2d845e174a636c16b18da05a2411d30f00360d9e46d8b9f08690d961b3882306c933062da8c2e98730bcc6f248239aaa506a006c6a5013a008431c900329ee015c2d886a100360034783947104da22aa006c0570b621a84341801b29a610648e1854507ca4c2c65a920f104600341a2816a980b02dc063821c976315cc342811d041e14d46c88391110e4b640e34baf8c5e523258cc11124b12bf614b8c7c94cb102471c4a1589c615aa457c56d0d950276457809d0b6f183c25d860916ea18bc9f885b69203183c35284bb29c2182453248f7895a195c2628d5107b123a61028896915f027426084b2910b183c2db93f109751c2e1ca91a08be3031c32845b78c122d2225dc60916d112ce30786131d150d6e259865a813b02741b686a1074e10d41ad443b82d205b402393ee86b70e344744349a7fa2bf2172c01b12a24c6c06542e381664f3a098c3af075a225a04ec09d0262006c172834903d20d6c0f482e286ab130425e829a8697059c1a5816e869304c404e82e506aa193c3268539003613145cf8ba5209e44cc21d826d0be242541a488af02da05a449c8f9107ee30ba21dc2e5003604c404e83550c9e225c0f0864d098a44cc29c843b115e082c6608cf3023223da21dc131013a0b941aa865708d233ea1aac2e3026e076c29c86850d42006c21d8355069205b40b4870b00e6046467985f6887714e400d85f90bfe19e42dc85b708c234fa171c01b0a72225c350801b04de0bd42fc8f1d05c50b96098809d00360b9421d864d0c9e12ec0f388851202525221dc01b087609bc480c26d0a72130444b857f03c613742b7856911ca47545d8811927710b96098809d12020b924e0c60f1381240632785390036225c5d28489026e2214a4a826d0be222bc49c8901115522be29c8073082211d2442c439212a4b7433e8bb11c6d0b96098809d110a04dc457826d0d42006c172825b0bee19e42db8bb1185e33cc0c38c3885cb04c404e8885098204dc05988af04da14e400d843908d211846178167292634fc9af867d05c922be350801b0bf231d433c836b176204d467948858d42006c44b826f0bf217fc63a88850cf20dac0a088ae890f0064243490188120fda47bc679175e30e2457d36508c2140a455c68512723922442c6a111550d6e3268884813b04c41ad826f013a22bc00d81e9112d22be09884bd0262027400d835b04de12ec3508ec6910b193c25dc5870b12032c29f8217097510ee21d8c75098222121adc13108760274260835a912f12f426280ca813b04c404e801b097a144e26285bc89b352e441941c987f23f0a04ec131097a0274137801b098a032c0e484c1112e0ce419384d903120b9226cc2e502e21a2411488af0d5a203c3db88110f5a3dcc6b384cd1f861364288851302523ecc02148af9f9a2cdc5a08b451a962c3a44bc4c10609200631f8229060b225c3079458813b04c404e839909820c1443d46018c76196a182c8971ee2411a04ec131098a10ec350801b013a17fc660864f1eaa0daa04ec32702621a84a14846108ce11a4262843b09821a2400d836306d604d409b81410196193c2fc86790b4a33cc04e86010f1e543204ec01b0196225c4008f71060a0c1c3c78255142a0164045809d21961af4413875b0f4e0afc24c931708fe3d82182cf1d060a158c14b91c508fe3d8458c48978c1e5072442c6a111460daa306c6c70cb51806696828d1dd516f61d883b301950d663078ab0826304c431f8359265a08a4419860d0a0b237c3ec42e38b720b8a1f8c8df104104c6193813083d7161c0f1856882630d640f5813109561a842de8685110a0fc42fb857f0b0e) (ReplayFast.packedGroup 6 0x1a9c0d594c70c12184c0d5800d14a22c1c4cc83210c5e34a23decec705a1134e08884d28d4f1a94010861f835612ca1f8c24513f10bb6006860914a106ae17681ab0aee187c34288868357187c1f885b105da00c400d890d127218f4783822f0c3e0fc400686a70c260bb42d88031003618f4783925b0d4a0dd42d8890d005e08fc1c781ab0f7a0e64704889d01f6502c28b8c6c8357294c52681ab14951ef63528321287e502c3af8769200220243b5881b0ef6418a353c2ed0c26187c1f8801b001a18f401885b11e0e243449c822f0d0a17447c888db117a193441484f909fa232c0b38399024a3b7c190884081bb037416a45138a2649aa1f8c00d05da184c30f87bd0c760e3c47e83f111be1a9a1f8c68f0c26187c31d82ed071e23f446d863f0c9a20a41f888cb1ede4f023dec63b071e23f45278a5312e6293431688211ede1ef49da8a3c8f7b4df446d461f8d4a187c0108613103a53dc11f900307f200348eb87bc903b18dc3178a008f7b274c963897286770cec41046a798aa0e7430789971eb62be230fc6130c2e187c7d4860f1e55187e00686130c1e293a30bc84b1d55144e07082d4888b3bfc22a8d04887b061c73243cd9aaa094a1b1ceb903190c76047811100050bb618e800d29ee08fc1b182ed0c262a3c52483cd064210f488042ed863a0d8ca7b823f200618e400682ed0a5214745de8ad91b32292a21ec28308471d7c3b58fc685db0c74a7b823f20060fe434482ec877b0ef43338f20877b32448d14363877a0d8a1e6d43f14910ef618e90030d4a008431c8683001a0e4c18b88db1f2219343278c1105aa221c6c08fc11876232c17c83ab06fa059c369854486c7533418ec43d0c3e183c1de836306390ef61c982f486c70d8c62a43658c62462a1b1d1a3101e0cee7b78e60863b00343098a4e85eb18ec00d88db10460c5c3278c0f07b2081471e428b872e2e82095d2550255086e187821b07260f62027c04f00a6071a139c5b126160f94a38409d881a0272137c5a527a505f67c8816e826f0324223412b84e60bcc168409d8b621054455400d801a1304006809d0c72006c09585731e0e05f409b8031046324e4117cc2f249d05f600a841502fa389a09bc00d0d4a02740108639025615cc09b822f07f2539c75c817c845f184c63492c7278905f678386830036174433c867317c504de31c8f070d42400ca7b85b1125904ae006812b0d4a0274010817d0c72131c25f81370cb604e487490bd19a104e65c185d8826f003425f84c702561a9404e802102fa08bc31c803106b61a0c00d83070f1e04dc12890bb058e449421284452a0e04e461d916a8273027400d85d10cf619cc7238139067636ac8d18d1710363cb46c64137801a12fc00d812b0f1e131c04e817d0c7200c41ad85d30cf619cc09b85bd06d508be1b6882282fb027431c91c30d0616c4a16822e8257027431c817d013a18e400686a50042533411785b506b619cc33d826f003604ac32d84c721b20d8c22182310b9e3e444184231813a18e48e1868329ce08fc118831d06da184c1b28ad90c120c244ff412b860e02743528021299a08bc31c85b506b60bd41fc8419273a012c095861306ca3934304828b04fe2b7c0888c9482571a248b98f210256537c2668111075f259c31889b285eb0c1c04e800d0d4a0084a66822f04de110ca73823f1f320d9417a831d829e0c7217ac09d001a5334117826f0c7216d41ad801b04d20bd426384bf22650d963528b3f0c26393430489ff0c622e1218ecd17269e185ca6f811112c509be31c85b506b619cc33d836506d651b41e482f5098e0c720bec02d0032094c747412b875e20448d1400d84de04ac04e800d003605cc629803104a200ac0c1857f02fa302c1d88896875f1eb43ec84f529bd09be04e800d025618e413785d30cf2006c40e93b686b709cc938948084df18e400d85d91dee381a095c00d013a18e40958131881e14e41e6412b825604c409ac135075e14841de41358a4e14743048b428263003425e809d001a04c4095801b103a18e41ad8c53006204d421183f904de1ef4353894d0cea144a4a6c135129a041a176c6ad102240049f182ec929b1314237846d26be469a41dcc1105a920ae3178b1e8f7b492c92a927124a202d43068ec684df0274006801b103a04ac1ad8c5304de04d401886390d06174c33c86730a26379492a927105e6183416846a78d121ab440887ad021213d4a7083bc84df108c006801b013a0d6c6298135002a00c4098812b103a18e413783650d12365c33a823f071e501c084810708e23a2c0c38be706c20e043c782d48c2f1a24a034423801a006c04e835b18a604d400a80310256207431c86830ba2539c33c86731a6a108c289c51306d5108e6f28423016a40ba211c01b1bca49549389251018a30d416a43bd8c122c921d7c60916250d6e34486ad22e6206441594ca8263003425e809d001a04ac1b68131082618e41378d971a960d6c00d895108de36fa1adc36d075e04dc1b042eda35213b2137c01b1a6a04d472341318036207431c85d10ce616d4098835a845311fc7a4412b801a02742d882290c724b2c35094f705da12f400d8af1025638ec1378e071aaa1184985426f822e469a114c6a10c9e09bc2fc412b813a00347888af10c724b2c35094f705da104c2d8801b103a)) (q (ReplayFast.packedGroup 6 0x22745634aa18a4e133c819888391060fe42d285d6953f021c04182d694cf16bc3209072942b18ec94a499f898200824c9cc53004114c636486c7269913864cf89a50852264a1b7c53106ea05aa137c11d140228520d1c11d071e397c0d18c2e82fb0c84137416b8ae614d4283816b1afa05f218ec36f063905ae29a908d02de05ac27082070275068e19682a30712068c3bb4a3d80b228f2137c7ad099a3f0c1378806947b18bc51149c18722270250ac20f0aea0e5c0e38095175614d49698d90940315d4107853f18c6481c0e081bd0b46079c72e8015027527062ba820f023a14d45e681c11b22481c20a94a52a05089e26e93e7044d265e3198b2c92c704845964955a0020486124943e8237048408d8e4692a33ba413b494d8aee008408f8c53081e00c41288d46925b314c9fb8f089233164c51647398c621ce2488c6310fb124261519302887b1904311418788860fbc27f40238046061a197c32f0879197e293865e92030e4c6f644b389663702461c0cf17b900de1158036913b148489041838056060a26bc07d1a9d03de07b84d6905f0bcc5df47cf81b21f3a01bc017006d20066598eda8f6b358448c479ba95a227230fd28b12a917cea568e428b7f016454285bf13c107263d681c88b6f18ec47e447196960d445af44399e6a3d0c2278d3086b3016483b431d95422a7a172d1c12631096e49c9468846b04740eccf91185506ae0d5847114b506ae293852114ad04ce08488ea80b30c740d581330c7604c40d584c100b216da08fc40f29cd01660d584bd098a1304099831d023e3ac402c411f8c76006c1728cf1040a232a02cc31d035612f4099800d0d4a006c1ba81d90622195c3c7825b046a10e42338de908d231d40d1813505860a8c02c89391a7d016608f805883b30e3c25e84c50c764f7c00d87bd05420a8c1ac82590092014c0ec4359803618ec26284bd05b21d3c16981d98a7207640b7430580a606f211acc9904e208d40d1413382660c740d5801b098a12f4182820d19e2232a182c1ab063a0c1400686a506ea0d642f981ab063a006c62981ab097a131418e801b2812061a2f9c31d060a00c400681ab0266006c62984bd0d4a0dd41ac82750f360c443c785f320fa05ea2f9d4e71f22373a1acc0310d0618ec00685b1200653dc4618f911b6224241ac86570be636fa1acc63b001a2ef2182c1ab098204cc18e863b06b2208c10688cb060a303a1acc1ab09820d6430f479b8c020c7230fc68912010d660d584bd09820c74099839700360d64019878f0cae44ac2b88305063a1a9400683750356130412d84670afe3c2a1acc1ab09820c1418e813303564e0426083050c760e5c00686a506ea187c1ac8f1d097a1314260863b0f360964115936510011e6e1cb80170f36013c3da87971aa1187e00682d119323af225dc52727d911c628e8a6686b311a465a85fe826706ac2628133097a06aa17ac62f16d506260c48a14846f062411b85670cfa363a11bc1890ad104d63c782c1034504ce344831d0356006c17a8c53026613040c38399026a20ba0c3c38f005600547218e090542061c065413385ea53dc11f900303560c7400d8c530056005481786a5001a0d641ba86890c760e3c9ec84bb05aa3264150861f019618fc099818725fa0e6411b847102121b3c45bd335106512ee1c7878f030e3f421acc01b18a600ac00a863b07260c5c46d902f05aa42f41728cf1030e2faa17ac1ab05ea130425d42f58356130418e838f0c76006c17a878f01960a843de42f585ea06ac18e800d0d121a9418286ad101e3dbc1ba835926fa096c496846910033b5c1468d0486b306ac18e838f05ea0034352830506ea200412d894d08720d644e088b703c207940ed8e2502da38fc0c98073205e366a1acc00d0d4a0dd445b839903c207940ed89111c4a380c71f835903ea424245bc8b703c63c2a4a6c00d063a06ac496c46704b5233e4128566916f006c45b8c7525f922de64c9079002e390a17ac1ab063a0e3c260830505e9183e3388db084b7096c2ff8c99034512ee30484bb0c1e3d4a442cdb91aae233c70c484ba83a5162404ce07264d0c760d584c110120c740d5884b0a2e221449a840f077216d43ff94e6910b53e444248099012212a455ca7d0a4e297a425c31d269e18241764809863a04d2353cf9129cd12ee30784ba863b06ac26081730639187e31c85b1118617fa309d4ff12110ef61c68f3c86cb3324505863116590c760d58613289e400ca7b83f9257608fc5bf800d063a0d941de94df23ad0ef61de88b712cd0ef6190949709a614747d4862f14350d964ea89d70a3a0ef218ec3652842502c3b48fd50c3e147418e86a713650d9600692c712ea25fc1b289768d4f18c4402461fa9be1af2309d4f90c26187c0d586a70c1e20147ea943f09823f9498b46a78c2648b430fc00d0c1e2772309c6a5001a184c1ba90b129e60954006860f1f3e25ec0478d768c2753cc30986a7100a3f5400685171012187c3078f9f12f631f41988337052e199c18f810923aa0e345398841871205c46b44809801a183c7cf8cb112f51a9e0068f9f299d187e006860f14b9184e006860f15090bb631b862f146d06ae30986a70356187c176884b0c5e21042b98808909706ac3048b06908345649f8950490132014a3a8fd50cf250fc11f8d968d4f) (q (ReplayFast.packedGroup 6 0x145c34783210d56203c3b58341024a019c0b3409997ce02644a645318022037c0df8c9917ee356418b839b0726341402c86af050e20440b083d90a62164ca0f889d14d9164ea0f8a7e8a630164357880f0ed60e64a60826529ee1a24408853122e618bc44e8b4e8a63507c58340df9a0a037c02c94f70a6214ac40e87988a6353dc06f8d0500b2532c3cc40df80b250e406f86af1022507c4f040df80b24b8ca1c85311a0a532c40e94f7228e016434786a91022400494480df121e18bc51b896d04ca065c6c545319a0a0164a7b85310b261e6683b868b1445164e9a785319a0a14c431b89fb1a0a14aca654531903a18dc31789e100b21abc40c87d7102e1e6400886371a16164c0f6862f101e1daca7b868f2696042451b826529820e641ec8a1b179e14c2685cd05299534263418e109a0b004431c86830ae64b52511ca2314fa14ac5284cf39d764bf2677c81d07fa537a672d17f0c6e537c44c862f1449334627694de9997207429494de82fb1a240be4c83840e320c0f38b8a99930ff47ec4cc79c8e34f215cc2b922fa52f2659ce6d267922ae45592e28f7318bc3dc48f58d32099430388f525cd22ae4559076816b18ec05a831105f61ef264aca11143a14645174c91848e5032647d3e5165d1aee20186ba8d371a6c537869715151a6e34c869b16a131fe0478a1c98eb4f545934c6996da272c0fa8ace9013391c4044b8f88522e3a62ac13b02cd3146183935c962f2c5c599842915c5016e59e805a986b2d34597919d16d9303e5a88b330a322dc25f5cd5b1b86000a5f1c68d0d162d22455c68b0d1e22aa152c0c5054a2f225eecb0b08fe2bda5e8c383076a2f261c181e107112f0678a84511e2d2efe28d89a8977b11347774baba5a244425cecf25089a3c6a5c2c0c9280117a62d385e922c6171a2efc5df0bba3a8a1fbc6750ce60fda5c1c6950d9e2f0441a4b6f87fe297238ac71505a12cf61ff83fd165d2c1e5b7826514fd218e0478cee886f218c63f43c39a2e0f0c6478436916722cc41f41939a1a31fc2278d5b00062c1c0c98dba960f37142278dc6910b1004808486390c609f444249c193823c321b3c367261d2bc680d925107a92b662b98fb6955f2abc2ef85e11e092abe74b85dd1d4128f651e8cdb0bba339225bc4b717752a8618983c9054a32b2143c2871d8a332c1408e6a850f3a341438e5486cf49a41b34a3d8bbe331a156ce4f1b060ab4742433d9de6381419e8e9c945b0b0491b4a019aa64cf221bc3c3086d27069998d088c2719e433a8612932f36d468949639e8e3ce430e8ece925b3c1475085e11e252466530826516611d063a0829483e30ff40f848ad8ae22e82113c4dd044e0f9c2b447a9a42233cc724401192320dbc3158011110609bc4bf805920d2204480087ad0f5222b4352863713c20e3c47e837514c2044431291970a52123c4968a52921f14ac2c98fcb1ecd1ea64418011150a16fe319836e84df220c008891900b21a94536826f1382298428e890f0d5e042440887ad26022804529426f9106004453689190d1201643528a850f52298413785be9233220c0088a6d14fe1a3402c85211f9d220e317836f80b24e0a0b5c96d0222283a008c0592a52091451e832100b21a3c0088cf902122464441816b0d4a25b4088836f141d24660b588830d062e741724883947a00440b5868f00b21aac409832119f204244089001287e08fc0b9888310321f5c17286370c5628b44b6908903ea283c4cb881d0a562462441cec913e505f67bb86aa82d70044a7c82e480231a3c02c86ab102240040be8a3d0d4a54a411f816b0022220ca4b8ef729ee0dd413a92471661220e51e817d02d6004402c9529047e1a9477b94f706ea09d492389cc80231a3c02c86ab102240044098011292e258a0b5c16b06b31a14178c573110d004600889c882d705ac02c8a3d2a5208fc34786ab1022400435282f106b2220ca4b8b270ac23bdca7b830706ea09d476d49c39ab20b62441ca3d02fa1a3c02c86ab10220d64178863d2a5208fc3d689c3134e149c44189b286b30bc431e868f02d601643558811200228f494481092a5208fc0be899700b254a411f83210d1e1aac407876b06b22a84a7b906f16dd2a8634780590d5620643eb93fd24610d6602c868f0d5620643eb89b306b2270a4cbc539081e25362eb86790a050bc651e817d02d60b9434780590d5620643eb863313922dac5a581f50a42163a0b5c94d05e218f40be8a3d131e1a3c02c86a5064233e4084811115520dd4685816a929b28f434780590d5620643eb8ac7156a0d66290858c85e328f4566863305c905f634780590d5620440be8a3d20023fcc37d87ad072e1a94172899f0c6618ac47e84c1030a265c46f836916bd0b96347835882fb0bc431e894d0d1e01643558811147a0b945a2851d02f90b9631e868f00b21aac40890011fe620643eb87ad0a4e54a411f8aa111060b9459e4883899a220c7e142f18d1e2abc02c86ab10221eb44a68a3d05e2203c7b78ad915e10bc65a282f116d52bc6347805917a24fc45a5494d8d1e2abc02c86ab101e3dbc51e8af1129a521458a494d872e1a94943894c95e32abc51e868f00b21aac4078f6f27062b66319948516951ea628e87a8955f28f43528ab5155e267c2608bb1159a2aa459f868f00b21ea2557ca3d00b2) (ReplayFast.packedGroup 6 0x33262148cc8846315cc29a82311272103427f4589a05240d42c447779b921ddc9274b5196122d449808b32998318e449a8d5f1e0e3302493c6a1200653dc1398057124d20de3498d95106e4e62677c51f1c7109a626e88e51ed6103471b826899cb1d2c80b85d0999714949b44c919ace046a63ac3f921c5319e838836098bf11fc73e4c2f93a2044459a432986521a847b24be7942204444b74be38492503a5e7c693244645a48244bb793e210a44f44b638a362d5a58cc4cd1631136626c930496af133434b929e968b149434884291fb11b8620186e094cb0a8c8d245f1818a17c247dca6511f512ee25d8c748f3301643cc4b07805a4e8a3ccc6e50f3216ec278c25509e128de31a8c909447362c2f38da494373c7c2f38ea893f7169ca2d433586420cd24e4c2a101952536015818c921f1a3c7a685608dcb01643198561047e1b922dccbe320ed15864a6800d2706253431b862f13f602f4278890f159a18ac2dc89c90ac20bd22dcc90f017a16e45148bb7142d27ee317862b121e02f45a594f913924e3c1c788fd1659158602c832703ea0e3c344906918be15844088399060e1c9c97e82d902e2319a4d9c111066e170c8cb49a7811e4b02487c90f129b13c4008465da0ee197493348f5811e11fc6d446e187fe2b7a2dcc63712d108f62d388f4844f15bc113421b8b7208f207fcd790d6503f607e80fe81ef017c07b40af815e086a09cc63d0271062622686e0817302e40c4493d83a23532278c05909e123a628b8e568f330c5c31d820d11960e6482f8f7489e31a242788799127a06fc13782a120d220643eb880f1ede1a2483b80bd05ea49a43178a851fe21a2c1cc8b0311d2232a49ec79924d2086446584c7097e33c248cc36d1be1161e6c78586921f003496448ada0ca47f2415c00d270505f6006817c8f33016405e817c8d1714ac2c645279f22134e0ab8506887b45a42c74413841a08921d7c01704e90d460cb8de082570e5464b40df872e22b205ed4f700cf04ac1d780bd00ce365c33d8679127a4edc62940bd875e047ca738351075e104c1fc812b00b2365c77b867b0ce602f426980de817b1a0c0c18571017a331a1d7c43d02550d4609586a5133d0d2631782f084d31a0c33f8cc10a0108be2b79198825709a4117812b023e016434480b105e34fec1a4426980b204ac08f822f0d064e0c2b986370c5e221c5b1881c845f0bc434585b30b6a19ec117806704d2016434486a90256047c65e838f0a4e0ebc1a84527845e0e3c0338cbd05e21a2c2d985b50cf609a402c86890d5204ac08f84150a4d1a2e31c85d705e204ac206822f121a019c13480590d121aa408f8327197a0e3c38a82a30a4f00bc2938351a5c620643eb880f0f6e18bc345879906a226cc9188b448f3326f49188b588a4f15bc29342f1825608bc34182f08d1724645688a9b1ff22afa117c0590d121aa440c87d70256365c117868b25c50ebe61788ea845f16cc2da8679075e08ba345c58d2995149e0c58226875f223c9c142878c5e2c52095c68900b204ac3558811050e4e0c29383af0a425322293c5270a3a18bc5a242878d120164134812b0d5620643eb828722fe1a2c3178b272462269a1d7d41f16290a1e34480590d5620443d6917f050e53a47e142878c5e14c44d9412b875e18f403380590d0604ac34486ab064e0e3c457882b270504ae3cc851d29ce0ebc31e838f121e0c1c77b812b0d0622bc03383270d1209a402c86ab2706206c3c1891907760e641438cf2923318bc55a4799875e0e3ca73805900ce1a2435488110d060ebc31e88af269e1eb41fc8799064e20ae415835116262c345d78b14921f0b6426391548f3322647e1853113551a2e317898f0a622aa21d7d4e707f21a2c02c84d3075d1a2e2608059121e1e64345490f99964e0a345c6890d160eba3ccccef25c51c2e40e9076875f1a2435488110f5a0eba345cccb20ed0ebe9c194df1f8618941d7411b8cf2046c84c426980ce0e9c13445938cf22d5a194d1fd2396495419444d39e624e0a134d4f700ce0db431c8d971dee0d6c134443d8d4a00821cdc5770e150d0631b83408653077c1b0423d865208f2143c6731b2d09be1b683a7086906ae1c683a707a9037e34486af10221eb4672406780ce037c13794f7035606fa06fc0df02e6019a06fc06701be0e5413741ab91b6049625690bc81bf18e43418f6c80cf019c02c94f70356531406f80b114c1037e1b7805929ee019c0d594c50d56203c3b58011050e2fdc21e80df0c5e2464697812529810a1e03381ab29be0dba06fc01109a62fdc169805929ee019c0d594c50d52203c3b58ef704ea50ac18b8919050e0e6ca60816101bd134ea7b80670356531402c86a910224004a10941f141d10f6262915529cd0b963178a52835710f428e852900ce0b9452584c1035510f617294f70022016426981bf052e14c44bf897d0b5e18bc34586a91022097421e4531822214c2269c2e529ee0164a7484d28a6349dc9e586a889a714c440886a90cc21a2c269897c8a6340043d691db09da52fc4b042e5a9ee3bdc13a801105ca016434786ab102240041908cf9022250841a0831717ee0b4c41843418c5e25b2092c21901bf0e644654067823e019a04cc5391a7d019e06f863d00220e4c682805917ee0c5c6ac85310a2e02641ec83991eb2)))) (q (q (ReplayFast.packedGroup 6 0x143474e8e97095611a43a6816c834f37d474c88a31d2a2d9422481af08d23a5c35187911f622f7c7108ae9034e2c22574c8a31d2a12441698d82835f37d474c8b6508922bb466a81af15ca1bac3878bdf16a12b9666a8bf91b7e373c8228d82835f228c74a803916ca11242488d83035e069c7198e2117aa1cea451cb65089211b423784611d36335474b88a31bea14349578e9915ca1a8c6c1879118223ec40d38ae891473a7425588a296e3055471944238642108c9444b659402465474e4b51a6c63882599c88102d92bbe09f8cd495db2bb474a8aef1d32280408e911f161312446c14aef9402129c26490bf15da145c472848895db28045f28aef08de13ec57686571b7d2bbe5008be509f613242568aed9d3e3e742ff8aaf00b20192575c45315c92ba65ef8e2095cb42bc5fc4ad78cae3a1a569cde91d2d2a4615582af1d0a013c7274a8b82a238ca525c4551d3d28e622e8e9e9403039c66a80ed184e3a1a4fcc1cf1d26139c74e49cf89223a624d9cd5526fd26565ed86ca85730e4419381850dc60e241cc829705712516006906a9247093c1288cc6923b3734650827d1bad235e0e7878490ab133c08890e683574bfc1cc861a80d307d43c1872f078231449dd40658f4606ac0328ad300d2273c9da8b708f471bcc3b847978ae6442a3b8c06515a601a44e78a39061209147b140698f4605cc31d8b7b1d622ccc034868316ee05cc019863b0722302411f82d10cb61e5c3b8406980d248945b247c18a2e23523d1d50116ee18cc35e88050ed21f843798923066219942e583ff09822c223cac4b928111bce31d838f11fa13040d588050f5e2d42032c6f300ca1e3646d84ad28111bce03288cb041a0814379474585420b52379c0650c760c5c1c988db1c8a037208dc11b0041019651c806515160d8631b94f2865324747f841ab8c5e2dea032c36d00c906968bc86651fc105260b988cb034a22f2032d1fd074e0e3492a8c67123247f492a81ab145a0e341d3806506c208340a48145065239cc8ea8c0e8db7207483a46cf9302044453146099fd63f0a2f5c4ab1ed102fe31d80be8bd3151c2bf421190aa084406545c7874e0db419445ab84aa30941f8c249079b091451a433f8d7a3d7c83b42998d2a0cfc89c8ff0852b16c434e9471269203241808fb527790a46132942106120a42138c7ad200226cc3ec42639a8a10d2117c29913f2091414a899504e22a441318ae90c7208bc575838d079a2bbc96d8a4b1dea09941f885ab13f22654858808f00062dfc6b845ab93f226548b888fd216215fc0478d8887e309c4548811119d22b5a1e6c29913f208bc575860929b50a661388a91053209bc52542a9847e019a14cc29915de08bc5758c6b102e1fbc3048a6715d90a66138829915210a561388a9104c62ba4010829505330dcc1b3429584c650f45744271845e2bac13882951fc6292c14c8aef001a08bc4a286ab1022507c5764299852a3f8c7fe8a4a852b08bc4a2829505321b3c419825d045e2bac57685af0c5e188a14cc39d149608fc1318ae91ffa02f45774295845e25141318ae9052e0a5498f8399073a292c1938d1107e10a5614b823f060e0aa44fc863d0db509c63208aec84c708bc4a28aeb0b4e2bb4320862d0492181c2e38cb3140217a43ee87e7052e1a8c3e087450f1a1e5453385eb20861bcc525826304c247f414c8a91061216ac5fc8294845f1e8c1388ae9079a18fc576822f15de1a2402c82571eea1aac1cc881104ba4cac14b83271a2108be1388ae9079a2bb43d1863b0c7e1a0496f847f15ca0924604822f15ad1e8e1388ae9079a18fc4fc824d0f46292c7f18a910f32517c57747a393f209c457486350f46354a138c5b11aae27e431e925b00621744128827111ae02763508683013a0c9c89d4d5784e20a9c49345f7a4063de2138ca4b079a193c80194f7047e17dc018827104e61a74577861380b254a22fbc9f915da18c4a7b900300ae404ca7b900300ae0f3431c864d0b621a0c46b8f071c623ed4309867f0d3a0dbc57743cd879a17dc5748aed0b5218b41248d4f1aa743745774d4f80b24de22fbc3cd0d4216c48018de90bed0f366a790030c7253dc02b823f1aa6236c1e68bba9aa7292c5488da12201353e5258aed15d235363168d4b8492475a6a3c53b21b5187e128861e9a8b0dd410a88ca9a270944127802e99eb38c41c548b399a60e2a41fc6391a85045668988b3107e320401d8115229d0a0667a82811a460a0c66d4281851a0a0475b4cf59dce33d41428e889a6334c47714d43a7b64e325f9c437130225bc4da899d139e091421482651ca1282e465839301b924265848641161523a6124824513dd1e7e1228a0a84db2fcc13689088cbb197447492e28b87170c79942578f320042027c1730aea0e448f58257041e013a24ec443078506fe31984031ade08fc46d81bf17ee18fc14b808b26561e7c24e4d3f830a325c3388fb8804b100c0124d3d848a378a69ac11d221534c66a18e009a5f35146ff42b986120ae268ed2eb2719345e64c91470599343e8c092fc9a1b3a9c68782851e4d0a96152818d28dd342e82583368e0712e43814d05933a2fac5014cf995c6064c4d44beb86123d8a10dc2a30435046e207811b0ba124e65f58d1d08963432486d25528360e0a3dec679121a24e206ec0dd0f79) (q (ReplayFast.packedGroup 6 0x20c96c8cab0bd60a9c95b82db0539028e74e80a3140214f2051c46d00e23a640518e970942018c040803d1ba2280474a84ab08e6335474f80d51e8a424c00d8aaf0dd627e43c282db0196078c0f38e211bea06440d740a39402028a066c1eb0afd028e25a8597213d026e1698cb91e8101c60518e33013617d403840a3834e3a5404d8a01185203346c184a717de2e0474b847300c6335474f80cf05b603cc7509365155e010c25284211e8a028c06b40f3894e194c7d081a881af335481f904101ae3a1c88a8cc4819f28042c08e9c819b026c0d381b102be02240d0409b9d3a026c00c93c681371b5c74a84b1007a37440bb8e2101e6026c6c18e9b140240bc0c790ef0e121c6c0668e33209e151c0ba80a303a217bc6fa814519a9033601e8dd11d3605dc71080f321de1c340a8409b9d3a026c0aa8e208137026c71981510e1a045a04dce9b011200f46e8813d19aa033c0668e9708a62fe40d88e21032a1fcc04d80f91d2906c674e855f1f1d033609e8e9d19aa0fb406681b0827b1be401e813d1d2e3a6c0a28df508963a7c74b83df007a3744275806303da00ec03d8a0101e2143474e81dd03664bec21980ab155e522487e8caf0e221c641918e850f121de411184070c0614ba0d9c4eb0f221efc29684931fd100760ac8bf9102a1bac3c581b31d0e195c75092af1d32007474b846107ca12a4a5d8f92803b0f8c00e41b3854e015c155908b1d0906c60448bf91f7612342a3809b1c41069e1f393c71d39026e01e8dd1032a03cc37586ed0e361bdc04d8174834300f46e88e21032a335406780f31d2a1fcc74d85f525722fe437586ed0e361bdc04d81750a8e122204dc03d1ba2065450081d31d3a3a4c2588d9319fa06ea038c07103423352038c1a71d2e129c01e8dd1140201c437586f10f161cdc04d818f032e360c0d4c487205d026e50081a91d2a3a7c0218ea10cae27e409f8e871c96013404d41a987ce123474e407181aa00f46e880351d2e292c03841a7807a374471080f30322072c0d08cd5006a03540d387350e661bbc38e807102ea03e495c41a78342335406a803d1ba200d471081cb0322129c50081fb0b16132422480710dde05420d0c5e51d39045e01e8dd1032203cc74d811721de335409ec13d1d29054601e8dd10e3e435a09fc2f706063a1c0268e92827b0f9c025846f1ccd045e01e8dd101aa1fcc74e8e950c4e121474b854708a61d8a07cc5470909013606c90b4807b03e474b84a9027a3ed407c8e97009a06cc01e811707de218462b413d8982045a091c0390e7503e60268e95007a280488f8d83139e280401e911f1b0606cc74d81170b1603e46fa850d1d3a166c7198123254e3882091cc3d17c103e60d98e9b009a3a5401e813f19aa3a7430c81b081370784749404d83663a6c01e81170b1628046f48e9700c630446c1807b009a3a64250809b02a233545fc80cf15d61bac378850d0e6e3a746fa84ab0b36079c7198bab17c2388404280cb0b7a0b6c46b8e92813737a474b81b31d36114c0ac404d9bd23a5c0d98e9b1f22335422981b31f22335401e8c111b0637a474b80551d362fe437586f10e1e1cdc3df804d09d2048c07c80fb1bea38842868bde809b06cc74d803d022e162c6f78df501f204f474e883d1c422f84719403d9852045c01e8d831402013404d41599f22335201ec1b91c4206a40d38e3302b2335401e8e95022e15d410f8e9b09f611b40d0421f810a033c0c7858b140237a474b845317f21bb437886f70e6e07ec0e78e9d1d2612ac5ec8c2d03773a144618e868373069c719815919aa045c2c58be10e6a1bbc5fc81b314723a6a0d9c1170b2e3a720d3c1170b363a720acc03d1d2a0546500815908de04fc0a88b32834347ac20b403d807a033c0688a8b19a900f608b803d1d3606846fa8159031e162c66a85a11c66207c39a86ef21263a7a0d0c1a7007b00f46fa81a115de06c671081170b1611645fc86f10e6e2f8409e8e328343124474c81779d3a05562af8488807b00f42868e97022e124474c84c11f4d00f608b818f02aa1e4401e8e97092250a474c4155831e045c2c58fb10e6e2f7c40f8e21034238ca01ec3df089600f42c58c29085e1a8c74e80ab094a3a642cd8ea11c66207c1ae8735206e195c5ef8e871c420aac20f8e84822f06ec08b8e33036606c40a88c29225636fa08bce9f02aa06e46c181bb031e228c74a8b65089205dc74b83df022e3a6c0ac8cd517f2205437582a70f16482c750865715223a1a08bc8a316ca05540dd81b902ee145c23a813f1bea073474b850d008e228c74a83df00c606e46c1803d00f606ec0aa808916ca045c10f90fd01ea388466b8e9c843f087c120880904b2393a0bbcd83031e11242348fbb19aa151c5fc86eb1d3a1c6c9748e21039605da0dcc1b90375119e5598607156106ee576815518ae4e320d3c1431d3505560d38d8315da055423381a71b0606e60269217037630a40dc446781f2307a0d3c8a3139e3a520aacdf51d32228c74a81551d36069c0268b0882ab2d942338e970942056466a8e9f00be02044518e951d3a05540c78b71035f12ac00d805f140203540e690930dd61c6c3c282db0196078c9148e2082ab2d942338e970942056474f808108922b94375878b1baa2abc2738e9302aa38cc3e78ad6834f37d45b28517034e) (ReplayFast.packedGroup 6 0x430c0da8589260e18e432d905d1956078c2f894f702aa22ca0dac1d1098201bc31c86830b2a196c82e81e70b2e06d20e8d0a70be253dc8018057018a01bc26086571f2240544939349132e10620ddc5950d0644ac1c79028837318e434185950b2e44ac82e91dd058e40a20dad131087506ce4e889b5083a26fa0d7ca5f28422832037c5a100dd0686006917e80df166c0d786390982167c6a181a1037206cc0dd863f173e0084341839900de06d40d7888700363dd40e5c01b112621ac4af88f5125506ee31c859f0d0606e40d983c700de131c32d82c7244d06e631c86831f2d06ce103820f0c721b2426081a100de1a0c443815506c622ca0d8c88704a506be03786390d0612fc2d0859b0b3e350c86d8f9d1fba19d49d0856307a206c432d90bd281217c44438677035d06c633b8a2d058e40a489b81af9d721662037c63900de15048ee41a98d224c7a0d3c9090dd101be31c859f0b361684260806f03432e9403541478b66175a035cd4300d501be31c820f00de081c2608777031a0054747406f817a53dc037859f0b36233a037c4bf0982122410b82070432166c2cf87a303420b6c0f681a716162b545b389051e762d4c2148f371e0238ac23c815d028e3484706806f1279069e10c87a30c8216bc348862f175e403c8bc839928fe0a5c94e41a19c963544065856712be2ebc4954177935226d403881f082eb0eac6ec411786ea045a0b4d23f16f1057e28b8fdd26c105662de929c82ab08b46c3415187e230620a2ccc3262e07d4474413f84d60d6a09eccf11959048e36186710711045e003801d00c9040e24a838881f3023c431819d0e5a1d62079c38d05420ea41c340d982e2035e1cc92fe819f099400340a38b6217448ab8bb4812f015c20d8537181901c64da84291339013602692db00e101760388ffd009b0134504807114b6028c1c980cf29160c5c31d809705a2326402e40cf8146517c03840aba5964cec5da805721e9028e52d80a31646092461b91d68147033c11f80a3009a2824067823f00e200c431d92cb0d3a02ac7f6907904e5033e038804d141218ec52d933b1b2e539c5928ef50ce63fb456d9017171e2c3a055ca5b15460134504863b1b32196a051caa3164a296c190943f19121d7a04bc07125b6296ca45924300ba01c2048c47f1e7101c60388b230b7e2ca2038cb2900b22ca405e823f00e254a452d407196520034a6490770d1a2c3a02ec373000d013631b804d29e6296a026cb270c623ff41b78b28808b01640814043861200f61ce931e806b001c00ec8671259002e6ef8e41032e368a003c0071c663a740ee859b227d001e0388e991d3a002c2508e97000e189c74a40079d3a028c0388e990016128474b84a31d42007401e8dd10086335401a873b0de21cdc37587470156127c500849108f611e46c18763010638840f18caf0196001c742813f1d0e063c90690e91c9d010e74e80a300e23a6400584a11d2e007474d803d1ba211a48848e9509d6010c0f3910d22061ae401592f51d3e2b8c006813a808700f40f68168803b3a6c2249109003a3a52005c0a31d36002c51c8cd500863e4474a404381463a6c005801d88ae3a7a005c00b1d42007474981cf01463a6c74e80711d32020401e8dd11402010c66a803501aa1cec02e86f105c20b9c39b8e87195e01340f18d831c420b0c0c887f325b23a52021c00b1d42007474980a31d3a07b401e8a01008a024402182e7195e079c0b4409181463a740318e971d3600f46e8862708d2440c74a92f509d62342022c0d915ad010e74e800b1d4212e400e8e93039e01c474c8081007a374450087050f0a1b7c398804d1b06020c0228043031e064404b8e21054e078c06582f7061a3a1a021c1cf00e23a6404087850e62010a026c1cf007a37440cb8043809a2b5a005c01d1d26073c0388e99010200f46e882ef00163a540218d8300760344048815900bb0174067409180163a540518e9b1d3a189c74b84511d3d010e0058e951d3a28046148091089212ac96c80431821024600e8e9305de073c0388e99010200f46e8809119aa017401a80d5019f408439d409180163a5474e8a01185212ac96c8c1108de010e1cb863b1f2a1322005c01d1d260bbc0e780a31d3601c474c8081007a37441fc84eb0122335400580631d2e12446c1804305a6364423488d0801701c474c808101463a6c00e8e93039e0bbc0488cd500162c24021c4491ab1002e0388e990102028c74d801d1d26073c177809119aa00f46e884eb07f23a7400580d101b2360c743804505963a7c06787870f16010c74b84691f32305c72785d90a0e36f2067c0711d320f8401e8dd1080e170488a8e4e801701c474c8081039e0bbc0488cd5007a374482086ff22ba1c3482187310922360c02282d31e82063c153804d21de3a1c005924108823a12048c05d08b203548108122803b028c0f6803d02de007474a8e9d00e23a640488ea110da2c22048c01d1d2a3a740f48a010956350405180711d32024461680831611024674282e900e23a6430e863f007a374474d8e9509d63a7c22b80911d2e11a478e850715c1024602185dd0c9500760ac80a31d3600742298ad2803b035401e8dd1006a3a740f48a010956350439d86ed0dee033c6c1819701220ab400e8e9e819f1bac3a381e9140212ac6a08e8500e2))) (q (ReplayFast.packedGroup 6 0x2e2a048c22f103a401c31c868301220fe42ec85d1047e19cc7ee899d1406023c07c8307190102463498090820f42ec35340a38c7226cc097865a81234b5404883070cb618fc374406baa02004c2b686390106347c41f85630afa165c2bd8fb500ae25040b88683115e01bc28088611ed60e341bc837b031604241fc8f911c8e44442e9867f06ea08fc34390db00d6196c31f88b70d9901ae1838657012201ac05181070b5e190409f872b12e2182c972413f976e182c4b1410793e21cac4c640a3931e1cac4f9406ba64201ac05181071b2a507c41941078e5625f2051c72b12fd01ae4ef89e100d6275a048c09113ca4c844e9409181224c84395897281231cac4c1408794222f9ca234057802615b434188870c72004c041805729ee334c90740578c72004c041950100e215b46a185631282165c0b880570ce61a7c2e9816d0ba21dc41fc8087021247548094087810e1cac4e8899d00d626d2043ca3b14062874035c60b106d015e31c80130ada020c68f8d430ac6165c13480870c72540485880130ada020c68f807100de12fc2638d4300d625042be8597197e04fc3b8869129321a0c2de8327293a062c9a0867f06d6331c2d9814b0282069c305849d02ee015c0da891d032e238a043c0130ada18e47ee8e1b0b2e01aa041c4dd238501c605e80130ada18e403885d1282616cc33c900300b24e342b186890982131c2cb90bb093a1c2a038c0bd00ae01c434180130ada1304a6981b080e3004c26e88ef002602f426e823f00b21a0c31c88af044e173c1bc867f0d0e1aac95e881102124cd2028ccf10b7a004201fcb4f08fe2cea00ec3fd045d004e260803f002614d431c86730ba2534c0b6801d01060fe42e9823f0d0e19dc8e185410d060dd4129920f1972014428b805900e250ac4de9373163d01c628b80590d5e203c3db88110f5a22648b9862f050e2b847fc8b3080a31a0c00986390ce6174c01f853509821744a69816d04a632e400e80830a820dd433b91c3241e10641f283f9047e477c28b86f300e24dcc5908baf1669007601f85410982004c02880210cee18e429a91c3241e19cc2e985d11f82534c0dd806f0d060d6c00e85f1031a021c70f816506ae4bfa043c03f0982004c29a80538c7219cca71401d80a21304003803f0a82004c33b86390a6a470c90786730ba617440b6841907ca1a1c28b86830cb6167400e86cb00ca0b1c17681a080a300fc29a8541098218e400986730ba617447e0816d29a619dc0dd806f0042094c70f81e702c9004e31c80130ba200fc29a84c102da534c2e982532826167401f4013807e14d426086390b6a004c74780510aea0a2c12940518b6216d431c835b098200fc00981bb00a201bc02981df02ca020c341867b0a820dd4a1883770849020e29a86391d1e1a0c12983930849014601f85350c7213040098e8f0b6a01bc0ad8051007e056c0a186830982004c2d8874b07ea020c2c98010810700fc0ad81090a6a18e42608e8f047e150428b93dd26de2c8459a8b1708fe3bf2029c03f0a6a18e426080131d1e08fc341867b227616c43a585b50b6616948e185410a2e06ec0378053010600bc63780110f461a6c0438ae315ee267442a8a54810f43540c98cf9130226d41fe832116c5020e1fa867b010e3ee4041888f299e072a029c67b0c723a3c1fa85b50b66470c029802f0daa020c934888f2706072a029c107029e01469878252802716c42da867b007e15040dd806f0c72005402885d904a2014c1ad899f0122004c1c68fbc802701bc0dd803f0a8219ec2da801500a218e42ec825100a616c41ad8013133e02446c381bb00de0e2c25f84c702b20be4a08409183be05941528377071a3eba028c03f0a821304010805080e327444df899d00e2182c0484051807e15042d88057017a1e8c02885b3098214d49ce8015002616d433d81bb014601bc31c84bf098e05bc1ad85bd286105be2d8874b0b6a05bc0c680c50ca209e4358416f817a16c42da863906b610dc4ce860b02ed00fe31c803f02da19cc7ee8639007e05b405184c1003216c4221806f0b46005c2b98575037607a405e94e707f230449ce816702de077c0f5837503be0d3c21b81b283d72fdc1b6835b17e507a631c803f02da028c33d806f0b461b2400a80170aea0944152416da936174a01fc4c10c72028c03785a30ae615d426381bb0d063a3c01f85d102da18e401f85d1014601bc2d1857309823f04a698e8f098e15d47ee92a3187619dc129950303cf077c17c92fc82db1064a6982531876059c0b781e706ea0d4c1a383ea807f01bc26081bb0146168c2ba85730c723a3c33985b30b6a3f742d884430b9e0f0c11785a51a860d6c0b687a315ee2c2c23f8d6b0c7e00fa0f3d26911b64364465416d80b205b40e8c68d00b202c20ddc4c1014601bc31c86830376174ca73867b0ce6012c791913a8377130402484c700ed06e61228e70836b35fc6c5827d191905b659f8ae10a62266a07ec32719e5028e82e80a303d201bc0da88cb0375028e34181b503d232e403788cb03ce02cc01880a3260e18e4260865b0be2165c2ca81392006094485d816d06ea320c11880fd1c3d028e0da806f20ba028c0f488ca814706d431c905d018e028c2f881b90cb5028e31c868329ee400c86d869d09e64aa4051825104e614cc1a2913a836b) (q (ReplayFast.packedGroup 6 0x20403f895d26aa25243178e531252060c4c941278266049c0b941ad8302087a093c34f0afe0aa4040807b1b4e06b41cb863b1786049c1bc835d0c5e18cc4a1435d86ee0d721bccbc30c76025403e808100fe0aa471182c523ba3a3c236931086ef020403d8377220a23ca1bbc07d010201ec2a787c90f4a1fd424d91d3080623fa1aec07d1242537447c42238c5e249210bc62f1ca506b60d691e882670e442fd912e803b007409982078a82329a099c01d044617ec4ae801d23a61ff410b88910266081c4814133826621a403e807b232104ce1ae8133003a15d41ca83ab075222f433886d286bb22444ae801d042e088e0098948842f01ec03f91d3237e300a099c01d0426232c00e8edd060e01f4040807b00fe224412282b707ba1d44333831f0f8621dc2a98928803b04cc10b801d125201f4040854f0f860d74410401d803a329c29d88f30a8623641118906803b329c29d85430a2e01f4040837711e200743d5437786e6329c29d8377071a1f143e9851700fa10f4573437780fa02048af8f5d11e1085e099893b123e085c2fd8ecc842f4b6c452890b0d2a1b14653851700fa020426a91af0f8e1ebc3dd85430a76144446e804d08523f149ca842107f24b2c497413380fa01ec0998681194e085c2a1853b1216237402685fb0256216c8c78fdf2601085e6538681042e17ec766812b06de150c42b822310990dbe2b8856f10a5085e1c68ca70a2e17ec8b8821706e623c45e7862f11fd085e653851700fa01ec088918f0e521ebc27a919d0a860072099c13310d215c41ca807d010205cc0c280f3120222f4467867117f6363c2588584826701f403d836f11220ddc35e882726a21cbc3d38903033a085c09943778c6e22421b7c363059e240a1b1c07d00f64d441aec62f12b9085e1fc8081042d0d4e4a491d312b90d3e2b891e8842308041084349875a13ba1a3ccb5000d0d164ce8a55153a2ecc57f432b8aee1a1445e430d8be625341c34303a11e0b6217bc63b062e282a17ac02f1c624a82178c10d17d90bb65328172844b169c3038a368403080411242e984ca3ad2173cc99228e0b42172c4b510190b2e12482f4855b0b640248be884db07440674231872647ea0e8cbd3228e0f520a1c11112f5047665583d8808b01649c1811d008a15cc3428013110e53e2022c231028618cc0224143846214740a181d1165908c60a1805911064b245a541438026047608e84bb0286212c31780590461050e08e905b097504761b7811d04ae050c2958521045e09b43178917198109b63178b4a8287047402c81432a5208fc05e82e882870ab47ac411d80b209b4084811d0596220c173814305c90b9e0848059277e245c3198cc116950b963468d0a859709b4084805905e24efc31682e5017a08fc622426d80b20b9c17682f7047e09b417882cb0c5a19742b042f785da0b9c02c82e9067d0bb628b8059017a08fc19f83b906910b9e2958521045e357c290852b045e0164136823f05cd09b628b868500b215840b98d91197a104447d82ed04da19742dc42e785ce0cfa17ac245142d0bb6173852105d318cc17a42e78c5e18cc5a542e5837614ac1654231846202f216dc3f902123522165d457037508f64d184e1134a25d411e8964858f0c84a88839d264209ec14c42c38ed2549a156c2ad150203fc53d853921b629f4160c60718b50ab64538cc104ae29ea155c51f10590aa68f488250ae24812152c3970d8a484a081c18502050a762d38a36852b03fc134427d80b21aaa13cc5a702420924303928c84d72c1c22141b5836a09a600981a084831f7c1248760846b365c0b69012846308fc19f40438d2a010a09ec8b10279089e9218d1684470ff4808421f8656459a10cc4b11049085e31b9366840f1a1456c41fb8d121a6a0f8c1630a4d02be05980ae83d715d411a8d3483d30dcc2a08bac83cf0abc158819e83bf18bc19f41b58c7206d20e5d4ab1e3907260dd86390392072c0da822f14a2294c320862f2a29072e0088a548393072452a82e506dd07260098a4d06e633a435a822f149219cc28c91b303924c9a0ddc1cb03761da430b86bc837706ec52781cb1e5506ee0dd8a970396185c0ef41bb839606ec56e861703ce2be4947822e83cf07a452781cb0c2e1f64408815925462c120ddc1e7152e06ec52781e9873a1a540e58617209106ee0dd8d371609079e0e589fd0c2e1af43b48eb303bf4b6c1b78b048397072c527869503be2a5c46f86e90c7e236a0efc8df0396293c1ce86950c76403c8308f8883970c9c1c781cb16021a4446f8b030c8216bc807839907060a5c8bc41cba1ba2c140ddcb0301631a2400680b0836b400ca7b8bb507ca0a520d9c5af16ad06c653e839d1589069e68881258582049432d41a191b612b4414878d1195064e317927882ef18e408d416f871e0c443a24159801a41a20a1c23f0ac104fe124830912ae1d02097c3ff0c6618441248ced0241041e86d80f98c72400c5da846307ca0a5499d40a387260c5c2894091855250fa041ca231b6501c663f89b480df31942278c5c80d716a48714057858e196a009c4c1002618e42b6868300ae00647838e8f110e405202bc0130ada1a0c443806f002620fc2b686390106158c02b8597098e041c68f857d0af6028c7da8941240e05c4a808071216201ac04883c3273a) (ReplayFast.packedGroup 6 0x2a3a099c977130a259c09989b08187099434b8321287e1d943af87ef0ed6030a1bcca5113322b7c57d93a915310dde6ae865a828f10340a342879f3222242ec421b92da14c450741138d0616c435083270cfe044c1438cbd04361ef2089c113124e1a0c2d886a1064e19fc089863d2385086e127821a850f249c089c5b106ee328c1fc80bd022605644089001047e0cc433387ad001a1f6402284ed050e004c44e805c86ef0ddc0ac8811200202f411f83310cc2199c3d6804520060fe4668917286ef05644089001017a08fc19b810927be1b145e6436f8a5601720c4cbfd1cb5000600081888467000411940f7800203da1b1c00120550d7e000903886bb00043ae400f8002003a173c0010e0d02b600080ac857b01f403242ada4860b9a154ca8114de147c52a429b89721d32149caa70a4a2b12148c38d19a60e0a147cb850535097631a894e844735641564195a92e04449e441338c160a4208dc533194d02a65ad828f1581029e53980cf16b90296132860b12aa0924510409381ce3c3c03b80190126441c7814093a17635644408077002a011c04980a51bba3bec73b80a70a2e13ac2258d91048a09244fb93110375024e6ee8efb1b3a063c0ca8092814b01dc00c84ab014a3ed478140939c5220f404940a591023bec85d80a5014f179478640a58a2e112c7ce85611339024e2488f0881030c0c69d407f99c6348c2f38d3280fb033c537407b80261ee2027c04f183501e630391aa803b1ac4032400180f201fc05388110f42000411188fe800301e4319808100f61e8449f87c5003a23bc000401d80fe33da000c07900fe000400e83b70022016449b865f00fa23fc35788110e4e1f148b7935310ca13741df407d808a000203cc001003a0edc008807f00fa056440883270f8a1c9c4a1868300b201e404080bd0c72004c49b854f22de249443281850dc6060ca1d8e29069a248a03fc001003a0edc0588010803b0004052801d102202a408d875300f601fc04982cf026621fca7c8245057904ce12e875300f601fc8e98c031119024e39381330125088e040918282671e640004093800201e403e808100f601fc47c918f10ba15c40c285fb25aa2e8c5f8867117f62fd425888770caa01441628092823720443e2825d00021e6403e807f1242250c2618663032502a6054811b0266088c1498001017a004c31c82a9058a028a154c6830c724b5415b82a909ad0ade2ab8824855318e400080590d064b54040807b0ab636a2149c00100b202f403c807d00f6131462990e90316358a111c001062e1a9403c84130042087e1d482178756225a099c811000202f411f87c5200201f4040943f113e4f8c2a84127802615e208dc0010c72268408d81550179046e0008059010201fc76940a98002028605e83a723fa0e3451693a4803b0004008801d0026230400088c723a61fe44098158803b007405082491181028611f80bd0001007600088c700b2028446080a710221f1431c80010022007442486a500f201f40408173064e046c45a80bd22be093c12888bb09c60b7a053c001014b016483440a1a67a47d48e9401d8002063c00e88bf00261b94460401d8002063c2b0823f0142204400e852111710076000940b00390286a0f88c6803b1abc00688948003000400e835d112a085c438807b00fe508412287650eae36da000c2a9042e049c000887d22de1ca43d7821f014221bc69b8875272e21e2050c217024e0aa4000887d22de1ca47ea821f287e525c090823f10ea359443f4001824e085c10f80a101520294053801310fe4a8c2a0886f21b60c8421081210492181c13286990b4e1d943af87e30e861fbc3b585c9052617b41a1844f0002143c4394127848a0c241ae82a9024e01f403d807f056e1d543ac8fd50e5a45bc1af81ed231e088c19b88a51136042495e813286bf1d5c3bf90808553087c09382a91ffa211a154c127003a212410b884304470c8403d807f061209141ee42178446085c154807d123e02041af91af12150d7e11182170f96209c3178936842f0aa403e808100fe0d7c3fe87cb26a6004c10b82a9010201fc9aa892086bf087c154835f26a6004c03e808100fe474c31489210842457c34e8e1b11f10d7e10f808100fe1f2c009835f0c521014210435f9a2a250a111c2a9024e01f4040822310b2153c3e588270c5e2192111c2a900fa02041af916f0e4a1cbc3e1854f04461af21afc2a9003a01f404088bb0a9e1f2c413862f118d0d767fe821e869f15b487842a985520e3c10f8127069e21948fd856d0ade24dc47f916f0e4e24541a9c51923650d3e1c7834f0c5e087c093807d00f647ec2b6856f10b64d4402e434f824e0e3c10f808100fe18bc1a7885723f6367c1b784210a3246cc3d6937524020fe4801885c869f46d48b742a9871e049c00e807d00f62124463862f0c7645c49a888b4843f049c434801d119a087c49d916f0e5e244c4ae421f80262524093886900fe087c65b8890843f0aa44818685043e24a42b688868553049c1b18868843f049c434807d00f6151c15487cd0e5e06740cd810903da04cc8c78902826715cc29a8797249e304424285a30aba135a093c127043e04cc3a887e900260d4a099c1270266224410f801d119a01ec00992c112910aa603e90831235087e093835f112204ce093807900fa))))) (q (q (q (ReplayFast.packedGroup 6 0x53542a18fed107e477433b86731d7205b42e881551c0e477480a91a519ea0e0c364802a807b313401f828b018100c600e86390cb63ff408384ad002634b485e8173281217c497988250f260e2c364802b0a8649aa015d1dd1fba3ae433a8e1c804f146426c401d803a0e3c01880130c7a0b8c2bf8027268e314c00a802b030640bc3da816f0bd5009e00e801f802633aa00ec0ab0c7a00742e98ca3004e014400f82730cee1a74350843f06ea001c1c78e5f0bfe193409a8f0f05063b6200fc01d004e014465183f90c7a174c1c780ab00260a9c67280b7002202e405d8f07019247e40928f9103960e0c1c3831120fa0c7c33b92070d6a3f740af815b02c200f400f8ec304ca1bd200fd07d0526097400f86f4807b41f401e8293031e09746fe80df01de3624a898ce081df0a146458ca9084e327a06fceb5050a348201ed07d060e16ec305822f039209940d9803d1c6a374c66d814d1b0900f634b85dd007903261ba854526c2548403240bb871e18f40b685d3024a17ca05cc0ab016e009c4ed8b850026132205bc027003a328c31e85d300261a0c19380b701723c1c1f483eb26b60d5c1a680210a8a315c63640b987660c9c65e863d02da328c2e9838f0156004c3418d1301723ee40c08105020203ec63d8165063220ea05cc63d024a174a05bc3270c7a00740d385d280a30e3c018805104ea0c9c48640518c7a05b4651838f0062014490d8c99070617cc1f2860e80a318f40b68ca3006232f404e4027803a328c205863d02da174c412838f006202ac01380510c3e02e405a889719fe0ed2028c027003a004c49a80de804f007431e85d3071e328c205816d0156009c7188c5303020e2416282a102f6225a00ec63d0cf616c400e8d11024a19cc2d9801d00a21a0c2d886790cf6344415080b702f202ec97e838f1cbe314c0c580fd01f60404055811f024e0dd419e86cf1bb502de33d85b1003a014433985b30d0619e468882a102f202ec05b86b51fba058c31e81250e2d02ee055801101fa187c05e40b7815600c4009863d016e09442ec804b082a15149b08cba816f0194221838f0f360dac1ba82bd1fae0d12028c67b003a4bf41c78e5f0b6216cc33c803100260b7c605818104a2314c64880bb004100760558051170a02dc1c7867b1cbe16cc33c88250c7a3ff4064801d0ad6062c1c08d1305ae45542ec40c9871e19ec72f8679004206b4629401d8d06221c1c7867b1cbe004c00e8cc10af1007633986830b6219e402880c902f202ac5c28ffd016e0e642d980130886045c28b854501de21ec00e4117818e02ac05b8013043a1a0c4438b850b6619ec31e84ad0cb60a1c1a581a30af1014633d85b10ce61a0ca7785b1071e19ec3c98e5f0ce602ac009863d0cb60c64417878f0b7a0144a488fed022d059685d821d02c904e61c78e63180a354410e8d0f07660e1208aca9d15fe267411781f51f4903be32b863d01de004c93540ef99824f7c66e40df8d0615e444340ab84de037c0da863d0d060e4c0c488db062e037c0108139058a1b2c25689b3002602ac93482a7034215e46c084c9200613a478384fd01ce344c0778114842335645fb418984fa037e9348c53098a236c00a802b095a0ef446d84ad24d213140558317072618f417e80df19e2084206fc2fd00261a0c365857927be1942055c39324d2037c13180b5042e18f400980a306ce0db413183cb11b618f406f82cf002602ac12794f717ee09a46ac867909ca175c17c8188849f098c1c088db07260b3c93480130c7a094412784e304d216c432691df06fa161c2b5426984c60e043ca856b094e5022131c39301be0bdc46592690026098c629883f11b6139417e88f7053615aa131c43506da098c055c2cf0c7a02ac13442638c7a0c5c009826324d509f6009863d014500fe01f809100ca0044048806502b22044a0f8b4e8123024411f8b4f0c5e1af414a8769092e09f214ac091047e1af43b4837104fb50fc5354091812209f45a4829524b619cc35a4295807e2acc5a7862f0fb220cc1b88e6114d509f619f8ffd007e2acc53581fb8ab220cc7304091812207ec5a48a191dca01920fdca1901220cd40324091943200fc55983091ffa4c84535403f807e02441b9882303f500fe5a7827d03f600fc5f18b48807f024414a803e83f72d3c0fd9329143100fe589809116862d3c0fd8ca70a2e0e4c5d0862f1a5226c42b88b3b007e133c8ec427d840e02420fdc09106424b6c535409180ca0cfc5a4837914d607ec0488769103609f21bcc33f169201944a2839906da10d419a8a18867f019412b815910221f7c0068249267a2d3a19ac0bd047e18dc3098a6b05d7003419f429380260c1c1bc823f05d603e45598293148e0cd44c642eb847e004c183837905d6440453e851f14d50bae11f8013060e440453e8bc712f90a2e2ef8a1a84bb18e477a801304ba15c42bf8d0c84bb18e4145912706ed02ee018863d06b64c4474791dd009602ec38b4127871e049c8fd4113849a097207cc0f9154e2aa417586910c5e1ba207cc113155603e40098aa51552004402c815910221f7c124933c8227101407ccaa90c5e044c55285a901f209246a78aaa822703e45558113002103e602e90db0a2e4aa46428a8f06e203e455291b30492184473f41d78642075a15ec375057906ce5c78a9b0366) (ReplayFast.packedGroup 6 0x13040278c4f082e311c02c8b3c80df19c408a86c3070a04041aa806e822b04040f1806f098244fa037c06f022e048a037c11500de048e08a804f0d061a043428e171722011459e4115822a2e5c0808597190d04560808117022a12d4360866f1f4e165c0664117809e1a0c342841710be040434085970a8904563418685082e013c08b8114821b00cc35f865a82032e640198c43051a31da072c0eb1b2501be254804f21ee045a01cc5e100c900ce32b806f0072013c3418681006612cc5cd80e5111201dc62e8019088631942258e2d18e500ce03780390d061a04121810117360164019825507e22e1a080c0e51fb501be03781ff00721a0c336866b22063cec254802d0066195c2fc82f320f23574278810080df00e402786830d0a105c036810d00dd045e22e845918b9045662c845b18e504360868df9172504362268455172100e60ff8038820b212c64740df8d061a0434288e10492212c5a6403981da041406f810d020a00e4341866d0cd619c4340803304aa0fc460e8115018e040408b85fd19b204f208bc6810d7e019477a8748822b04341898896821b041401c86811efa037c0199035225a42a4121877300c9037e01980de820b112436086c30d7e043419c800d189e04140b1816102b6053c5cd8c1305e22652086c4c10d0a1a24341825710961ab44089001021a29eca1080331451043634286890d06095c42594e082031b0c1b68101062a0c3c1a4820507ad00e622486c10d861afc3378115008a01646278c7302c214fc235846302b6053c6098b9b18ba26545f68039021a073419c8e91076e07e40c88c7717fe12d497480cc822b1304341803304aa1a041f886710d86308c2558586820b011402c8c7282031a0c340825502a103a6074821c81bf1a0c34085aa815f091c5f5404f809e02bc10380df020202bc027810525462942082c101058e2a6206fc04f080a02be02780af06e202bc24b804e815f013c057945f015e041454a80df0376013c86d8517153618b44164105820a0cec5268105009e02bc86d81078a2e20b2082c0df11bd02be06f81bb0c66040452880af06762a62057c0df03760404528810502022b7c057944d133102be080804f0d0202bc0958af3072a2b7c653851715120e643708328820b33a40274101809e007c0dd860711be256a07ec5db04d9037e00f804e815f1b1c362804f015e03f412485bb04aa18ac405880512b6378c3ab8fd50c0e04241988665063e438c20180df0cb2040206fc40307f203f406f828d020a27dc18480f8820b03f412485bb04aa1b14315804f0fee239c28388eb0cea15fc35a816319990406315804f020239a42488d75057e42c44fb88e702e5040636286811a3a129c6b9869d0d3e06ba06fc1010d8e1b140278105020e47ec4ff80df14a250847ea8ec913fd041e36386c5009e181c0574105a8be013a080c04f003e06ec3628231049209541b98e7681fb1b1c02786c523f5037e96d804e815f47e40dd404f809e037c05780fd0db6056207ec04f00b20724347870a81bf02bc00e81ba815f013c12b8159102216ec282404f815e037c1d38803015e037c02785c681bf037c00981bb01fa280c31a824d0202267446986bd1bc62b8c3b481090662199463a87968203037c2ba80fd1406004c0dd804f15ee04045718b0b1f0e132c940410181be15d41c88013037603f4501824d0c6a013c57b94dd1bc605c40848eca81fb037c00981bb009e2bdc1c785b715c6133c07e8cb900b618cca198827288e1f2c084812d14861bea07ec0df071e16dc571801303762674585862d01df016ca2440df815e2a740278af715fe037c4ce80ef003a06ec585862d0356209c0b887cb01f711fc2a740ef94062a7406f82451a09037e0b9804f161600740dd862d104e1f2c5ee804f15ee3d7411740af81de295419080df015e06ec027824916162f7431040ef94aa0b1c54e40df815e06ec501863529e62952057ca55003a03ba027c0af1406037c07d81bb049a05cc0c280fd00b6105c080804f02450406a7d820f09a103f634287c1152503ee01080df81be295405780ef940618dc7d48321290e280a06fc99d015e280c12280df153a02bc5018afd23f9037e0578a03048a2fac4ce40af9616007406f8a9d01de06142b888cf0c5e1f644198e6114aa0c9c05740ef9616007406f81bb0c5e0e3c31d899d100a1ebc0128ae311fa329405783270689037e0dd863b01be0b3c5f88ae300b626740df81110fca1f9c3d98769232d037e1c980af0ce218ec18b88af227e07740ba40af815e0e3c0778aff01be0e1443b8b0b02e226743178a9d03ea2e3463c924928ce2b8a06fc39901be0b7c08a40af871e363c476913f0af602bc2638cf0815f0e3c1c180af139103be117863b071e23f457184cd00261a4c0dd80ef115e19c402d863328664124a2481f71c9903be009863b071e23f457181bb045e2bdc58584cd0d2616a43168f8128061ec4a6e40df8afe155433788868193007c58840c18a520dba05dc163012502e66f3815b1e0502de28d93b280ff3e1c5bc405381f2146455b4051a736163a015c62f1509007e7fe801f29ea041c00e802b002618e4028401f803e00aa028d13f018a17c41bb402b805633a400e94f506e6014c35a4031947a01fa015cffd0026007401891290c7200c400e90290baa)) (q (ReplayFast.packedGroup 6 0x36c19580c10006013c06d91a310221eb431d8fcd0256029c02640db8006036c2ba88bc81b71e6402c8561047e54a40ef8a84814f0da4019406f817a039c85d4051802612ca01cc9c1088a114422e8d028067014400f806f00662aec019806f0072029c07c4039820a00cc0378a4100a200e429d93d721b6132c4398abc814f000c0378033155a036c02780390a36221446a8ab880df04340288ca70a2e00e41ca806f19d22a2402e8b0d07322ee2037c0db009e0ff4274805100720e54082820d06e60f6c0378417062e4aa412a81d1014e0924737410d80a207a401c410580a24b6c0198105157a036c027805125460dc40378abb04922ab42bf84291e0209ac73a4105a1ba014206dc06f00a253d408280db0066290402880390a863fb486d8675157a4f5c18e8872820b1adc02840db80660144a7a8aba8163181c35d4049a0b224cc900403380920cec3198032809301447fe803300a2092401c810107f2100c64e8a5880670b1c019804900a100ce01992a300a100ce05880db00de041402880330d26147c86e8d3716ba332458d410580a21a7c7f6804e81b7287c00e8b548163014400f82a700720e44193873f048a0c242fb8f8880a30144058801101b6220c05840db8006036c0588039287618ac41540db803a02c40ac88110ab22d7a028c0b10f32036c055805081b7036c058c06f16c209240378b6101620ffc080c63301bf438c1618f2881632d9c0378b610b52013c31980391bc63024871810916420fe429c8d9080eb0ffc06f406f803a014600180390c7250ea01cc039002601d40588b61254601242a090db16ba1a64037805128b902c601c80b101bf130402740b180a218444ad406f80a201d401c806f15824a8c2a08a410026436c55d827915790146028873f00a2007c03a8039144e18d4058405180ea00e406f80030072014431591990ae64a8c2a0801f21b618cc4dc8a7316362d7408880fd84ca108a028c07500de2b04319805081bf18cc058409f8802013a03ac075013e036e4418b5e813f027c0ac80db01be2044138905b163d037e03a809f02b220442ac89b8813f00e4009809e81b700e400980390ae6000c04f8561047e0bac443873e8163004c5b040798006221a03ac0130071014600f8aba807301d4028801f007226e45aa8079176629ca03cc01f16aa07d469b8b1b0066044496b403980a23ff401c87691e5100e63198039024225e201cc05100ea00e408886bd100a1e0c3f08079067629c203cc61b28c2506429d90db00f229d201cc075251229c40fa8c790d7a05c439793bb0c363f8415a8399007101d6028801f00de261c55c8abb157e18b440287af00ea03e4088919d155901d60378051003e2aec55f862d0d7a1da469b8121148101460378051158201bc00880b1157d0146037805116b600440588b5880a3036c02889bf00de2d9c00e8a270c6201d206dc05116c22d9c4df80a98c5a4ed203ac30901510146028801d00de00440ac8811110653c4512405180de00440ac88110fb2016403a862d137a07d4022805080eb01bc008815910321f5c4dc81f5008a163a037c5c700ea01bc04fc6e514e60164487406f80ea01bc53c8b611a9a2d9a03ac07500de29e40558a270e7a53ca03ac561047e02ac04f861300262284538807513b1027e00980ab0ac208fc34480592a52296453889d90e7229da03ad4390a563304027406f994e150400f806f00ea027c59c8a73079e26e204fcce9003e2c6a03acce906e653d4027807514b24aa458e8605053a281c1c980fc80eb01bc1b994f5009e329c28b840100ea09249b9407593562d1495489ba80df33a4a7a804f136e29c402e8195166d012600f8a7280730c7c97e89d88067007c59c400da00653dc055948e80070434001803318ed000e03780df00ea1a0c001866b006605740b186c10b4632d4006866d0d021a1423485fd007201943038104806701bc06f86bf0d8601d43418255009245340ab80330606052c06d926102ba32d4001866b0ce232ac1b5811680eb000c037847300ea000c006806f0d061a043428101022a027c2328c2518ba13aca91409f80ea045404f812c822b31cc080c033020231041448c20820301d40968101013f042400180df00de052c04f84c111c10406001846900dd00e66188c730cda19ac3408c610bfa00e203ac0df00de00cc36086c30d7e055c5e28bcb05122652001c06f00661b0c35f80751386000a03ad51d00dd000e0378d5900de037c0ab816300ea013c00686c10d861a0434281c70202000c08a8c01174e30840cb8bbf0259045600686830d020fc2001c033178a2f2c15780028203013c340868514222f9c5eb851b143901d606f815d00dd003606f806f02ba07fc00681010212045408b80df00de01d40a584b90cd619c4655836b196a0c0406581e32012158208bc06f00ea037c0a5816300661b0c3408c6303fe047208ac0590202013c08a80df00de058c63941158a4604b2080c0df00de1b0436186bf02ae01644ca400d81be01bc0b181010d061a1463b800d04ae212c638410181be01bc36081630b45037e0378101022a11cc6278033187e01bc62580df05060d1c60c4115989e0404340804f0d0a04546248451022d04560808681009e1a1408a8c4708ae045e2a28c4a822b01bc34186852159040634186810d0a) (q (ReplayFast.packedGroup 6 0x71c03d833a80ff01ec193838f10421f0c0da94032372420a006c00d00fd087e0068c9480a70034029407b801a01ea03ec00d00f9086e00682a880e300340384087801a021a10bc00d17cd083e00686ce80cb0034032420d801a0fc20ffc00d185d016e006805a83f3003422f417f801a05fa0fbc00d057507c6006949883d7003446441e9801a29ba0f3c00d168d077e0068ac883bb00344e241d9801a25ba0e8c00d13a1072e0068ad48393003459a41c7801a2a320dfc00d16e506ee006895e836b00345a941b3801a298a0d6c00d142106ae0068a2e834f00344fa41a1801a28ea0c8c00d1501060600689e282d300344c84159801a2872096c00d1369049e0068980821700344d440f3801a049c01981590216048c5b980f3009e2bd47588b3481e70034085815912be083409680f3062e05d444b412d801a049c0ac810b024606840198171030205a459a9067073204b20b4c00d02b2042c4af839b012a096c006812700660564085812312be005c01682ed05ea0e640b88168821705640d1800d02b20e4c4af810b16e606b40848c2f185615cc0f88c06821700344e888270fae042c0d581910b21042e0d083210216069c7f041a3801a068a0d6c00d00f606ae9c281a0821700340848c2f0216043e0ec8796821700340d389d1024e042c08781a116e63fa400683210d2a00cc4ac8b7303de07cc3ec86bd20922084374876d0ed20e8c3e1943f210615342a784db09460d8c1ae82210685069e0068159034702ac3dc41a1801a2a341378158833f003459a8cb113a106362b68078824f00340c6812713a22cd40ac80ab00fe1ee4a254127824e05620c6c2cf02b105f60068b73031a00ca0acc00d02b22dcc009800d00fe05645b984c102d505660068a3b0b1605cc4e8815923fa0a5c1228c7c82b30034546800d14765264a7941558c0a013a05ec00d0f7102860068013080601fa040c4dd006501be193806e80b3326413a8bd3234901166ac8f99010100463cf81111985003602280110156004402c80450c72003405e884f02aa087c1484059808a0284008c19f02fa0164022801d0022532ca178111068100460088045003a05f40ac8059111e537c660804f299620643eb868a833f0164022801d02e505f6415801082571274027405980260112026d38d227e432a022c17d110601342df8b6b008a3f32026c63b0b7e220c02c9069071e0134193812b08e105f60be84f100210136260804c831f04240c4c8eb0065060e2b1803282f72a0c7308aca82f3103425b416995ce2d4a092c51b009d03be7c290a50dd101fe0778033169a135403f411983460ad40cf40ef8312272c0778119165e04440c780ef03062b3c0bc845e823303bc5b68183159e15bc08c8539169a013c677811d146904662b784dd03062b3c8ea8f6b021204645bc87b9283e202c41987f5071a252c9c28fe1150e0c7c092816881df060c567838d12960684077817b180e0db49c28a8681df06840c489cb098203bc597416982d201920c1c183034d05ee0c4817a834f0edc0c48b6d18d21ee47f44189834e06240c18ace831306240d3c12702e5068e15993bb0e521cb47ea8781066e079c1e041a18ada01e422f41798342272c5bc87b9104e1af43e58769023a09bc5439497165e15bc0bc8b4c834318ec5b6820d12960c5c0d080331786232c59781750752225c57a804e834315c40864189876e048c0d08a35150e50843b387b30311068656782131231065698c8032831f20143d78c34831b133c2a5418983d61304597804f26022d320c1c56d00f228d422f83cd061244045f58a870572272a0bdc9cb0212044495e8b2e824f0e3c31d812682f34a6c019416b809e1844124863307fe3eb20b2c3fd009d057e1fe8b6e82a30ffc027414f8c76029a09ecab5027a2ac40a4846718b505262d4863301361a740a4814d8492438a0a4c40307fe03e4359804e827b007c04dcab7013616fc558409b813600744f4409b956e091431b82eb29e628fa001c003013504b600181488257000c45741278006325a092c0030f51048e0018cb88243000c61c411d800622f208bc00329f504560018424821b000c96a410580064bba060c003225502ce0018f96814f000c365406f800619fa033cde3270a3e7a006c04d0d4a013c00980670042007400685b100b2030435788170fde204480080a700b24b8c037897f2842086a037c63102090036008804d00ce003402686a5003a019c010804f002618e403785d7047e030402c86890d52205c3f780b304360414053c625014d02ce06080590d121aa4408900128420cdc05988ab022218c44bf410592d6299c4b040a7902240040d780a70167298448889d4814f205c3f78811200201641328c9b28422e240b5406f809a019c00e86390469019e02686a5014e008431c80131a5a019c2d894f7200605b4008926f1d72251c845822b1776193c32694a1099202cc1718c15031a339c1484067809a18e47838013009e019c00880590886036c03790bb0b9e465421c406f809a18e405380670022036c0aa8f070886016400985d124d60a4400183c9078a01bc27c8f0c81b70c6ca5a40a7803a0132037c04d009e145c0378038809b00442788799009e036c0268561047e029c295861314f5029e2b0823f0f32468c4089001287e3f3453d404d809e) (ReplayFast.packedGroup 6 0x277c0978a3080db03747928f1f08963c62026c091000f00f40118ffd1f22001c02784731fda1b7433a81570a06013431986bd0ed206bc9478a2b288229f2003c1fd007a008c7fe8f9101ce01b422480772176005c13a800702c601343088073145604fc56240738a3e0aac2e18e80809b007c5658a83073a02aa003c449000e024a01ecffd1f22039c653847302c6013c03b90bb2552005c0fe82750176001e0038c9304fe1134738402380160d9c0b18ca680173e447fe800b08e6058c95481fd0c763bd407390bb071e356416c8657022a13245c28035019e0384048400b81ce3e740ab8f911fba19d42818ffd0c76436c77a81fd00f20e3c00f806d02ba052c011804f00ee35641118019060e195c04a800b09924654a488b85007a01cc019804d01c604f401f80a501ca2f1c5ca8cca81cb05ac5a040e3a1b63bd435880e1809e007c0d880e30a3e18bc4164073809e038435881b101c6147c114400b8b2a0d3c897803300e6038426a804f127205c435880e308fe130c00587cb0dc220e40bd40e382d62dd2070c03f1ad611fc0b58b4a80e7013c03980a5007d01ce35889cd138e1b8420e40239ffa3e7407390db1fba19dc0ab8f910cea0e3c72f81fd00f218ec26084bd00e6161c01180e10f26196c2ea81e1065e0bd2070cfdd21b607f47c8882507ed008e1c786771cbe0e0c01182a3012a0fdc01740dd9782115c5ce40cf809e02ec0b18bbd1de102964bb80a5135d003e7d8800e818f00342d3820d281902ae5418a3103ae2b2a04dc97b04ca271a04ac2b70911022e872812a809309140678180807300e402483990146007405e80992806026a01cc01d017a028c1c7863b018e00e416882d701160c4418c8307153e012404a80ab17a20a3c33e837f104a15aa055c5bd01ba0864081409580f6007400685a9017a028c1c7863b018e00e416882d701160c441838399012a2f4406e838f018e0e6400e807b001a16a404a838900720a9403c4095863e0c9c071403981460e64024823f00f6007405e80ab018e0e3c31d8d3f00720dfc070403981460e64024823f00f6007405e80ab018e00e47dc80e5012a0c12055c00d181202aa072c01d065a0962071c03303ee152436840e18066007405e80c7071e0e240b881f70b5903761cc832707121af47c481710e5e05a40bf819c815702ac02e40c7803a02f4063830700f60e6406e80a3001a1f647c486071066019482c814881bb00744ad800c818f01ec1c0829700920e3c00e800d017e00cc39193550c7e11dc78e823729b102fe00e800d00f602d614b8d24815703e430d810a814f031c44b40498c760e3c01c80a300920ecc0f283750982045421d40498c760e3c08b80b501460ed419386d28073076c01c80a3060e0e6405380e9003a0034051807b1d6218b47c481df01f2012404d4039807218ec1c780ab05aa0e0405f929102a607145cf8f1c815703741d880a7007202fc1c792910156076c66f8eb102ba058444b84a9009e105c1e140dd81460dd401c40bf814e076c0518ffe8157004c0ed80a3015502ce31d88508073076c0518039015703ac10e839725222e7c30040398072038c26084bf01ca42ec16680bf05a500e631d84c1097e168432d804f173e346401c40a78c760e3c05940a38c760e4c051812324d20c5c46d9451097e131c17e80cb041205d2051c0090156029c02d800d062e18ec03d81a30b52236c051926b0c7e0a5c07086231b962fda022c393015618ec0228210801309bc1c985b702fa0e640538393062e02ac31d811d0756035c11180dd01c203ac5fb83030012454c2a4813b031a059a06ec317014e03720c6c517264905f646580a7042a0c5c06ec63b24d5029e46d817d07260c5c31d84bd2812232c05390bd01b9029e1c980a7040206dc72290fe82fb131446d864f24d212f40658317040a05d208cc2ab009d035e04c807b03be0b3c01990b703cd026603d801d001a18b4402809903ce046426e856f04921fda04cc01d00f600343168eb1076e026402782ab02f9026603d801d001a18b4758880b0fea1f8c1c78a150b5214e40c6803301ae3e1c00b80190822132c04c418d80f651ec472417d8136079c9da812c81af01ec3ec8833104e1f2c1c7803301ae046404d812d0326398430d829703d20e64a0a830c823300cc079c07b01b3209c3e5929a81af4a6c0f3407b80f6007406b407b801a01ec06c81d10aee01e406b40d981ae01ec1ac80f30c66072c3ec87d30e4206fa06bc0f30396035c0e881a1023206fc0fa81f10fb2036208cc0f30396004c057800c81b31dec84040d7837601ec0bb800d03f206840b982390a2e20147ea824d066e0b6c080407b80f607c400e80bd00f703640d0807b0066063406b40d981b209140cf40d981e6072c08c81c7073a03649e181a0823303640d0807b006603cc0e586e307324f0a06cc12301af07240df928f036901ee0e4807b03fe035c0d081730231035e11081bf099e03cc0e580d703a216b406c861a81af08842a394dd02e2035c07981cb20aa542c0f6810902fa06f42759142844303cc0e5833b038d07fe05e801d03e1046607981cb00f606fc0e881ff00ff07d408c407b80f601fc00981f880ff01ec40287e10d7a1da403f8013001901fe0d0824d2a4e06840e4824d282e067c2e584eb047101ee07981cb00fe)))) (q (q (ReplayFast.packedGroup 6 0x7d4840406b848e01aa029c1ad01f202bc085404da3d6005a01cc265170500d6088807e80674e140f4402581064f1c019401d803a003403d862d01d200e402688050f5e00d402981dd004a0172029c0e9001a01ec316805302160266947812c80a7003403d8053027a02a403d4053801a18b404c93b500a502669248b1901f100d601c804d003a003403d862d01d20204034809901ae05a401a8109020e1402026c04d00f100e601c80b5064e02fc68840b5816a05c400e800d00f618b407480d9023618b435e876926ae35a206cc01d001a01ec316838f0b6e036404c813c816b01ec01c801d001a0e3c05a83868237083c19d817e822f48fc0324115a9e606b2035c06b00f5043e00691ad00f5032e0658126805300a41968fbf045a2f246fd410391d23e7c0a2890481e31b1407840fb9f0e01ea044c6bd111616b200bc01701d501be0448082802f15d4074839101f601bc00b867d0066020c9e380192062497200bc06f0aea0e441c2838928de0bec00b90310386080c36940fb801a01ec07d839108fe3b2412693551faa0cc414b8667063e210207dc0eb01d201ec009800d041a30245d881ac81e3045c075c17301d30074006807b0b5203a4036806f072218cc01c83850cfa020c23b907a81d303a400e800d072201ec319803908fe16a483d40e982e201ec00e800d0c663e0c07d40cb811e0602001c4c101d2000c103801301460034106821704aa18d4055841700b6173473787e706da1da4a1f820e800704241098575072a0704091927f1a4e032c0f180eb1dba000ca118cbf05fe20c2075c313042615d41ca89e70381032e2ba83950182084c2ba81091a4e048ca1184bf098e2ea41ca81c124fe3b740f080cb05fe2002074c109021d00f66748eea8037006c6a3803c81cb01a40c1401b87f2006c070800d00f602f403540e18492003204ec1710105006e009803d289e3ba4a7b8f9101c2006c0bc85ff0cae039200dc415007a006c115809d269103962d8820b1865038601e944f00265244a7b84151f22028c129822b177644fc32b8cfa80a34b1c0d5403d807a0194058803d00ca103c303800c807b01441fc80e109ee0394236803d03f6329c07486070c6603ac2bb8bc3250227c2075c98d258a3fa40cb938481d307ec3038ac4807b039423686b30cee329c25e801f01c201447c983f913d6304419c80e91596262c96389ef044e00f41c785870ca21ac2074d32105125442072c0e100a2038e00f80b101562da46748acb176647b44e38bc31461038669b801f01c2329c29b80dc81c3038402883f9003e27ac07280e314f6039e124810081cb181c52240e38c0e25ec0fa802b1fd103860288d3714fa007c54180dd08da329c3198a4713d64ed44be40d3810201a428040518982014408d8e1b0d3e034c00980dd816202ac54140d3802602c405582c7159503460499230819f1124218404f889e013a05dc453009d02de22c804e8163182c02740ab8c22013a052c429009d024e28f804e81231494027408d8a8e122a019c5650065020e2b4803280e7062c019406f830a00ca036c571006501a62b78032809b15b40194043803e05da01ec63b02dd00ee2d886a100dd00d631d8039071e1af43b4872f1fc2378c1e992210cca0c7c11f92fd1a2201a40b8829700f607ac0cc819d034a47140f780d1011a190c322847d06c5008e0ec81f5034d001e02680350122001c00f8ffd0046013401e80050c7e00d4073865712a600ec7ee8f9d02ae3e4433a85030982013c85d807301262b2c0218a828077039c01d4035809a3ff400289530cae039c01a803b88e6058c85d8eda806b001401a803d027a3e740ab8f911fba19d4281863f00463ff400f803b142e02c4502403b8086089453440359ffa039c7ce814b009a00144a98035007610a402784c100da4d1c65580830bc237dc2868ea481073c942868e0a80db23142f08e150a1a3d3a01dc0e7003e3e447fe804d03fa00f400289531f3a052c0ab8fdd0cea140c01a865700da00ec00d80a5195634bc1418ea280773c7c1478f42806b007c7c88ffd009a07f44a98f9d02ae3f7433a850300da052c32b80231e82020c01d85e1006a231201dc42b085a018c0558eed1c263b046f58daf05c2075413080f10076034c1b140ab8a1a00d470a40838cea140c343863f010602ac79f8de709d60d9437440ab806a029669882831d69020e7978ead05063b82036c4c1009e10a45c7860b02be3cba01ac5f1227d00160268ffd000a00d4041806c812b451c3068b7c8107008c7ee84c1097a00f402681fd1ffa020c33b858716fa1ac2041c6c70c1a3bd4814913f0d6101b60738ffd009a001401a8f9d02ae3e447ee86750a0600f40fe8023003e013c03b90bb1ab2057400b82750c1634e404180ab012a01b40b980a4815709d4027860b010634e47ee86750a06007c0558615014b013c30580a5016e08f40cb839d1f3e373205bc0b702660ff41a840ab9fba013c343806d244e196c3159048814b03e405b813c812b2e14264403583fa039c239816300ee0ebc01a404da1b6058c954400583fa00f40118ffd1f22007c0738091009a13047a0804f00ee42ec2a08017008e3524039800500da024c565839d1505024e02786110dc2091c73c40059fba19dc00f92270c1a51bc1c080051af6184428d8b2a80e7) (q (ReplayFast.packedGroup 6 0xdcc000801f0002081ca7a80170032003c01092db06ce004400e80b101ba00fc4e38b2b079e2da2008c001040e003c122931705961e7c008938b25b62772008c00f0021008600094f5002e003c010802304aa47841c98045062e34045788c271da9008e000824929ea008400784171cdd008600094f502a100761b382551ced0066000820706ce05ca00bd2a90001003e67480008017000400f80e301b9002677c8d07009e3c02003c001002e3f7433a800700161b2400f8a15001215cc33b8577182212f426280b3003204d400740198002329c09c401780023f7433a80070012002c00f85770ae6329c87982591dd6003a003c001000e00047ee869f0d3a1b1477a80690aee15cc0008fdd0d3e329c00f8255020617a43898e82802b001c0004013a1b60002007c00b1822000436486c505b234dc00f800b09fa15cc0078d2b1112059ca48813a801f002c20484bd0d921b1416c80090e2a2a7c00584fd0f1e0a8c197802e801713fc430850325ee002400080030e9e01a436486c5194e002c86d85e901663d5c0458b070e2d00367ce80008013000400c800921b61044281804721c900260068503008e0022006c0011ed615dc2b9801509fa012c01e94911fba1a7c62a40098002006402a90db0255000e00f800180a2000c00481a7027a000431b801303be03cc0068118801300040098009001e00340f88033010201a440587d90f4a1f4c00b801d004207741fc808f031212640848477013a461200ec6bd0e5e00cc08c803500e204b41fc818f2775005e0ac81d901a206aa006c03300d202040068001126a047c2da85b327e60092007c009006601a4040800d00860002006c08500dd00260f8800900ca523403d4009800220847b780091cc207a401d84cb01f5002626a80fa8003005c028800d017a000410680488003008c00680bd0052007426a85ad10421edc34980010a2a03d43e18f5d00120e841ce805f0d7a1da4126941701be0cc402083e10646003c0944029803a014400680bd0d7a1d6c0ac8071258100260288008804702f40288033010200a4a3480290982000c011800d006602040349280803b000c00e80170006069c006863300a601d40354053800605a40d3800303be18cc09e8fe903de07ac0f995150d264124177808f104e1e9c24c84a3015a1dd4173879d258e0fec794875b1ada120426a805306420e92031c0932445000600b800080a718d4077807a80030004028c003003900060fc800d00020924024c00301be01d4011c1ab00463fa2000c00903f200340198001025a202c40288210eae3f543e1824d00a60cc40248f5d25360c94191849101120a7c6014049849a0402000c1f9011e202c3d28499001a000c0fc92c700ea1f643e988211ede1af4397878310161d5c3f183fb02a2023c00484a10092066c0e9859103be079c1cf83c106164c1400081128093000c03181cf134e4b9c12381df019e31f47b181f3207e0b72004c00903f2000c0249403027901260fc93c2801307e4a0181588007028c0048003002601ec1068013001a01d497c4035823201c4962402180a20772004c033001201240108073041a095403b838d00f601f404180350bd201a404080cd00fe19dc33d81050e05020e62f805a80ff22c41c68035014e161a03ed4290906183c1644077809200cc00486a1115901ce0108029801a02ac0a8810e8043012431c8033001253dca2780210b6205b4014825280a701a404087f68093028c0298033009249bc03980430c7200a43ff404980a600cc08f8639028e110c039810900260194024807d00ee056203ec0a500fa024c1b681b9035501f603b81ab0b1a1f4c3ea90010f764cbc19940778c6e34f2024c03300a6047c009863912a2051c221806500ee012403e80a51ce101de0198053023e004c31c80730042426c0a3844302b601dc0348d0880ef17a4032895100ee36b46c48265043501de03880cb014a0ba2039c07324de020a039c053006618e4039807f0026103c20a8d2d1b2e16d406d835b00ee49ac5508dce8107014c019863900e601fc20780211d72251c014c38d021a00a4034407f806618e47838013031201ec04685e908fe3d2a039c065006618e409880b080b70204072405380660024032800d03f2014c0198009018d014e3038064804b00bc0398024806b03147f7403380a603ac01a805b01060db401a80a303fe01fc01992a5022a06ca03fc053006a028c0d5807f0321020e01a80a300b6085c1b6820f00ff07fca79405b80a6016c1228035014606ac0ff821f1059016e02d8035014607fc40287d91016378c7ea88330fea085ca109487071a083c18f91b100f61a8408b405b81d6014e00980e1006a000c006807b25f2130402d404d899a1a4c36c4035809a00740298083006a07fc043809900ba01fc0854099a89202640ee4083806a07fc009800d00f616a40a6405381f200d40ff801d027a133402980131152077a029c1a703fe003412680de806b00d4029801d034d014e0268035054e03e40ff817f104e1ecc09e919d03be004c1068de2806b00d4026c0f10722013201ac3f9003a014c0508083015207fc01a40a9842e008c96b8158806b00d404c40a18142014a041c1dd035607fc4698cb1001a08fca734053803a06b4085808300ba004c029800c810707fc03fc7d90ef6) (ReplayFast.packedGroup 6 0x7400c801b0582000409180168003007400c82c10bb6007c04d897b06420004498401f803a006c16086910002007c002800d14ba29ec36686e910661f1489a848f00da29a200cc00500320b0401090010fb2525c00e8003005500860008003058220cc9f0801d260a29a200dc00500420b040018043004e25a4028802d0162006c00e89dc805b04440018051142e4e445148845010e2772013c2c10042000c122801d005a47b4013402d803a0914160800300a600ec00080c3005316bc037402797d625ea010c003004e008400082c1003a3e7c4ee830903520e441cc927d06620c7c1c182971ef5008e0018022804f000c160802100470074029402180020b0419082651262000c1b08050803f0c841ce803880370004132839d27c22e0c41a86650fd9002e31986e8800f009c01d4005803e0014260800500060234024802110c2001c8799152800f0014003808d012e021403d80490042218400d8de90016008c4a9883080170014001808500f6003a003c003011a025c024802110c2006c6f4808500f6195c0078022800b0084002802f012e028a002c02d00063ac4005800700f20012005c02f0051001600e802f0016001412a8032800f00bc003402d80ea001c010850100fa01ec03c8109011253e403340218cea00bc03e400f801e18fc0108077002600940418517005e00c4016803b00ca027c2668fc30f661eb433485a923660172018c021004a004c01780770106003c31f802d00be00ec032816500d900b61ce807706420cec315865b060e0eec3be876f1f8e097c7c54021801e00040108b750002016c317833a8043003c3198d4a802b02ac19d89ad00d5003e000800f00232a0c542802514f6004c0178a6914ba18bc947400f80020024124800f01ba316a007c03f0c66130453e928f0202297c1fc806080130094009802f00ee020c12480ab0022503c04f8a7f14da09041a94001803a002432080010006181c54240018006002432086470c92176c31f8031008a00840008b07097a01fa000c00f01420114260800114c229b453f85191a35003e0508045002a001c00780370e0100860418675008a18fc01680070a0200840568097006a00dc7408e7b1c5e37cc66780d50a1a0d7a01bc00304aa18ec02b814e806b0114003800300f23e7a016c63f0006176c0168037006a09245424037808a000c5838c0d008100b60228275005a00dc020c001011500c62ed8f3b00060024018802f000e01f403c867504aa3e7c2808097006500c631f85db009e000c00480590082105c018404f81520252018c63f0bb63cec000800300d200c4027809f016e050c05c923480b318fc2ed8f3b000601641c8841700d2013c0008031050202dc06080ed246a16748ca86b0809f18fc0278001006101a679785e71d5d018603a8081000e284a01ace590bce39ea004c265012601841908009006a019401d809f0b4e04945ab403580c200240aa85a706421a442ed803b014a17b43f587f1100e1b9c26584d5068601a4285809d005e3cfa004c0610b4e0c8434885db0c7e02bc01d803513f6201c3ee876d0fd60d0c2f6850d0dfa0194040867500ea001c76084ff00120fe432d862b0b8900d601d84d5099a019403a80d3006a02b40598f3f0a16383a059c50f0a12384a057c60700c31904057932101661a4432380bb017a3f54a1f824b00c2178c13380b5238e0c843fd9289120a073407b8232817b20d473040b5873a02d205dc39d06423f1c05ac76d0ede40043be943f07760ac43ec40b38642190431f80af073a41bc3b7877d07760c1c0018601146502be001806e81270c841ce82988043024c00380210a0100260908008815b050400440a99da2002204bc1570011024e0a98008811f00240b0801280db14643044017858e25ea00ac009005e001c23284d280130074004400d80da023a004c017001a011404b8015000625440548255160e36fc006800301260c642219195001102a604b801512a2373a053c03b01fa00fa051c0070a01028613a8277005a04da04ecfa7221a060a04cc16500c9003e25a8007088e160c26f84fe800b003c0814001800a000204bd1e30001024e04b8000811f47a4000408d91ce0002044c0ff0001021e1f98000810b386c00040839fda0002040c6b3000101fe406800080fb3f74000407b8d3e000203bc69d000101d629b800080e7003c4c44071801e2b12037c00f159901ae0078ad080cb003c07c4063801e262a02fc00f158501760078ac680b7003c5654055801e291a029c00f1489014600789ee8097003c4f640498a660002023cc85000101162a18000808700644d14041803225d201ec00f0a3204f201dc00f027900d60008069010213fc20490db05ca12bc02d40339d02333c05d8e7a805f14ec0004029800e405c0c340239e8e3d4405d8d32804343ac000401f9a8e000200cc019003a008c007805d01f207d400f80d100c61f443ed862b1ede1e0c982863f001e03e40fa8da10781007e02e800f000203e45d9801f14ba3fb434e8020804b101400040238046003c16380f88047000400e801f080a2974010c2c114bd00767fe80008033006406480008033003c00c805d01f200740fd8a56803b4a8c0004019801e000407c81f50032295c34f8b151fda18b4055895a80334afc4aa877a80232f8c530400f8002))) (q (ReplayFast.packedGroup 3 0x3600680070c66000400e8025002a0152006c005000e019404f8001002e01c4009851700ba006400d80732526003200dc005289a019200cc00500ba0004038808f00ca012c126937126e608ec084819500e5005e003800500ca027c036803a800f000402d8005003a01dc0328083001e009404c800700bd000600e80050582006c00080170006019400c8123007a017a00cc01b002e0004160800300a609942ed8019008a0e5c31d800d09820ab42f48ebe80330014032800d0246017c04c809129d5005e0018005002e000403282c100c60444a4b875f000a0c8403285db014e00a4026401780020b0401140018006) (q (ReplayFast.packedGroup 2 0x14001800c800b000c16380068003000c000801d001a0c84003800f002500060008007058e00740044001800e0004008801d058e0012008c01d000e003c008800d0642004ea228fe304f624c2008c09f01cd00160028a5e801b00040084007800a003400384c100ca100c01d8047000a0194000806d00e1) (ReplayFast.packedGroup 0 0x300020074002800f01061a1c0054005803a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37465 : (runProg 6 (evenMask 217) (s37465,get4 s37465 0) p37465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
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
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h46 h47 h63 h64 h76 h84 h90 h93 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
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
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37465 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z787,(R Z5254 u117 117),Z787,Z787⟩,⟨Z1726,Z6294,Z1726,Z1726⟩,⟨Z2665,(R Z7245 u47 47),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4232,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z976 20),Z5492,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1897,Z6718,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7562 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4582,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),Z5693,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,(R Z6840 u28 28),Z2185,Z2185⟩,⟨Z3385,(R (R Z7751 u28 28) u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u93 Z631 93),Z4964,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1487 93),Z5962,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2449 u107 107),Z6960,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z5286,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u102 102),Z6386,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2740 u61 61),(R Z7322 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4340,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u93 Z1051 93),Z5609,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1990 7),(R Z6746 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z7596 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,Z4627,Z484,Z484⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5766,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2248,(R Z6866 u47 47),Z2248,Z2248⟩,⟨Z3446,Z7781,Z3446,Z3446⟩⟩,⟨⟨Z679,Z5014,Z679,Z679⟩,⟨(R u63 Z1563 63),Z6034,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u104 Z2498 104),Z7009,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3967,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 (R u20 Z866 20) 26),Z5435,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1814,Z6518,Z1814,Z1814⟩,⟨(R u63 Z2836 63),Z7462,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4447,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,Z5630,Z1103,Z1103⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6793,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u126 Z3205 126),(R Z7628 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4676,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1364 u28 28),(R Z5796 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2287 76),Z6890,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3509,Z7829,Z3509,Z3509⟩⟩,⟨⟨Z701,Z5036,Z701,Z701⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6106,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2576,Z7068,Z2576,Z2576⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4103,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z921 20),(R Z5469 u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u104 Z1845 104),Z6638,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2941 57),(R Z7509 u47 47),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4491,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1137 7),(R Z5668 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z6815 u47 47),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3328,Z7705,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z591 76),Z4922,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1388,Z5826,Z1388,Z1388⟩,⟨Z2339,Z6928,Z2339,Z2339⟩,Z3564⟩,⟨⟨(R u71 Z745 71),(R Z5218 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z6178,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R Z7150 u116 116),Z2623,Z2623⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z794,Z5270,Z794,Z794⟩,⟨Z1740,Z6318,Z1740,Z1740⟩,⟨(R u20 Z2675 20),(R Z7262 u47 47),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4236,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z983 20),(R Z5499 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6724,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7581,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z440,(R Z4594 u107 107),Z440,Z440⟩,⟨(R u20 Z1193 20),Z5700,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2191,(R (R Z6846 u28 28) u116 116),Z2191,Z2191⟩,⟨Z3412,(R (R Z7757 u28 28) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u93 Z641 93),Z4984,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5978,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6968 u47 47),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z827 1),Z5292,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1773,(R Z6410 u28 28),Z1773,Z1773⟩,⟨(R Z2745 u61 61),(R (R Z7360 u28 28) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z310 7),Z4350,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1077,(R Z5613 u117 117),Z1077,Z1077⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6761 u47 47),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7603 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4643,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),Z5772,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R Z6871 u47 47),Z2256,Z2256⟩,⟨Z3454,(R Z7796 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z684,Z5019,Z684,Z684⟩,⟨(R u93 Z1581 93),Z6050,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2512 57),(R Z7025 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 (R u20 Z879 20) 26),Z5444,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1818,(R Z6542 u28 28),Z1818,Z1818⟩,⟨(R u63 Z2843 63),(R (R Z7486 u47 47) u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4461,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z5636,Z1114,Z1114⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6800,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u126 Z3209 126),Z7639,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4687,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1372,(R Z5802 u107 107),Z1372,Z1372⟩,⟨Z2313,Z6894,Z2313,Z2313⟩,⟨Z3519,(R Z7837 u47 47),Z3519,Z3519⟩⟩,⟨⟨Z705,(R Z5043 u117 117),Z705,Z705⟩,⟨Z1637,Z6122,Z1637,Z1637⟩,⟨(R Z2584 u58 58),Z7078,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4115,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z5475 u107 107),Z943,Z943⟩,⟨(R u104 Z1851 104),Z6658,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7516,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4499 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R Z5674 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z6823,Z2136,Z2136⟩,⟨Z3341,Z7719,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z595 76),Z4931,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1392,Z5838,Z1392,Z1392⟩,⟨(R Z2346 u125 125),Z6933,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3570⟩,⟨⟨(R u71 Z751 71),(R Z5238 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z6218,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R Z7167 u47 47),Z2634,Z2634⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z798,Z5275,Z798,Z798⟩,⟨Z1753,(R Z6338 u47 47),Z1753,Z1753⟩,⟨(R u20 Z2682 20),(R Z7287 u47 47),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z268,Z4247,Z268,Z268⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5589 u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u38 Z1931 38),Z6732,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7586 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4602 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u120 Z1212 120),(R Z5755 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2210 u47 47),(R Z6854 u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3424,(R (R Z7767 u28 28) u47 47),Z3424,Z3424⟩⟩,⟨⟨Z653,Z4989,Z653,Z653⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5998,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R Z6980 u116 116),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,Z3647⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u65 Z847 65),Z5298,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z6434,Z1788,Z1788⟩,⟨(R u62 Z2781 62),Z7412,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4364,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1089,(R Z5619 u107 107),Z1089,Z1089⟩,⟨(R u71 Z2018 71),Z6779,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3107,Z7612,Z3107,Z3107⟩⟩,⟨⟨Z519,Z4654,Z519,Z519⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5779 u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2279,(R (R Z6881 u47 47) u116 116),Z2279,Z2279⟩,⟨Z3469,(R Z7812 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z690,(R Z5024 u107 107),Z690,Z690⟩,⟨(R u93 Z1590 93),Z6070,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2535 121),(R (R Z7034 u47 47) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,Z5449,Z909,Z909⟩,⟨Z1826,(R Z6566 u28 28),Z1826,Z1826⟩,⟨(R (R Z2877 u117 117) u127 127),Z7494,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4473,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1124,(R Z5643 u117 117),Z1124,Z1124⟩,⟨(R u57 Z2091 57),Z6806,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7675 u47 47),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4696 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1376,(R Z5809 u107 107),Z1376,Z1376⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6899 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3527,(R Z7851 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z716 7),(R Z5052 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1644,Z6138,Z1644,Z1644⟩,⟨(R Z2607 u116 116),(R Z7097 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4203,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z964 u84 84),Z5481,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1859,(R Z6690 u47 47),Z1859,Z1859⟩,⟨(R u121 Z2953 121),(R Z7524 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4555 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5681,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2160 u58 58),Z6830,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3355,(R Z7734 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z599,Z4953,Z599,Z599⟩,⟨(R u76 Z1430 76),Z5845,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2384 126),Z6946,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3579⟩,⟨⟨Z768,Z5242,Z768,Z768⟩,⟨(R u65 Z1701 65),Z6238,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z7202,Z2652,Z2652⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z803 76),(R Z5280 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1760 u102 102),(R Z6362 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2731,Z7294,Z2731,Z2731⟩⟩,⟨⟨(R Z295 u102 102),Z4330,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1044 u29 29),Z5593,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z6738 u28 28),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u57 Z3033 57),(R Z7591 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4614 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u120 Z1224 120),Z5761,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2243,(R Z6860 u47 47),Z2243,Z2243⟩,⟨Z3430,(R Z7774 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4997,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,(R Z6018 u47 47),Z1553,Z1553⟩,⟨Z2487,(R Z6990 u116 116),Z2487,Z2487⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z5305,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z6470,Z1794,Z1794⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7421 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4435 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1098 u30 30),Z5625,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2023 71),Z6784,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3121 u116 116),Z7619,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z531,Z4666,Z531,Z531⟩,⟨Z1341,(R Z5790 u107 107),Z1341,Z1341⟩,⟨(R u76 Z2283 76),Z6886,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3500,(R Z7821 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z695,Z5030,Z695,Z695⟩,⟨Z1614,(R Z6090 u47 47),Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z7055,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3718⟩⟩,⟨⟨⟨Z87,Z4091,Z87,Z87⟩,⟨(R (R Z914 u84 84) u90 90),Z5465,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1833,Z6614,Z1833,Z1833⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z7499 u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4483,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1128,Z5664,Z1128,Z1128⟩,⟨(R u57 Z2099 57),Z6810,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3323,(R (R Z7694 u28 28) u47 47),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z587 76),(R Z4713 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1381,(R Z5819 u117 117),Z1381,Z1381⟩,⟨Z2326,Z6920,Z2326,Z2326⟩,Z3533⟩,⟨⟨(R u71 Z736 71),Z5214,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1656 u128 128),(R Z6158 u47 47),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2612 u116 116),(R Z7126 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨Z194,(R Z4219 u107 107),Z194,Z194⟩,⟨Z969,Z5486,Z969,Z969⟩,⟨(R u38 Z1873 38),(R Z6710 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u121 Z2961 121),(R Z7544 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4567,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z5687,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,Z6835,Z2173,Z2173⟩,⟨Z3375,(R (R Z7745 u28 28) u47 47),Z3375,Z3375⟩⟩,⟨⟨(R Z625 u29 29),Z4958,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1479 93),(R Z5858 u117 117),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R Z2396 u102 102),Z6953,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3613⟩,⟨⟨(R Z779 u12 12),(R Z5249 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1712,Z6262,Z1712,Z1712⟩,⟨(R Z2661 u116 116),Z7220,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z788,Z5256,Z788,Z788⟩,⟨(R u38 Z1729 38),Z6298,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2668,(R Z7253 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4233,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z977 20),Z5494,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1908,Z6720,Z1908,Z1908⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7564 u47 47) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4583,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R Z5694 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,(R Z6841 u28 28),Z2186,Z2186⟩,⟨Z3386,(R (R Z7752 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z632,Z4979,Z632,Z632⟩,⟨(R (R u93 Z1495 93) u125 125),Z5966,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6961 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),Z5287,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z6390 u47 47),Z1765,Z1765⟩,⟨(R Z2741 u61 61),Z7337,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4342,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1054 93),Z5610,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1993 7),Z6750,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7598,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z491 u90 90),Z4631,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5768,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2250,(R Z6867 u116 116),Z2250,Z2250⟩,⟨Z3447,(R Z7791 u47 47),Z3447,Z3447⟩⟩,⟨⟨Z680,Z5015,Z680,Z680⟩,⟨(R u63 Z1571 63),Z6038,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2503 u128 128),Z7010,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z873 26),Z5436,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1815 u107 107),(R Z6522 u47 47),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2839 63),(R Z7471 u47 47),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4448,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,Z5632,Z1105,Z1105⟩,⟨(R u104 Z2074 104),Z6795,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3206 126),(R (R Z7630 u47 47) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4679 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1365 u28 28),(R Z5797 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2288 76),(R Z6891 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3512,(R (R Z7830 u47 47) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z702,(R Z5038 u117 117),Z702,Z702⟩,⟨Z1633,Z6110,Z1633,Z1633⟩,⟨Z2579,Z7069,Z2579,Z2579⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4104,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z924 20),Z5471,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1846,(R Z6642 u47 47),Z1846,Z1846⟩,⟨(R u57 Z2945 57),(R Z7510 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4494,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z5670,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z6816 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,Z7714,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z592 76),Z4925,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1389,(R Z5828 u117 117),Z1389,Z1389⟩,⟨(R Z2342 u125 125),(R Z6930 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3566⟩,⟨⟨(R u71 Z746 71),Z5220,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z6182,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,Z7154,Z2626,Z2626⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z795 76),Z5271,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1741,Z6322,Z1741,Z1741⟩,⟨(R u20 Z2676 20),(R Z7263 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z247,(R Z4237 u117 117),Z247,Z247⟩,⟨(R u20 Z986 20),Z5501,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6728 u47 47),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z3020 57),Z7582,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4595 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1196,(R Z5703 u117 117),Z1196,Z1196⟩,⟨Z2193,Z6848,Z2193,Z2193⟩,⟨Z3413,(R (R Z7763 u28 28) u47 47),Z3413,Z3413⟩⟩,⟨⟨(R u93 Z644 93),Z4985,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5982,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2454,(R Z6969 u116 116),Z2454,Z2454⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z5293,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,Z6418,Z1779,Z1779⟩,⟨Z2772,(R Z7380 u47 47),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z315 7),Z4352,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z5615,Z1079,Z1079⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6762 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7604,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4644,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),Z5774,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,(R Z6872 u116 116),Z2259,Z2259⟩,⟨Z3455,Z7799,Z3455,Z3455⟩⟩,⟨⟨Z685,(R Z5021 u107 107),Z685,Z685⟩,⟨(R u93 Z1582 93),Z6054,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2515 57),Z7026,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z881 26),(R Z5445 u107 107),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1820,(R Z6554 u28 28),Z1820,Z1820⟩,⟨(R Z2848 u56 56),(R Z7488 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4462,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1118,Z5638,Z1118,Z1118⟩,⟨Z2083,Z6802,Z2083,Z2083⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7641 u116 116),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z580 76),Z4688,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1373,(R (R Z5803 u107 107) u117 117),Z1373,Z1373⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6895,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3521,(R (R Z7840 u47 47) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),Z5045,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,Z6126,Z1638,Z1638⟩,⟨(R Z2585 u58 58),(R Z7079 u47 47),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,(R Z5476 u107 107),Z954,Z954⟩,⟨Z1853,(R Z6662 u47 47),Z1853,Z1853⟩,⟨(R u121 Z2949 121),Z7518,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4506,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1146 7),(R Z5675 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,(R Z6826 u47 47),Z2151,Z2151⟩,⟨Z3351,(R Z7727 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z596 76),Z4932,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1393,(R Z5839 u117 117),Z1393,Z1393⟩,⟨(R Z2347 u125 125),Z6938,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3572⟩,⟨⟨Z754,Z5239,Z754,Z754⟩,⟨(R u65 Z1695 65),(R Z6222 u47 47),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,(R Z7168 u116 116),Z2635,Z2635⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,(R Z5277 u107 107),Z800,Z800⟩,⟨Z1754,(R Z6342 u116 116),Z1754,Z1754⟩,⟨(R u20 Z2686 20),(R Z7288 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z287,Z4248,Z287,Z287⟩,⟨(R (R u20 Z994 20) u28 28),Z5590,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u38 Z1943 38),Z6733,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7588 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4603 u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u120 Z1217 120),(R Z5756 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2212 u47 47),Z6856,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3425,(R (R Z7768 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z654,Z4992,Z654,Z654⟩,⟨(R u126 Z1541 126),Z6002,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6985,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R Z5299 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z6442 u116 116),Z1789,Z1789⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7413 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4422,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1092,(R Z5620 u107 107),Z1092,Z1092⟩,⟨(R u71 Z2019 71),Z6780,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7614,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),Z4655,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5781,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2280,(R Z6883 u116 116),Z2280,Z2280⟩,⟨Z3470,(R Z7813 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z691,(R (R Z5025 u107 107) u117 117),Z691,Z691⟩,⟨(R u93 Z1591 93),Z6074,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2541 121),(R Z7036 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5450 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1827,Z6586,Z1827,Z1827⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7495,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4474,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1125,Z5645,Z1125,Z1125⟩,⟨(R u57 Z2093 57),Z6807,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7676 u116 116),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4702,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1377,(R (R Z5812 u107 107) u117 117),Z1377,Z1377⟩,⟨(R (R Z2321 u47 47) u61 61),Z6900,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3528,(R (R Z7852 u47 47) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),Z5210,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z6142,Z1649,Z1649⟩,⟨(R Z2608 u116 116),Z7100,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4206,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z966 u84 84),Z5482,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1862 104),(R Z6694 u116 116),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2955 121),(R Z7527 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4559,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),Z5682,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6831,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3359,(R (R Z7738 u28 28) u47 47),Z3359,Z3359⟩⟩,⟨⟨(R Z620 u29 29),Z4954,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u76 Z1439 76),(R Z5848 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2386 126),Z6947,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3609⟩,⟨⟨Z773,(R Z5243 u117 117),Z773,Z773⟩,⟨(R u65 Z1703 65),Z6242,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,(R Z7213 u116 116),Z2657,Z2657⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z804,(R (R Z5281 u107 107) u117 117),Z804,Z804⟩,⟨(R Z1761 u102 102),Z6370,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2732,Z7299,Z2732,Z2732⟩⟩,⟨⟨(R Z296 u102 102),Z4331,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1046,(R Z5594 u117 117),Z1046,Z1046⟩,⟨(R (R u38 Z1949 38) u46 46),Z6741,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u57 Z3034 57),(R Z7593 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z473,(R Z4615 u107 107),Z473,Z473⟩,⟨(R u120 Z1228 120),Z5762,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2244,(R Z6861 u116 116),Z2244,Z2244⟩,⟨Z3441,Z7778,Z3441,Z3441⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4998 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1558,(R Z6022 u116 116),Z1558,Z1558⟩,⟨(R u104 Z2489 104),(R Z6997 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R Z5308 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,Z6478,Z1797,Z1797⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7442 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4439,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1100 u30 30),Z5626,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u104 Z2061 104),Z6785,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7621 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),Z4667,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1355,(R Z5791 u107 107),Z1355,Z1355⟩,⟨(R u76 Z2284 76),Z6887,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3501,Z7822,Z3501,Z3501⟩⟩,⟨⟨Z696,Z5031,Z696,Z696⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6094 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z7060,Z2560,Z2560⟩,Z3719⟩⟩,⟨⟨⟨Z88,Z4095,Z88,Z88⟩,⟨(R Z915 u90 90),Z5466,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1834,(R Z6618 u47 47),Z1834,Z1834⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7500,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4486,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,Z5665,Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z6811,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3324,(R (R Z7695 u28 28) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z588 76),(R Z4714 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1384,Z5821,Z1384,Z1384⟩,⟨Z2330,Z6924,Z2330,Z2330⟩,Z3534⟩,⟨⟨(R u71 Z739 71),Z5215,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1658 u128 128),(R Z6162 u116 116),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2613,(R (R Z7134 u28 28) u47 47),Z2613,Z2613⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4223,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z971 20),Z5488,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u38 Z1874 38),Z6713,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u121 Z2962 121),(R Z7550 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4570,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z5688,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R Z6836 u47 47),Z2177,Z2177⟩,⟨Z3378,(R (R Z7746 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z626,Z4960,Z626,Z626⟩,⟨(R u93 Z1481 93),(R Z5864 u117 117),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2429,Z6955,Z2429,Z2429⟩,Z3615⟩,⟨⟨(R Z780 u12 12),Z5251,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u38 Z1718 38),Z6270,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2662 u116 116),(R Z7224 u47 47),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z790 76),(R Z5268 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1732,(R Z6310 u28 28),Z1732,Z1732⟩,⟨Z2669,(R (R Z7254 u28 28) u47 47),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4234,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z980 20),(R Z5495 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1919 u102 102),Z6722,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4584,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1177,Z5696,Z1177,Z1177⟩,⟨Z2187,(R Z6844 u28 28),Z2187,Z2187⟩,⟨Z3388,(R Z7753 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u93 Z635 93),(R Z4982 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5970,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2451 u127 127),Z6964,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z5288 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,(R Z6394 u116 116),Z1770,Z1770⟩,⟨(R Z2743 u61 61),(R Z7358 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4343,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1072 u117 117),Z5611,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),Z6757,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z7601,Z3071,Z3071⟩⟩,⟨⟨Z493,(R Z4635 u117 117),Z493,Z493⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5769,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2253,Z6868,Z2253,Z2253⟩,⟨Z3451,(R Z7792 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z682,Z5016,Z682,Z682⟩,⟨(R Z1574 u29 29),Z6042,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2507,(R Z7020 u116 116),Z2507,Z2507⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 (R u20 Z875 20) 26),Z5437,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1816 u107 107),(R Z6526 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u63 Z2840 63),(R Z7472 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4450,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,Z5633,Z1108,Z1108⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6796 u28 28),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 Z3207 126),(R Z7631 u47 47),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4680 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1369,(R (R Z5798 u107 107) u117 117),Z1369,Z1369⟩,⟨(R Z2289 u107 107),Z6892,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3515,(R Z7831 u47 47),Z3515,Z3515⟩⟩,⟨⟨Z703,Z5040,Z703,Z703⟩,⟨Z1634,Z6114,Z1634,Z1634⟩,⟨(R Z2581 u58 58),Z7074,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4107 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z926 20),(R Z5473 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1848,(R Z6646 u116 116),Z1848,Z1848⟩,⟨(R u57 Z2946 57),(R Z7512 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4495,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R Z5672 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6817,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,(R Z7715 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z593 76),Z4927,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1390,Z5830,Z1390,Z1390⟩,⟨(R Z2344 u125 125),Z6931,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3568⟩,⟨⟨(R u71 Z748 71),Z5235,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z6194 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,(R Z7155 u47 47),Z2629,Z2629⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z796 76),Z5272,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1746,Z6326,Z1746,Z1746⟩,⟨Z2680,(R Z7275 u47 47),Z2680,Z2680⟩⟩,⟨⟨(R u38 Z265 38),(R Z4239 u117 117),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u20 Z989 20),(R Z5504 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1923 u117 117),(R Z6729 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3021 57),Z7584,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4596 u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1206 u56 56),(R Z5753 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2198,Z6850,Z2198,Z2198⟩,⟨Z3415,(R (R Z7764 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z647,Z4986,Z647,Z647⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5990 u28 28),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),Z6976,(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z5294 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z6422,Z1782,Z1782⟩,⟨(R u62 Z2777 62),Z7398,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4356 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z5617 u107 107),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6764,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7605,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4650,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5775 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2264 u12 12),(R Z6878 u47 47),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3456,(R Z7800 u47 47),Z3456,Z3456⟩⟩,⟨⟨Z687,(R Z5022 u107 107),Z687,Z687⟩,⟨Z1584,(R Z6062 u28 28),Z1584,Z1584⟩,⟨(R u57 Z2516 57),(R Z7031 u47 47),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4075,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z882 26),Z5447,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1821,(R (R Z6558 u28 28) u47 47),Z1821,Z1821⟩,⟨(R u120 Z2857 120),Z7490,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z334,Z4463,Z334,Z334⟩,⟨Z1119,(R Z5639 u117 117),Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R Z6803 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7649 u28 28) u47 47),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4694 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1374,(R Z5805 u107 107),Z1374,Z1374⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6897,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3522,(R Z7842 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R Z5047 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R Z6130 u28 28),Z1640,Z1640⟩,⟨(R Z2586 u58 58),(R Z7093 u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3741⟩⟩,⟨⟨⟨Z141,Z4194,Z141,Z141⟩,⟨Z958,(R (R Z5477 u107 107) u117 117),Z958,Z958⟩,⟨(R u104 Z1855 104),(R Z6666 u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2951 121),(R Z7520 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4508,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1148 7),(R (R Z5676 u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6827 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3352,(R Z7728 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z597 76),(R Z4933 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1426 76),Z5841,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2377 126),Z6939,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3574⟩,⟨⟨Z758,Z5240,Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z6226 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,(R (R Z7170 u47 47) u116 116),Z2637,Z2637⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z801 76),(R Z5278 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1758,Z6350,Z1758,Z1758⟩,⟨(R Z2687 u56 56),(R (R Z7290 u47 47) u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z290,Z4319,Z290,Z290⟩,⟨(R (R u20 Z996 20) u28 28),Z5591,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6735,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7589 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4607 u107 107) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1222,(R (R Z5757 u107 107) u117 117),Z1222,Z1222⟩,⟨(R Z2215 u47 47),Z6857,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3427,Z7769,Z3427,Z3427⟩⟩,⟨⟨Z657,(R Z4993 u107 107),Z657,Z657⟩,⟨(R u126 Z1542 126),Z6006,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u104 Z2482 104),Z6986,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z5301,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z6446,Z1790,Z1790⟩,⟨(R u62 Z2790 62),Z7416,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4431,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1095,(R (R Z5621 u107 107) u117 117),Z1095,Z1095⟩,⟨(R u71 Z2021 71),Z6781,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7615 u47 47),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4658 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5784 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u76 Z2281 76),Z6884,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3471,(R (R Z7815 u47 47) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z692,(R Z5027 u107 107),Z692,Z692⟩,⟨(R Z1604 u127 127),Z6078,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2542 121),(R Z7050 u47 47),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4086 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5452,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1828,(R Z6594 u116 116),Z1828,Z1828⟩,⟨(R u120 Z2908 120),Z7497,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4478 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1126,(R Z5648 u117 117),Z1126,Z1126⟩,⟨(R u57 Z2095 57),(R Z6808 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R Z7689 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z585 76),Z4703,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1378,Z5817,Z1378,Z1378⟩,⟨Z2322,Z6918,Z2322,Z2322⟩,Z3530⟩,⟨⟨(R u7 Z722 7),Z5212,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u128 128),Z6146,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2610 u116 116),(R Z7104 u47 47),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4215,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z967 u84 84),Z5483,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1868 u116 116),Z6698,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2956 121),(R (R Z7528 u28 28) u47 47),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4562,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R Z5683 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6832,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3372,(R (R Z7739 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z621,Z4956,Z621,Z621⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5853 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6948,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3610⟩,⟨⟨Z774,Z5245,Z774,Z774⟩,⟨(R u65 Z1704 65),Z6246,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z7217 u28 28),Z2658,Z2658⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R Z5283 u107 107),Z808,Z808⟩,⟨Z1762,Z6374,Z1762,Z1762⟩,⟨Z2735,Z7300,Z2735,Z2735⟩⟩,⟨⟨(R Z297 u102 102),(R Z4334 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1047 u29 29),Z5596,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6744,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u121 Z3046 121),(R (R Z7594 u28 28) u47 47),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4616 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1229 u84 84),Z5763,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2245,Z6863,Z2245,Z2245⟩,⟨Z3443,(R Z7779 u47 47),Z3443,Z3443⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5000,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u63 Z1560 63),Z6026,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u104 Z2491 104),(R (R Z6999 u28 28) u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3935,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z859,Z5431,Z859,Z859⟩,⟨Z1803,(R Z6486 u116 116),Z1803,Z1803⟩,⟨(R u126 Z2816 126),(R Z7445 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4442,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1101 u30 30),Z5627,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6790 u47 47),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),Z7622,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),Z4668,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1358,(R (R Z5792 u107 107) u117 117),Z1358,Z1358⟩,⟨Z2285,Z6888,Z2285,Z2285⟩,⟨Z3503,(R Z7827 u47 47),Z3503,Z3503⟩⟩,⟨⟨Z699,(R Z5032 u117 117),Z699,Z699⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6098,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2572,Z7061,Z2572,Z2572⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4099,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z5467,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1838,(R Z6622 u116 116),Z1838,Z1838⟩,⟨(R u57 Z2939 57),Z7506,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4487,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),Z5666,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z6812,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3325,Z7698,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z589 76),(R Z4715 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1386,Z5823,Z1386,Z1386⟩,⟨Z2334,Z6925,Z2334,Z2334⟩,Z3550⟩,⟨⟨(R u71 Z740 71),Z5216,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z6166,Z1659,Z1659⟩,⟨Z2619,(R (R Z7135 u28 28) u116 116),Z2619,Z2619⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4227,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z973 20),Z5489,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z1877 38),Z6715,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u121 Z2963 121),(R Z7554 u47 47),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4571,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R Z5689 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R Z6837 u116 116),Z2180,Z2180⟩,⟨Z3382,(R Z7748 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u93 Z628 93),Z4961,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1484 93),Z5954,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2431,(R Z6956 u47 47),Z2431,Z2431⟩,Z3616⟩,⟨⟨(R Z783 u12 12),Z5252,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u38 Z1723 38),Z6278,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2663 u116 116),(R Z7225 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z791 76),Z5269,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1736,Z6314,Z1736,Z1736⟩,⟨(R u20 Z2670 20),(R (R Z7255 u28 28) u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4235,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z982 20),Z5497,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6723,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3018,(R Z7578 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z436,(R Z4591 u107 107),Z436,Z436⟩,⟨Z1182,(R Z5698 u117 117),Z1182,Z1182⟩,⟨Z2188,(R (R Z6845 u28 28) u47 47),Z2188,Z2188⟩,⟨Z3390,(R Z7755 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u93 Z637 93),Z4983,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5974,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6965,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),Z5290,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1771,Z6398,Z1771,Z1771⟩,⟨(R Z2744 u61 61),(R (R Z7359 u28 28) u47 47),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4344,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,Z5612,Z1076,Z1076⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6760,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3079,(R Z7602 u47 47),Z3079,Z3079⟩⟩,⟨⟨Z512,Z4642,Z512,Z512⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5770 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2254,Z6870,Z2254,Z2254⟩,⟨Z3452,(R (R Z7794 u47 47) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z683,(R Z5017 u117 117),Z683,Z683⟩,⟨(R u93 Z1580 93),Z6046,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2509 57),(R Z7024 u47 47),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4063,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z877 20),Z5438,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1817 u107 107),(R Z6538 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2842 63),(R Z7483 u47 47),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4455 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1113,(R Z5634 u117 117),Z1113,Z1113⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6799,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 Z3208 126),Z7637,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4686,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1370,(R Z5800 u107 107),Z1370,Z1370⟩,⟨Z2295,Z6893,Z2295,Z2295⟩,⟨Z3517,(R Z7832 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z704,Z5042,Z704,Z704⟩,⟨Z1635,Z6118,Z1635,Z1635⟩,⟨(R Z2582 u58 58),Z7075,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4114,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,(R Z5474 u107 107),Z932,Z932⟩,⟨(R u104 Z1849 104),Z6650,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2947 57),Z7515,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4498 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1143 7),(R Z5673 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),Z6818,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3339,(R Z7716 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z594 76),(R Z4928 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1391,(R Z5833 u117 117),Z1391,Z1391⟩,⟨(R Z2345 u125 125),Z6932,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3569⟩,⟨⟨(R u71 Z749 71),Z5237,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z6206,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z7156 u116 116),Z2632,Z2632⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z797 76),(R Z5273 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1752,Z6334,Z1752,Z1752⟩,⟨(R u20 Z2681 20),(R Z7276 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4240 u117 117),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R u20 Z991 20) u28 28),Z5588,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R u38 Z1930 38),Z6731,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u57 Z3022 57),(R Z7585 u47 47),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4598 u107 107),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1210,(R Z5754 u107 107),Z1210,Z1210⟩,⟨Z2204,(R Z6853 u47 47),Z2204,Z2204⟩,⟨Z3422,(R (R (R Z7766 u28 28) u47 47) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z652,(R Z4987 u117 117),Z652,Z652⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5994,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6978,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z5296,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6426,Z1787,Z1787⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7409 u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4362,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,(R Z5618 u107 107),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z6776 u47 47),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7610 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4651,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5777,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2266 u12 12),(R Z6879 u116 116),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3458,(R Z7801 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z689,(R Z5023 u107 107),Z689,Z689⟩,⟨Z1585,Z6066,Z1585,Z1585⟩,⟨(R u57 Z2518 57),(R Z7032 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4076,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,Z5448,Z897,Z897⟩,⟨Z1822,(R (R Z6562 u28 28) u116 116),Z1822,Z1822⟩,⟨(R u120 Z2858 120),(R Z7491 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4464,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1123,Z5641,Z1123,Z1123⟩,⟨(R u57 Z2089 57),(R Z6804 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7671 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4695 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1375,(R (R Z5807 u107 107) u117 117),Z1375,Z1375⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6898 u47 47),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3524,(R (R Z7849 u47 47) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),Z5049,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,Z6134,Z1643,Z1643⟩,⟨Z2596,Z7096,Z2596,Z2596⟩,Z3756⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4195,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z961,(R Z5479 u107 107),Z961,Z961⟩,⟨(R u104 Z1857 104),Z6670,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2952 121),(R Z7523 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,(R Z4554 u107 107),Z387,Z387⟩,⟨(R u7 Z1149 7),(R Z5678 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6829 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3353,(R Z7733 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z598 76),Z4935,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1427,(R Z5843 u117 117),Z1427,Z1427⟩,⟨(R u126 Z2380 126),Z6942,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3575⟩,⟨⟨Z762,Z5241,Z762,Z762⟩,⟨(R u65 Z1700 65),Z6234,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,(R Z7199 u47 47),Z2639,Z2639⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z802 76),(R Z5279 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1759 u102 102),Z6354,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2722,Z7293,Z2722,Z2722⟩⟩,⟨⟨Z294,Z4322,Z294,Z294⟩,⟨Z1023,Z5592,Z1023,Z1023⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),Z6737,(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨(R u57 Z3032 57),(R Z7590 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4608 u107 107) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u120 Z1223 120),(R Z5759 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2242,Z6859,Z2242,Z2242⟩,⟨Z3428,Z7772,Z3428,Z3428⟩⟩,⟨⟨Z663,Z4996,Z663,Z663⟩,⟨(R u126 Z1546 126),Z6014,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u104 Z2485 104),Z6988,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z5303 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R Z6454 u28 28),Z1791,Z1791⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7420 u47 47),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4434 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1097 u30 30),(R Z5623 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2022 71),Z6782,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u128 128),(R Z7616 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4659 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5789 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2282,Z6885,Z2282,Z2282⟩,⟨Z3472,(R Z7820 u47 47),Z3472,Z3472⟩⟩,⟨⟨Z693,Z5029,Z693,Z693⟩,⟨Z1606,Z6086,Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z7054,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4087 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z913 u84 84),(R Z5464 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1832,Z6602,Z1832,Z1832⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7498 u47 47),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4480 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1127,(R Z5663 u107 107),Z1127,Z1127⟩,⟨(R u57 Z2097 57),Z6809,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3321,(R Z7693 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z586 76),Z4704,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1379,Z5818,Z1379,Z1379⟩,⟨Z2323,Z6919,Z2323,Z2323⟩,Z3531⟩,⟨⟨(R u71 Z733 71),(R Z5213 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1655 u128 128),Z6154,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2611,(R Z7105 u116 116),Z2611,Z2611⟩,Z3762⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4218 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z968 u84 84),(R Z5484 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,(R (R Z6702 u47 47) u116 116),Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4566,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1165 71),Z5685,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,Z6833,Z2164,Z2164⟩,⟨Z3373,(R Z7744 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z623 u29 29),(R Z4957 u107 107),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u93 Z1476 93),Z5855,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u126 Z2393 126),(R Z6949 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3611⟩,⟨⟨Z778,Z5248,Z778,Z778⟩,⟨Z1706,(R Z6254 u28 28),Z1706,Z1706⟩,⟨(R Z2660 u116 116),Z7218,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,Z5285,Z811,Z811⟩,⟨(R Z1763 u102 102),Z6378,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2738,Z7303,Z2738,Z2738⟩⟩,⟨⟨(R Z298 u102 102),Z4339,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1049 u29 29),(R Z5608 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1977,(R Z6745 u47 47),Z1977,Z1977⟩,⟨(R u121 Z3048 121),(R (R Z7595 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4623,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1235,(R Z5764 u117 117),Z1235,Z1235⟩,⟨Z2247,Z6865,Z2247,Z2247⟩,⟨Z3445,(R Z7780 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5012 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u63 Z1562 63),Z6030,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u104 Z2495 104),Z7002,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3939 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,(R Z5434 u107 107),Z864,Z864⟩,⟨(R Z1813 u107 107),(R Z6494 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2825,(R Z7449 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),Z4443,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1102 u30 30),(R Z5628 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6791 u116 116),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 Z3204 126),(R Z7627 u47 47),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4675,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1363 u28 28),(R Z5794 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2286 76),Z6889,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3505,(R Z7828 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z700,Z5034,Z700,Z700⟩,⟨(R (R Z1630 u30 30) u64 64),Z6102,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2573,Z7064,Z2573,Z2573⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4102,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z5468,Z917,Z917⟩,⟨(R Z1839 u40 40),Z6626,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z2940 57),Z7508,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4490,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),Z5667,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z6814,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z7701,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z590 76),(R Z4716 u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1387,(R Z5824 u117 117),Z1387,Z1387⟩,⟨Z2336,Z6926,Z2336,Z2336⟩,Z3563⟩,⟨⟨(R u71 Z742 71),Z5217,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z6174,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z7146,Z2620,Z2620⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4231,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z974 20),(R Z5490 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u38 Z1879 38),Z6716,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7561 u47 47),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4575 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z5691,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,(R Z6839 u28 28),Z2183,Z2183⟩,⟨Z3384,(R Z7750 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z629,(R Z4962 u117 117),Z629,Z629⟩,⟨(R u93 Z1485 93),Z5958,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6957 u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3617⟩,⟨⟨(R u76 Z785 76),Z5253,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u38 Z1724 38),(R Z6286 u116 116),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2664 u116 116),Z7239,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37465 ok37465)
