import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s41804 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008905281637974068) (lf 8781541983078813581350) (lf 155653)) (node (lf 8338730055520019054755) (lf 981886979388653626) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869299194305118384) (lf 138002265882650) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 65427989127207) (lf 909804095509053452) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 352267) (lf 1026937272601968724) (lf 108864000032838) (lf 352267)) (node (lf 102815948431523) (lf 1026937269984608340) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564237449) (lf 137999850209318) (lf 14564237449) (lf 14564237449)) (node (lf 132507124990128) (lf 6493992585651732906004) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3422724115) (lf 1117024658312331376) (lf 3422724115) (lf 3422724115)) (node (lf 91882494649641645491191824) (lf 9150666049822886068324) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1974497) (lf 1103500669115629636) (lf 1974497) (lf 1974497)) (node (lf 3195139) (lf 8191264178321450680342) (lf 3195139) (lf 3195139))) (node (node (lf 17594132365324) (lf 1080958476085805100) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953526453) (lf 137998641610772) (lf 12953526453) (lf 12953526453)) (node (lf 51683154018330) (lf 6272631650169745866760) (lf 51683154018330) (lf 51683154018330)) (node (lf 3342661) (lf 8781505950983259668512) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138823) (lf 981886982408585274) (lf 972878685991010346) (lf 1138823)) (node (lf 15369347237) (lf 8855473085556978401338) (lf 15369347237) (lf 15369347237)) (node (lf 14161600707) (lf 1130511269347491872) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 7969759128750899150860) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6346382602072256233604) (lf 136347495612423) (lf 8191264200311683235902) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 9150611997831264501844) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 134701583761450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 999900282278887444) (lf 2023603) (lf 2023603))) (node (node (lf 5704687637) (lf 9150503880653881835548) (lf 5704687637) (lf 5704687637)) (node (lf 132504104607889) (lf 1130494775062216712) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972254741) (lf 1103500669518282826) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 972870983906312218) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 9150666019036560490540) (lf 4228112411) (lf 4228112411)) (node (lf 34088820228122) (lf 1103492969312894996) (lf 34088820228122) (lf 34088820228122)) (node (lf 6376054863) (lf 7969786148149640167432) (lf 6376054863) (lf 6376054863)) (node (lf 3309929) (lf 1071944679627227168) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483134469) (lf 954868683179196480) (lf 972870984980430890) (lf 2483134469)) (node (lf 1433767) (lf 8855419045659984740416) (lf 1433767) (lf 1433767)) (node (lf 125908377182403) (lf 1130500274499485732) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177933) (lf 7453367388276404027404) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302673) (lf 1117012562409111563) (lf 8781650096957661364312) (lf 1302673)) (node (lf 1433647) (lf 1117015860944044118) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 1103503966308384816) (lf 13758931085) (lf 13758931085)) (node (lf 974951) (lf 7969714098252183502870) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 9150611967044938924060) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 1130525561388253192) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 138004682096744) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195163) (lf 972888576092618778) (lf 3195163) (lf 3195163))) (node (node (lf 35736342732817) (lf 981883680853770292) (lf 35736342732817) (lf 35736342732817)) (node (lf 12685058221) (lf 1130494776001740822) (lf 12685058221) (lf 12685058221)) (node (lf 6510280736) (lf 8191246156226359771144) (lf 6510280736) (lf 6510280736)) (node (lf 981870490002604060) (lf 909828290805055524) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 73735) (lf 1116998270033264704) (lf 7969903263730184568880) (lf 73735)) (node (lf 96768164659336) (lf 9150539935839179931724) (lf 96768164659336) (lf 96768164659336)) (node (lf 12027736546106338197510) (lf 1130534359360454692) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110620845065368920025317422) (lf 765693303332225044) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473613) (lf 1117018059967332359) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 1035947768177016922) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 134706147819630) (lf 14966972619) (lf 14966972619)) (node (lf 2056379) (lf 7969786155846221561878) (lf 2056379) (lf 2056379))) (node (node (lf 50029725442067) (lf 918828887755554860) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819308711) (lf 1103478675124649996) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769429) (lf 5903633718300100444168) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260715) (lf 7010528447911373914144) (lf 3260715) (lf 3260715))) (node (node (lf 1008911880453062800) (lf 9150620987438333214772) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 864796144299262110) (lf 1130525562327777302) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1876069) (lf 7010429357724455305228) (lf 1876069) (lf 1876069)) (node (lf 94567328825388) (lf 828759099599880230) (lf 94567328825388) (lf 94567328825388))))) (node (node (node (node (lf 548871) (lf 1035926879670681652) (lf 8781559997477323096102) (lf 548871)) (node (lf 55528894341157) (lf 1080966172667199546) (lf 55528894341157) (lf 55528894341157)) (node (lf 869298094524989600) (lf 138004682096666) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 65428391780391) (lf 828750301761896460) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1663115) (lf 1080980467862077524) (lf 111063023288394) (lf 1663115)) (node (lf 837765199746654346) (lf 1117009263874195540) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 50033081294923) (lf 1130500274902138922) (lf 50033081294923) (lf 50033081294923)) (node (lf 811091) (lf 7453232284685629177876) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 9150359765465805717532) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 1117024657037197418) (lf 12953460911) (lf 12953460911)) (node (lf 1080987069697327248) (lf 134703328591940) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3260675) (lf 738678302235164698) (lf 3260675) (lf 3260675))) (node (node (lf 103914386137229) (lf 8486484153190006341676) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711688377) (lf 1130493676355878932) (lf 16711688377) (lf 16711688377)) (node (lf 137453853434058) (lf 6272640657369000624136) (lf 137453853434058) (lf 137453853434058)) (node (lf 3260743) (lf 7969885240535582031904) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 1035930175722176523) (lf 7305766430581369323562) (lf 1204363)) (node (lf 99517413499013) (lf 9150666026733141884986) (lf 99517413499013) (lf 99517413499013)) (node (lf 8338874188302428700867) (lf 1130514567882424352) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1621357445551800420) (lf 7453277316283856453644) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7527046286980775231620) (lf 1008926169741606919) (lf 8781623064364780814404) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 1117009263874359380) (lf 130303739125901) (lf 130303739125901)) (node (lf 981897982089117834) (lf 134702523875376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 7453376399873705295892) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670547) (lf 9150539909450900865052) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 134702523547656) (lf 3557187619) (lf 3557187619)) (node (lf 48384216432660) (lf 138002266128458) (lf 48384216432660) (lf 48384216432660)) (node (lf 3162383) (lf 909823886718533658) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 9150449850652492824628) (lf 6375858207) (lf 6375858207)) (node (lf 9224227824150620029098) (lf 1130525562193559572) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025195679) (lf 909828288926007304) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342703) (lf 7010528450110397169700) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630814725) (lf 1026926277217255488) (lf 882806693846089776) (lf 4630814725)) (node (lf 11879637157) (lf 9150593972437638709312) (lf 11879637157) (lf 11879637157)) (node (lf 14295801989) (lf 1130507971080994852) (lf 14295801989) (lf 14295801989)) (node (lf 15906480301) (lf 8781541968785162420236) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433739) (lf 1035951068926492768) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 1117018059967332438) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 1103512762401538096) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 7453223278585886048278) (lf 2040055) (lf 2040055))) (node (node (lf 2214780949) (lf 1080949679992946716) (lf 2214780949) (lf 2214780949)) (node (lf 3557179412) (lf 1130534357481406472) (lf 3557179412) (lf 3557179412)) (node (lf 65427317907479) (lf 6272523563778688778248) (lf 65427317907479) (lf 65427317907479)) (node (lf 3244321) (lf 7010501426313609642016) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910173) (lf 1080962874132316212) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564735) (lf 1130500273559961622) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 909801898499457032) (lf 15101272225) (lf 15101272225)) (node (lf 1035913685531148316) (lf 7305766427282834440228) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1122439) (lf 1035940071326973963) (lf 8781623053369664536624) (lf 1122439)) (node (lf 1400875) (lf 9150566957436944203852) (lf 1400875) (lf 1400875)) (node (lf 13893165251) (lf 134702523793446) (lf 13893165251) (lf 13893165251)) (node (lf 1080995317645164718) (lf 972858889278275604) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9731940489) (lf 126453166194790) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 1117012562409242714) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1130512370872401982) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 909828289865531414) (lf 2007229) (lf 2007229))) (node (node (lf 85231410240267290920763402) (lf 8855355984270085161004) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819259559) (lf 1130507969470382092) (lf 12819259559) (lf 12819259559)) (node (lf 12691900407449987498068) (lf 7453160220494521352200) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3244337) (lf 7305703374689027883040) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 864793388808405050) (lf 2886000675) (lf 2886000675)) (node (lf 4362584096) (lf 1130534358420930582) (lf 4362584096) (lf 4362584096)) (node (lf 57181383442500) (lf 7969660049559096819724) (lf 57181383442500) (lf 57181383442500)) (node (lf 1035922481624170540) (lf 855785095410728998) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 548883) (lf 1080962875944468532) (lf 828759099868315690) (lf 548883)) (node (lf 11611185315) (lf 8486484160886587736122) (lf 11611185315) (lf 11611185315)) (node (lf 5033746499) (lf 1130496975696117792) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 8191075021639542636556) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000833945388945089052676) (lf 119855827861590) (lf 1071975470918910040) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 9150566961834990714964) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979639883) (lf 1103489672254357546) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 8781415872393642328084) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 7527109337371195686940) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 1103464381204840456) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1130514570432561222) (lf 6107619411) (lf 6107619411)) (node (lf 3326211) (lf 891800691847462938) (lf 3326211) (lf 3326211))) (node (node (lf 103364630315148) (lf 9150593961442522431532) (lf 103364630315148) (lf 103364630315148)) (node (lf 16711688377) (lf 1130500273425743892) (lf 16711688377) (lf 16711688377)) (node (lf 6510338139) (lf 7969741112153366380552) (lf 6510338139) (lf 6510338139)) (node (lf 3195211) (lf 7969903254934091546656) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 102261695397899) (lf 7453367404769078444074) (lf 1597587)) (node (lf 8412526040113556504708) (lf 954868681233039424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505150469) (lf 1130525562998865952) (lf 55530505150469) (lf 55530505150469)) (node (lf 61030076801099) (lf 855785093665898508) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385041) (lf 1035947767908483083) (lf 8191327255104513048646) (lf 385041)) (node (lf 103915460010125) (lf 1035947767908483158) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167988748) (lf 1103489672657010736) (lf 5167988748) (lf 5167988748)) (node (lf 2040053) (lf 8781559987581718446100) (lf 2040053) (lf 2040053))) (node (node (lf 117110136348821) (lf 1080949679992782876) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482931) (lf 1103489669972656136) (lf 1482931) (lf 1482931)) (node (lf 119311307415701) (lf 1130525566756962392) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 111063023042586) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 9150503893848021368884) (lf 12819095703) (lf 12819095703)) (node (lf 1126004372998078634) (lf 1130534358286712852) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008928926708908190) (lf 1071957875511640072) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 131950724382727) (lf 765702103586127908) (lf 131950724382727) (lf 131950724382727)))) (node (node (node (lf 13221568645) (lf 1035933476740448320) (lf 999900284157935664) (lf 13221568645)) (node (lf 11879637129) (lf 8855473088855513284672) (lf 11879637129) (lf 11879637129)) (node (lf 125907840311429) (lf 1103492970386636836) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584211051) (lf 8781623033578455236620) (lf 7584211051) (lf 7584211051))) (node (node (lf 1695879) (lf 1117015861950873696) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 136347495776342) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 134703463465030) (lf 6375989319) (lf 6375989319)) (node (lf 66528373178456) (lf 7969741119849947774998) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 5972959255) (lf 7084387488397454164012) (lf 5972959255) (lf 5972959255)) (node (lf 103916265447573) (lf 134699569856524) (lf 103916265447573) (lf 103916265447573)) (node (lf 4353854987594686316566) (lf 5534689829625983565832) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3211559) (lf 828753601639006240) (lf 3211559) (lf 3211559))) (node (node (lf 123705863938193) (lf 9150566944242804670516) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592287) (lf 1103489670912180246) (lf 4362592287) (lf 4362592287)) (node (lf 7181475939) (lf 5534689831825006821388) (lf 7181475939) (lf 7181475939)) (node (lf 1116978478823964700) (lf 8781541981979301953572) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1122313) (lf 1117004866834595916) (lf 999903583229689918) (lf 1122313)) (node (lf 58827831877675) (lf 8855464088253328293964) (lf 58827831877675) (lf 58827831877675)) (node (lf 1630405) (lf 1103490771497566246) (lf 1630405) (lf 1630405)) (node (lf 1974385) (lf 6272613642368306118676) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 1117019159478976523) (lf 10805715081) (lf 10805715081)) (node (lf 62125695688749) (lf 9150621011627589025888) (lf 62125695688749) (lf 62125695688749)) (node (lf 1974479) (lf 1130522266477199422) (lf 1974479) (lf 1974479)) (node (lf 7986864191) (lf 7453340372176197894166) (lf 7986864191) (lf 7986864191))) (node (node (lf 1286173) (lf 8265096202707324796972) (lf 1286173) (lf 1286173)) (node (lf 16577454231) (lf 1130514566540247052) (lf 16577454231) (lf 16577454231)) (node (lf 16711950553) (lf 891787497707880456) (lf 16711950553) (lf 16711950553)) (node (lf 3211583) (lf 891813892027105312) (lf 3211583) (lf 3211583))) (node (node (lf 6644129827) (lf 8855301948771138011194) (lf 6644129827) (lf 6644129827)) (node (lf 106115691421857) (lf 138000118136858) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008066820260036) (lf 7305586270103599759372) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1116987273641295883) (lf 972878685722574886) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 1138821) (lf 864793392365174842) (lf 792726999885283370) (lf 1138821)) (node (lf 125905692565667) (lf 9150593969139103825978) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 138001058627616) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 828753600296828940) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112710479126669) (lf 125353654517846) (lf 7453367415764194721854) (lf 112710479126669)) (node (lf 26391299309604) (lf 8855446078252865290324) (lf 26391299309604) (lf 26391299309604)) (node (lf 99740291233317385855918090) (lf 1103492970789290026) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007219) (lf 855785094202769428) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465171) (lf 8043645193033766928412) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030833297) (lf 1130491476527284232) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 134703462809670) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 909817289648668698) (lf 3227913) (lf 3227913))) (node (node (lf 2214846487) (lf 8855473077860397006892) (lf 2214846487) (lf 2214846487)) (node (lf 34638576050203) (lf 1130507970007253012) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 7305676339897124077576) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277145) (lf 8191327234213792120864) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 1116994971229945914) (lf 8781541985277836836906) (lf 872488965)) (node (lf 1324114368157466630) (lf 1026926274868330560) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14295802051) (lf 1130494776941264932) (lf 14295802051) (lf 14295802051)) (node (lf 60480320978986) (lf 999900281742016524) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 647215) (lf 119856096428122) (lf 8191327257303536304202) (lf 647215)) (node (lf 8707655931444491223180) (lf 1026943867054456918) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980237) (lf 1103492971191943216) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 909809593067192342) (lf 2023543) (lf 2023543))) (node (node (lf 954862087519248530) (lf 9150566931048665137180) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1532083) (lf 1130514566271811592) (lf 1532083) (lf 1532083)) (node (lf 1098995421161226388) (lf 134705073422430) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277079) (lf 909831583300042778) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 8486457135990288580660) (lf 1318945) (lf 1318945)) (node (lf 12685107357) (lf 1130491477466808342) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018337) (lf 7453367386077380771848) (lf 53332690018337) (lf 53332690018337)) (node (lf 864776899690758172) (lf 792723701350400036) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 11074183301) (lf 1080969472745799744) (lf 7453367408067613327408) (lf 11074183301)) (node (lf 12416491657) (lf 9150666030031676768320) (lf 12416491657) (lf 12416491657)) (node (lf 47834057990211) (lf 1130525563267301412) (lf 47834057990211) (lf 47834057990211)) (node (lf 7449960551) (lf 7969669061156398088212) (lf 7449960551) (lf 7449960551))) (node (node (lf 7600842271574581133446) (lf 1035953265466703883) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 1008926170412744794) (lf 11879702695) (lf 11879702695)) (node (lf 1695943) (lf 134704671424600) (lf 1695943) (lf 1695943)) (node (lf 136905708437688) (lf 7453250300183650320406) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5972860937) (lf 8043645201829859950636) (lf 5972860937) (lf 5972860937)) (node (lf 9002839869819446395028) (lf 1130493675819008012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 7453151213295266594824) (lf 5973401685) (lf 5973401685)) (node (lf 3326247) (lf 8191102054232423186464) (lf 3326247) (lf 3326247))) (node (node (lf 1008894837821505680) (lf 8486529193584326639668) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12953575599) (lf 1103492969447112726) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 6124985642184786214924) (lf 15369789603) (lf 15369789603)) (node (lf 864785695783780396) (lf 828755801064947750) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 1187977) (lf 981901276059746388) (lf 107764488405060) (lf 1187977)) (node (lf 90068884478223274941366282) (lf 1117004865827848268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630345) (lf 1103500667102363686) (lf 1630345) (lf 1630345)) (node (lf 7584202800) (lf 7969714097152671875092) (lf 7584202800) (lf 7584202800))) (node (node (lf 1319057) (lf 136347495776267) (lf 1319057) (lf 1319057)) (node (lf 62125695672337) (lf 1035953265735155812) (lf 62125695672337) (lf 62125695672337)) (node (lf 1679505) (lf 138001460822078) (lf 1679505) (lf 1679505)) (node (lf 7919747134) (lf 7969885235038023893014) (lf 7919747134) (lf 7919747134))) (node (node (lf 18143888187405) (lf 1008900880974135340) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974287270038) (lf 1103512759985618956) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232909840411) (lf 828750301493461000) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 101165808025632) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 9150503897146556252218) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 138001460477978) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008066820014244) (lf 738667307118837772) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 918833289358835764) (lf 7453340380972290916390) (lf 918833289358835764) (lf 918833289358835764)))))) (node (node (node (node (node (lf 286725) (lf 1008905281906409524) (lf 7969903258232626429990) (lf 286725)) (node (lf 1351717) (lf 1008908577555529786) (lf 1351717) (lf 1351717)) (node (lf 869299194305118368) (lf 138003205521434) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731273252903) (lf 1071933684510310412) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 614411) (lf 1035944471588290644) (lf 1071965575314260038) (lf 614411)) (node (lf 102816082649251) (lf 1035944469373567060) (lf 102816082649251) (lf 102816082649251)) (node (lf 1777801) (lf 1103512761730449446) (lf 1777801) (lf 1777801)) (node (lf 974947) (lf 7010501419716539875348) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 774704903586414620) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 1080990361923174502) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1843345) (lf 1130522266879852612) (lf 1843345) (lf 1843345)) (node (lf 3219847) (lf 909809595080851478) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 1116987273641639980) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515701) (lf 1103469879568367636) (lf 1515701) (lf 1515701)) (node (lf 50033282596890) (lf 6493992579054663139336) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162439) (lf 7453367399271520305184) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 981886982677020730) (lf 999900283755282474) (lf 1204359)) (node (lf 12148056197) (lf 9150620990736868098106) (lf 12148056197) (lf 12148056197)) (node (lf 15235342531) (lf 1103490771094913056) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 765688909446594572) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7526974222789667537028) (lf 136348502523990) (lf 909831585313407038) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 8855473099850629562452) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 138000118644778) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 101165002719252) (lf 2056419) (lf 2056419))) (node (node (lf 46732801187861) (lf 954848888681562140) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 1130496974085505032) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48384216547396) (lf 1130522267282505802) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244301) (lf 1071950177184858138) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 837768493851426868) (lf 6375596059) (lf 6375596059)) (node (lf 32438948806682) (lf 1130514567077117972) (lf 32438948806682) (lf 32438948806682)) (node (lf 6376054815) (lf 8781442887394336833544) (lf 6376054815) (lf 6376054815)) (node (lf 3342697) (lf 828753601907441700) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630618117) (lf 954868683447631936) (lf 8781623050071129653290) (lf 4630618117)) (node (lf 15503581351) (lf 9150566950839874437184) (lf 15503581351) (lf 15503581351)) (node (lf 14295867589) (lf 134702523777060) (lf 14295867589) (lf 14295867589)) (node (lf 16175177901) (lf 7969876222341210996748) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433745) (lf 1117012563684425818) (lf 1071975465952804952) (lf 1433745)) (node (lf 3288719403) (lf 1035953265466703958) (lf 3288719403) (lf 3288719403)) (node (lf 15906480269) (lf 1130525564072607792) (lf 15906480269) (lf 15906480269)) (node (lf 974935) (lf 8191075027137100775446) (lf 974935) (lf 974935))) (node (node (lf 10256777031044682629126) (lf 1035913683316555804) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1482805) (lf 134699302060040) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 5460866824533992112136) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 999910174259494938) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 1008905279020646452) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685058205) (lf 1103475377260806166) (lf 12685058205) (lf 12685058205)) (node (lf 15101321433) (lf 8781541966586139164680) (lf 15101321433) (lf 15101321433)) (node (lf 1008892087766876188) (lf 972878685588357156) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 188423) (lf 954875280517398604) (lf 909823888732012592) (lf 188423)) (node (lf 101166211170440) (lf 1008918473160179788) (lf 101166211170440) (lf 101166211170440)) (node (lf 12027736550504384708614) (lf 1130496976098770982) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507192058031) (lf 101165002080276) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214731785) (lf 1117018060974129252) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 8855473103149164445786) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 138004682702958) (lf 16040714443) (lf 16040714443)) (node (lf 2056429) (lf 8781442895090918227990) (lf 2056429) (lf 2056429))) (node (node (lf 50031738724379) (lf 8043699245025388494892) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819308695) (lf 1130500272888872972) (lf 12819308695) (lf 12819308695)) (node (lf 6510288981) (lf 6493929528659879837704) (lf 6510288981) (lf 6510288981)) (node (lf 3309867) (lf 7305676353091263610912) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 1116991671688314932) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 134700241584150) (lf 1581121) (lf 1581121)) (node (lf 57731139264549) (lf 7231790286609372577804) (lf 57731139264549) (lf 57731139264549)) (node (lf 981879286095626284) (lf 7305703377987562766374) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 286731) (lf 98965375500340) (lf 8781623047872106397734) (lf 286731)) (node (lf 55528894275589) (lf 1116994970223034426) (lf 55528894275589) (lf 55528894275589)) (node (lf 1597507) (lf 1130493677161185312) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7010483400919983849484) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 1080980468130512980) (lf 1071967774337515594) (lf 1155085)) (node (lf 837764100167843978) (lf 8265123246295321624660) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 58829174317131) (lf 134702523826218) (lf 58829174317131) (lf 58829174317131)) (node (lf 811059) (lf 828755799856988180) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 8043591149838238384156) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 1103458883646619656) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 138001863475268) (lf 1728595) (lf 1728595)) (node (lf 3285391) (lf 765699900402040858) (lf 3285391) (lf 3285391))) (node (node (lf 87971467526284) (lf 981879283881033772) (lf 87971467526284) (lf 87971467526284)) (node (lf 2039993) (lf 1103473178103300116) (lf 2039993) (lf 2039993)) (node (lf 137453652033738) (lf 828753600028393480) (lf 137453652033738) (lf 137453652033738)) (node (lf 3293511) (lf 8191246169420499304480) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 1035930178205564986) (lf 7453340383171314171946) (lf 1335435)) (node (lf 125906229502117) (lf 9150503900445091135552) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1103500666699710496) (lf 1613893) (lf 1613893)) (node (lf 1621361843598311524) (lf 7969786150348663422988) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 139275) (lf 1008926172627337306) (lf 7969903275824812474438) (lf 139275)) (node (lf 97318390243469) (lf 9150666041026793046100) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 138001058758704) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 8191246162823429537812) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283283) (lf 981870486714236956) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 138001058430984) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530437) (lf 1103512764146368586) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211535) (lf 1071953475719790618) (lf 3211535) (lf 3211535))) (node (node (lf 10805829783) (lf 7822338320538517733428) (lf 10805829783) (lf 10805829783)) (node (lf 1126004373065261234) (lf 134700107366420) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123160269373646) (lf 972878683709308936) (lf 123160269373646) (lf 123160269373646)) (node (lf 3252619) (lf 7305676355290286866468) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 1026926277485690944) (lf 891813893100847152) (lf 9463472261)) (node (lf 12416508069) (lf 1026926275271098432) (lf 12416508069) (lf 12416508069)) (node (lf 15369543813) (lf 1103489671851704356) (lf 15369543813) (lf 15369543813)) (node (lf 1080994217999302828) (lf 7969903243938975268876) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695883) (lf 123154362876000) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 126450951569494) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 1130534360165761072) (lf 5302214727) (lf 5302214727)) (node (lf 2023655) (lf 7969732112650693017622) (lf 2023655) (lf 2023655))) (node (node (lf 1543675913) (lf 1116978477548781596) (lf 1543675913) (lf 1543675913)) (node (lf 29140413874196) (lf 1103463281961631756) (lf 29140413874196) (lf 29140413874196)) (node (lf 65426780905495) (lf 6493884492663606050824) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277089) (lf 7453223284083444187168) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954589) (lf 1116991671688151092) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356244511) (lf 134702523662358) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709958062240) (lf 8781559980984648679432) (lf 123709958062240) (lf 123709958062240)) (node (lf 85771235967004) (lf 7453340379872779288612) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1237127) (lf 1035940073810214988) (lf 891817192172601406) (lf 1237127)) (node (lf 32438747504683) (lf 8855446073854818779212) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503777987) (lf 138001058676774) (lf 15503777987) (lf 15503777987)) (node (lf 131957436039342) (lf 999880487445151764) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10805715085) (lf 1080990363466727526) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 9150666044325327929434) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695949) (lf 1103492972131467326) (lf 1695949) (lf 1695949)) (node (lf 1941693) (lf 972878684648833046) (lf 1941693) (lf 1941693))) (node (node (lf 85232590831888008332066826) (lf 9150503889449974857772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819259543) (lf 1103490769752735756) (lf 12819259543) (lf 12819259543)) (node (lf 15101272277) (lf 7969669054559328321544) (lf 15101272277) (lf 15101272277)) (node (lf 3260721) (lf 7453277327278972731424) (lf 3260721) (lf 3260721))) (node (node (lf 3422871587) (lf 8043645209526441345082) (lf 3422871587) (lf 3422871587)) (node (lf 35738289045536) (lf 137999446966298) (lf 35738289045536) (lf 35738289045536)) (node (lf 57181383442468) (lf 8191020978444014092300) (lf 57181383442468) (lf 57181383442468)) (node (lf 94567328989228) (lf 882806693175001126) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 548899) (lf 1116991672695062580) (lf 7305703380186586021930) (lf 548899)) (node (lf 12148056227) (lf 981886980462428218) (lf 12148056227) (lf 12148056227)) (node (lf 5570650179) (lf 1103478676466827296) (lf 5570650179) (lf 5570650179)) (node (lf 131407143297191) (lf 7453223273088327909388) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 123154362794070) (lf 122058139566174) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 8412724220483030745172) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979607107) (lf 1130511270018580522) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056437) (lf 828759098391920660) (lf 2056437) (lf 2056437))) (node (node (lf 945853788350218387) (lf 8043618171436002656284) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16174686381) (lf 1130485978969063432) (lf 16174686381) (lf 16174686381)) (node (lf 14698586323) (lf 1103500669249847366) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 909815090625380378) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413179532) (lf 1026915280154820652) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1531963) (lf 134702523645972) (lf 1531963) (lf 1531963)) (node (lf 6510338135) (lf 8781397851398063046664) (lf 6510338135) (lf 6510338135)) (node (lf 3244363) (lf 8191264183819008819232) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597603) (lf 102263910383674) (lf 7969876238833885413418) (lf 1597603)) (node (lf 1368103) (lf 9150539929242110165056) (lf 1368103) (lf 1368103)) (node (lf 11953868503918561476612) (lf 134700912672800) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61030076604459) (lf 891813890684928012) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 1035947770391609434) (lf 8781623065464292442182) (lf 647185)) (node (lf 130303739076749) (lf 119853881704534) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167939596) (lf 1130511270421233712) (lf 5167939596) (lf 5167939596)) (node (lf 2007269) (lf 8191327227616722354196) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283269) (lf 1116978477548617756) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 1103490769484300296) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070630109380) (lf 134704670769240) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326223) (lf 118759604551706) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 954862082821095476) (lf 14966579351) (lf 14966579351)) (node (lf 12953559227) (lf 134700240945174) (lf 12953559227) (lf 12953559227)) (node (lf 123160269275294) (lf 7305766411889671651336) (lf 123160269275294) (lf 123160269275294)) (node (lf 774704907143184412) (lf 8781415881189735350308) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 10000375941) (lf 105560230330379) (lf 101166881767472) (lf 10000375941)) (node (lf 12416508041) (lf 9150620994035402981440) (lf 12416508041) (lf 12416508041)) (node (lf 125908377182341) (lf 1130514568150859812) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584211047) (lf 5903633724897170210836) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433759) (lf 1117015860944044043) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 1117024657037197398) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 138001998348358) (lf 7449731143) (lf 7449731143)) (node (lf 8121139304) (lf 8191102048734865047574) (lf 8121139304) (lf 8121139304))) (node (node (lf 5972877321) (lf 8043618180232095678508) (lf 5972877321) (lf 5972877321)) (node (lf 101716973625493) (lf 137998104739852) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 666607513386516488) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 7305658338692754096160) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454621) (lf 1008905279691817012) (lf 123708011454621) (lf 123708011454621)) (node (lf 11732417495893935505438) (lf 1130511268676403222) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 666609712409772044) (lf 7181492323) (lf 7181492323)) (node (lf 810742500255236140) (lf 7969903257133114802212) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1140924421) (lf 1117004867103031372) (lf 104465953521726) (lf 1140924421)) (node (lf 32438747488291) (lf 9150611993433217990732) (lf 32438747488291) (lf 32438747488291)) (node (lf 14564253893) (lf 1130512369261789222) (lf 14564253893) (lf 14564253893)) (node (lf 62129856913457) (lf 828750302298767380) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456905) (lf 1117019160754192486) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446959) (lf 1080987063388291168) (lf 62126769446959) (lf 62126769446959)) (node (lf 16175079631) (lf 1103503967247908926) (lf 16175079631) (lf 16175079631)) (node (lf 7986733119) (lf 7453367393773962166294) (lf 7986733119) (lf 7986733119))) (node (node (lf 18143888236565) (lf 8855392013067104190508) (lf 18143888236565) (lf 18143888236565)) (node (lf 16577257623) (lf 1103500665357533196) (lf 16577257623) (lf 16577257623)) (node (lf 136354476007636) (lf 909801896485797896) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244351) (lf 909828290536620064) (lf 3244351) (lf 3244351))) (node (node (lf 11208532131) (lf 9150449853951027707962) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389105) (lf 138000520839194) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820260004) (lf 7453160222693544607756) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1116987274916986924) (lf 999900283486847014) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1204357) (lf 918836587893719098) (lf 8781442906086034505770) (lf 1204357)) (node (lf 125906229436579) (lf 1026922976736215098) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 1103486373048336416) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 7453232280287582666764) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95118293049477) (lf 126452897726550) (lf 7453376422963449479230) (lf 95118293049477)) (node (lf 26391299309580) (lf 9150593983432754987092) (lf 26391299309580) (lf 26391299309580)) (node (lf 99740291233317385788735498) (lf 1130514568553513002) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 891813891221798932) (lf 2056439) (lf 2056439))) (node (node (lf 3557007381) (lf 8412580074508629049372) (lf 3557007381) (lf 3557007381)) (node (lf 12953460881) (lf 1103472077786349576) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 138001997692998) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 101166210138138) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 9150620983040286703660) (lf 4228128799) (lf 4228128799)) (node (lf 32439015923739) (lf 1103489670777962516) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087639) (lf 7453250292487068925960) (lf 6376087639) (lf 6376087639)) (node (lf 3277151) (lf 972865487422292000) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409359877) (lf 1116994970222805003) (lf 7969903260431649685546) (lf 1409359877)) (node (lf 1324114368627269638) (lf 1080969471202082880) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15369543875) (lf 1103475378200330276) (lf 15369543875) (lf 15369543875)) (node (lf 60480320782378) (lf 101164465848332) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 81605370723245044590002182) (lf 1080983766665396314) (lf 8781623067663315697738) (lf 81605370723245044590002182)) (node (lf 8707709976289488486540) (lf 1035951066443415638) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 1130514568956166192) (lf 130305886871749) (lf 130305886871749)) (node (lf 991351) (lf 972859988789903382) (lf 991351) (lf 991351))) (node (node (lf 954862087049461892) (lf 8412724189696705167388) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466531) (lf 1103500665089097736) (lf 1466531) (lf 1466531)) (node (lf 1098997070629994644) (lf 138003608305758) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293463) (lf 909834881834975258) (lf 3293463) (lf 3293463))) (node (node (lf 35736342749213) (lf 954862084163272756) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953559221) (lf 1103472078725873686) (lf 12953559221) (lf 12953559221)) (node (lf 6510329944) (lf 8781532959386884407304) (lf 6510329944) (lf 6510329944)) (node (lf 918820095219302428) (lf 8781442902787499622436) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 13221666949) (lf 1080969473014235200) (lf 7453376415266868084784) (lf 13221666949)) (node (lf 12416589961) (lf 954875276960628812) (lf 12416589961) (lf 12416589961)) (node (lf 56630687883331) (lf 134701181108260) (lf 56630687883331) (lf 56630687883331)) (node (lf 7449960527) (lf 8191029990041315360788) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 1035953267949748324) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8855446081551400173658) (lf 12819243183) (lf 12819243183)) (node (lf 1827023) (lf 138003608961118) (lf 1827023) (lf 1827023)) (node (lf 1121531563521802424) (lf 7969759134248457289750) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972959241) (lf 864785693569187884) (lf 5972959241) (lf 5972959241)) (node (lf 9002857884217955877012) (lf 1130494775330652172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 7969660047360073564168) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162411) (lf 747685506053357600) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880453079196) (lf 8855464075059188760628) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953575583) (lf 1130514567211335702) (lf 12953575583) (lf 12953575583)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363)) (node (lf 918828891043889196) (lf 7231889380094826070054) (lf 918828891043889196) (lf 918828891043889196)))) (node (node (node (lf 1138699) (lf 981901276328181844) (lf 909835988728627270) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 9150666036628746534988) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14564253833) (lf 1130522264866586662) (lf 14564253833) (lf 14564253833)) (node (lf 7584153648) (lf 8191075026037589147668) (lf 7584153648) (lf 7584153648))) (node (node (lf 1450129) (lf 136348770959466) (lf 1450129) (lf 1450129)) (node (lf 62126769446929) (lf 8855473108646722584676) (lf 62126769446929) (lf 62126769446929)) (node (lf 16175079629) (lf 1103512763341062206) (lf 16175079629) (lf 16175079629)) (node (lf 7919616062) (lf 8191246163922941165590) (lf 7919616062) (lf 7919616062))) (node (node (lf 17594132414484) (lf 1026915279752052780) (lf 17594132414484) (lf 17594132414484)) (node (lf 1107986675349635222) (lf 1130534357749841932) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 50033349713947) (lf 7453205256490795139080) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178821) (lf 1071957877122252832) (lf 3178821) (lf 3178821))) (node (node (lf 11476983971) (lf 8043735281518988918842) (lf 11476983971) (lf 11476983971)) (node (lf 106115557171361) (lf 138001863180314) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 765688905285713932) (lf 1892455) (lf 1892455)) (node (lf 954862086377865268) (lf 7453367402570055188518) (lf 954862086377865268) (lf 954862086377865268)))))) (node (node (node (node (node (lf 548869) (lf 1026919680415924276) (lf 8191264187117543702566) (lf 548869)) (node (lf 29140078338083) (lf 1026922976333447226) (lf 29140078338083) (lf 29140078338083)) (node (lf 869299194305052832) (lf 138003608223770) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 56631493189671) (lf 6051252709085342334988) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155211) (lf 1035944469373550603) (lf 972888582535184458) (lf 1155211)) (node (lf 6862972516324592599178) (lf 116555346788436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118760544960648) (lf 1130534359494672422) (lf 118760544960648) (lf 118760544960648)) (node (lf 974931) (lf 7453223277486374420500) (lf 974931) (lf 974931))) (node (node (lf 3422773267) (lf 8043555121041219354652) (lf 3422773267) (lf 3422773267)) (node (lf 11879702701) (lf 1117019159479009382) (lf 11879702701) (lf 11879702701)) (node (lf 1974417) (lf 1103503967650562116) (lf 1974417) (lf 1974417)) (node (lf 3227907) (lf 8191327228716233981974) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638229) (lf 8265123224305089069100) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622837) (lf 1130491477332590612) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967331868874) (lf 828752500516749320) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211591) (lf 8781532972581023940640) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 1008908580441292858) (lf 101166479114282) (lf 1335431)) (node (lf 15369412773) (lf 1080966172667363386) (lf 15369412773) (lf 15369412773)) (node (lf 14161633475) (lf 1130512368859136032) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642343) (lf 8781415867995595816972) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046280383705464964) (lf 136347495612427) (lf 7453376426261984362564) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 9150621005030519259220) (lf 103915460059301) (lf 103915460059301)) (node (lf 981897982156300426) (lf 1103512761998884906) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056403) (lf 1071957876316946452) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840616371454885892) (lf 954848890023739420) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 1103478674856214536) (lf 1466419) (lf 1466419)) (node (lf 48384216547348) (lf 1130525565817438282) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293453) (lf 101166881308698) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 9150422829054728552500) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559979) (lf 1103500665894404116) (lf 105016045559979) (lf 105016045559979)) (node (lf 105784551419033653416149022) (lf 882806691161735176) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244399) (lf 7453232293481722200100) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2483200005) (lf 105562176667712) (lf 1071950177185366058) (lf 2483200005)) (node (lf 1892519) (lf 8412724209487914467392) (lf 1892519) (lf 1892519)) (node (lf 15369609413) (lf 138001058660388) (lf 15369609413) (lf 15369609413)) (node (lf 15906676941) (lf 7453376395475658784780) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695889) (lf 1026943869671735392) (lf 1071978764487688286) (lf 1695889)) (node (lf 3288719399) (lf 125351439925334) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 134701986414640) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798679) (lf 828752501456273430) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671546515) (lf 8855473069064303984668) (lf 10671546515) (lf 10671546515)) (node (lf 29140480991253) (lf 137997836943368) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470487) (lf 5534653800828964536328) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277083) (lf 111057654333466) (lf 3277083) (lf 3277083))) (node (node (lf 6510092321) (lf 1026919677798563892) (lf 6510092321) (lf 6510092321)) (node (lf 12684992669) (lf 1130496975025029142) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179297) (lf 7969903241739952013320) (lf 123710025179297) (lf 123710025179297)) (node (lf 1026906486276390940) (lf 999900283352629284) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 319495) (lf 981896878281670732) (lf 8781560002974881234992) (lf 319495)) (node (lf 101166882275464) (lf 1026932871938097228) (lf 101166882275464) (lf 101166882275464)) (node (lf 12027736550504854511622) (lf 1103478676869480486) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131957436235982) (lf 855765297221812244) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3288473609) (lf 1117018061242564708) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 9150621008329054142554) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1103489673596534846) (lf 14966972615) (lf 14966972615)) (node (lf 2056381) (lf 882806692101259286) (lf 2056381) (lf 2056381))) (node (node (lf 50031738740763) (lf 8412634126500250615852) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416508055) (lf 134702523580428) (lf 12416508055) (lf 12416508055)) (node (lf 8120901717) (lf 828744803935240200) (lf 8120901717) (lf 8120901717)) (node (lf 3178801) (lf 7453250305681208459296) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 9150666023434607001652) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 137998776467478) (lf 35738356162593) (lf 35738356162593)) (node (lf 55531981545509) (lf 7305577262904345001996) (lf 55531981545509) (lf 55531981545509)) (node (lf 1008900883859898412) (lf 7453277330577507614758) (lf 1008900883859898412) (lf 1008900883859898412))))) (node (node (node (node (lf 548875) (lf 1080962874132037639) (lf 999890383721447462) (lf 548875)) (node (lf 10773132750418740527108) (lf 8265123232001670463546) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4765294659) (lf 1103473178908606496) (lf 4765294659) (lf 4765294659)) (node (lf 4353927054535982596134) (lf 7305631306099873546252) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 42334217805837) (lf 1117009264881107028) (lf 999917876880851032) (lf 42334217805837)) (node (lf 837765199679471754) (lf 981901274113589332) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50032947060803) (lf 138001058709546) (lf 50032947060803) (lf 50032947060803)) (node (lf 679987) (lf 7453250299084138692628) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 8855247889082935050268) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 1130480481410842632) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 1130534361507938372) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 101165807435802) (lf 3293443) (lf 3293443))) (node (node (lf 103364831715476) (lf 9150566939844758159404) (lf 103364831715476) (lf 103364831715476)) (node (lf 12953526453) (lf 1130496974890811412) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 7305658325498614562824) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 891800694129475616) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 102261695397895) (lf 8781505956480817807402) (lf 1597579)) (node (lf 125905692565637) (lf 954868679890862144) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412128323) (lf 1130522264463933472) (lf 46734412128323) (lf 46734412128323)) (node (lf 1621361844068098150) (lf 792710507210866700) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 139271) (lf 1026940571136852058) (lf 8191264204709729747014) (lf 139271)) (node (lf 103915728511117) (lf 1008926169741606998) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 1103486374122078256) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7969903248337021779988) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626117) (lf 1008892084881113116) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959840803) (lf 1103486371437723656) (lf 3959840803) (lf 3959840803)) (node (lf 119311307530389) (lf 1130534361910591562) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244303) (lf 104465953177626) (lf 3244303) (lf 3244303))) (node (node (lf 12819112095) (lf 8265060178308352278580) (lf 12819112095) (lf 12819112095)) (node (lf 1126004373065261226) (lf 137998642249748) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1008928926708908190) (lf 999900281473581064) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3187075) (lf 7453250307880231714852) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 1035933476472012864) (lf 909828291610361904) (lf 10000343173)) (node (lf 11208532105) (lf 9150611986836148224064) (lf 11208532105) (lf 11208532105)) (node (lf 125908377247941) (lf 1103490771363348516) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 909804097522712588) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 123154631311456) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 1080990361923141718) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 138001461477438) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 828753600967917590) (lf 2039929) (lf 2039929))) (node (node (lf 5972877333) (lf 9150666010240467468316) (lf 5972877333) (lf 5972877333)) (node (lf 3557064724) (lf 1130484879725854732) (lf 3557064724) (lf 3557064724)) (node (lf 4353854988144777773126) (lf 7305541231908302716936) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3227941) (lf 8191093047033168429088) (lf 3227941) (lf 3227941))) (node (node (lf 123708011454623) (lf 8265123228703135580212) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592315) (lf 138001058545686) (lf 4362592315) (lf 4362592315)) (node (lf 1859683) (lf 8191327221019652587528) (lf 1859683) (lf 1859683)) (node (lf 1080949681804935196) (lf 7453376408669798318116) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 1368199) (lf 112159515033676) (lf 909831590682116158) (lf 1368199)) (node (lf 58827026571307) (lf 9150593979034708475980) (lf 58827026571307) (lf 58827026571307)) (node (lf 15503843527) (lf 1130507971215212582) (lf 15503843527) (lf 15503843527)) (node (lf 1080995317645164718) (lf 1071938082556821524) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879456909) (lf 1080990363735162982) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 9150612004428334268512) (lf 1450033) (lf 1450033)) (node (lf 15101190349) (lf 1130514569895690302) (lf 15101190349) (lf 15101190349)) (node (lf 137455329968316) (lf 999900282413105174) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 85232590957989897477251082) (lf 954857684774584364) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819161239) (lf 1130512367516958732) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930389) (lf 8191029983444245594120) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309873) (lf 7969786161343779700768) (lf 3309873) (lf 3309873))) (node (node (lf 6644097059) (lf 8486367067296275890234) (lf 6644097059) (lf 6644097059)) (node (lf 4362469408) (lf 137999715434522) (lf 4362469408) (lf 4362469408)) (node (lf 55531914428452) (lf 666609717644263436) (lf 55531914428452) (lf 55531914428452)) (node (lf 1080958477897957420) (lf 891813892429758502) (lf 1080958477897957420) (lf 1080958477897957420))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991671687872523) (lf 7453277332776530870314) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 8855419042361449857082) (lf 15369281699) (lf 15369281699)) (node (lf 6644392003) (lf 1130500274231050272) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365720846534) (lf 7969732107153134878732) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017453136398098442) (lf 123154631229526) (lf 1071978769453793374) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 8486511196778003169364) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 1103490771766001706) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 7453277320681902964756) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 837755299711893532) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 137997836304392) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 1103503967784779846) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 1071944679626637338) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 9150611975841031946284) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 138001058529300) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338127) (lf 6494019600652427411464) (lf 6510338127) (lf 6510338127)) (node (lf 3260747) (lf 909815092638990368) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7158066364012550996100) (lf 1080966174479351866) (lf 7453376411968333201450) (lf 7158066364012550996100)) (node (lf 1324083581831888902) (lf 981890277923536960) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 11953940561512599404548) (lf 137999447556128) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 58830516477995) (lf 909828289194442764) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385055) (lf 119853881704455) (lf 999907975907491910) (lf 385055)) (node (lf 6936768500368374268044) (lf 1080983764853276758) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980293) (lf 1103490772168654896) (lf 13758980293) (lf 13758980293)) (node (lf 2007253) (lf 8781623037976501747732) (lf 2007253) (lf 2007253))) (node (node (lf 810733704834072708) (lf 8265123215508996046876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170915) (lf 1130512367248523272) (lf 12148170915) (lf 12148170915)) (node (lf 1098997070630109332) (lf 1103512765085892696) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195157) (lf 122058139484186) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 8043735278220454035508) (lf 14966841503) (lf 14966841503)) (node (lf 12685107381) (lf 137998775828502) (lf 12685107381) (lf 12685107381)) (node (lf 122610177917086) (lf 7453340364479616499720) (lf 122610177917086) (lf 122610177917086)) (node (lf 810733704162213916) (lf 7453277329477995986980) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 11074117765) (lf 105562445267008) (lf 7305766433879904206896) (lf 11074117765)) (node (lf 12416589989) (lf 1080969471202246720) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172895966150788) (lf 1103500666968145956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856897103) (lf 828744804740546580) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695903) (lf 1117015862219309152) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 8412724223781565628506) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 134703731900490) (lf 7449862223) (lf 7449862223)) (node (lf 8121139288) (lf 828755799991205910) (lf 8121139288) (lf 8121139288))) (node (node (lf 2214764553) (lf 837764095804915756) (lf 2214764553) (lf 2214764553)) (node (lf 9002857885867424759972) (lf 1130491476795719692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 5903624711100845686792) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260711) (lf 7453232291282698944544) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454609) (lf 8855446060660679245876) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575611) (lf 1103490770423824406) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 5903624713299868942348) (lf 15504023779) (lf 15504023779)) (node (lf 837764092583575559) (lf 909817291662245924) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 1188959098322862084) (lf 116557292945492) (lf 909834889216999492) (lf 1188959098322862084)) (node (lf 58827831894059) (lf 8855473095452583051340) (lf 58827831894059) (lf 58827831894059)) (node (lf 13356277897) (lf 1103492970520854566) (lf 13356277897) (lf 13356277897)) (node (lf 7584202856) (lf 7010483405318030360596) (lf 7584202856) (lf 7584202856))) (node (node (lf 1187977) (lf 131948912394247) (lf 1187977) (lf 1187977)) (node (lf 35737416605713) (lf 1117015860944126048) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843405) (lf 1130525565012131902) (lf 1843405) (lf 1843405)) (node (lf 7449862207) (lf 8781532967083465801750) (lf 7449862207) (lf 7449862207))) (node (node (lf 18143888236557) (lf 9150539918246993887276) (lf 18143888236557) (lf 18143888236557)) (node (lf 855785096216887446) (lf 1130525561656688652) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1794139) (lf 972852292208508936) (lf 1794139) (lf 1794139)) (node (lf 3277119) (lf 972878685319921696) (lf 3277119) (lf 3277119))) (node (node (lf 11476967587) (lf 8043699252721969889338) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389089) (lf 16443179034) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099004218327990436) (lf 7969669056758351577100) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 837768496066019380) (lf 101166210678822) (lf 837768496066019380) (lf 837768496066019380))))) (node (node (node (node (lf 1335429) (lf 954865384912748602) (lf 891813892698193962) (lf 1335429)) (node (lf 12148121765) (lf 9150611983537613340730) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 1130507970812559392) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 828755799320117260) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112710479093893) (lf 126450683002891) (lf 8781541996272953114686) (lf 112710479093893)) (node (lf 24741830492172) (lf 8486529211176512684116) (lf 24741830492172) (lf 24741830492172)) (node (lf 120410416455883) (lf 1130522265135022122) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 909828289731313684) (lf 2023651) (lf 2023651))) (node (node (lf 5704491029) (lf 8486367050803601473564) (lf 5704491029) (lf 5704491029)) (node (lf 16174817457) (lf 1130493675550572552) (lf 16174817457) (lf 16174817457)) (node (lf 981901281160872082) (lf 1103512763877933126) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326217) (lf 909818389160312858) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 1080958476085968940) (lf 6375612447) (lf 6375612447)) (node (lf 34088820293674) (lf 1103490770289606676) (lf 34088820293674) (lf 34088820293674)) (node (lf 6376087631) (lf 8781415865796572561416) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 8781623044573571514400) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 1116994971498381370) (lf 8191264189316566958122) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1116998268757917760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289283) (lf 1130496975964553252) (lf 117111747289283) (lf 117111747289283)) (node (lf 58830449360938) (lf 7305766414088694906892) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1187979) (lf 1117012562409111559) (lf 8781650089261079969866) (lf 1187979)) (node (lf 8707709974640019669132) (lf 123152416637014) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1103500667773452336) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 828750302432985110) (lf 8121147495) (lf 8121147495))) (node (node (lf 7822230220957683957892) (lf 8486511165991677591580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466515) (lf 1130522262853320712) (lf 1466515) (lf 1466515)) (node (lf 52232775721031) (lf 1130534363252768862) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326231) (lf 909835981346619418) (lf 3326231) (lf 3326231))) (node (node (lf 4362346525) (lf 8855392017465150701620) (lf 4362346525) (lf 4362346525)) (node (lf 12953559213) (lf 1130493676490096662) (lf 12953559213) (lf 12953559213)) (node (lf 53332622901280) (lf 7453376393276635529224) (lf 53332622901280) (lf 53332622901280)) (node (lf 954848892238331932) (lf 855785095276511268) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 13221798021) (lf 1116998269764829248) (lf 7969885249331675054128) (lf 13221798021)) (node (lf 828759099600830600) (lf 8265096220299510841420) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56630687948871) (lf 137999715991588) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960495) (lf 720657306387431444) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140957193) (lf 1080989263955099748) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 9150593986731289870426) (lf 16040468655) (lf 16040468655)) (node (lf 1958095) (lf 16443179112) (lf 1958095) (lf 1958095)) (node (lf 136905573990584) (lf 7305703369191469744150) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 48380659286036) (lf 9150449846254446313516) (lf 48380659286036) (lf 48380659286036)) (node (lf 9002857885867424645268) (lf 1103475376589717516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 8191020976244990836744) (lf 6510288983) (lf 6510288983)) (node (lf 3195179) (lf 8781397864592202580000) (lf 3195179) (lf 3195179))) (node (node (lf 8265006124671624773776) (lf 9150611980239078457396) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325103) (lf 1103500666028621846) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 6493920523659648335884) (lf 15504007331) (lf 15504007331)) (node (lf 918828891312324652) (lf 7453250308979743342630) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 106507) (lf 1008922873824018516) (lf 972886383511928902) (lf 106507)) (node (lf 90068884532267569981440010) (lf 981901273039814740) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1777861) (lf 1130525563401519142) (lf 1777861) (lf 1777861)) (node (lf 16175194289) (lf 8781370836397368541204) (lf 16175194289) (lf 16175194289))) (node (node (lf 1204243) (lf 1117024658043895920) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 9150621013826612281444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101173905) (lf 1130534361105285182) (lf 15101173905) (lf 15101173905)) (node (lf 7382745150) (lf 8781541974282720559126) (lf 7382745150) (lf 7382745150))) (node (node (lf 17594132414476) (lf 1035922479141011500) (lf 17594132414476) (lf 17594132414476)) (node (lf 1107989974287171734) (lf 1103464382010146836) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 51683154083914) (lf 7969714090555602108424) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195205) (lf 7305766425083811184672) (lf 3195205) (lf 3195205))) (node (node (lf 12013887651) (lf 8855392020763685584954) (lf 12013887651) (lf 12013887651)) (node (lf 106115557105825) (lf 138001997414426) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616135) (lf 101164465209356) (lf 61029942616135) (lf 61029942616135)) (node (lf 98965106901044) (lf 7453376409769309945894) (lf 98965106901044) (lf 98965106901044)))))) (node (node (node (node (node (lf 286727) (lf 1035926877187244043) (lf 909818391173873702) (lf 286727)) (node (lf 55528894275619) (lf 102261695627322) (lf 55528894275619) (lf 55528894275619)) (node (lf 869299194036617376) (lf 16845176858) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 65428391780423) (lf 6272613637970259607564) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1400971) (lf 116557561544788) (lf 999910180299456586) (lf 1400971)) (node (lf 783720904639398026) (lf 1080980466318360660) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1663051) (lf 1103478677137915946) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 828753600833699860) (lf 974899) (lf 974899))) (node (node (lf 5570256915) (lf 8855211860285916020764) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849709) (lf 9150666050922397696102) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079569) (lf 1130525565414785092) (lf 16175079569) (lf 16175079569)) (node (lf 3252619) (lf 8781623039076013375510) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638221) (lf 8412697176895033917484) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581241) (lf 1103472078591655956) (lf 1581241) (lf 1581241)) (node (lf 137453853434066) (lf 7453223270889304653832) (lf 137453853434066) (lf 137453853434066)) (node (lf 3227975) (lf 7453376406470775062560) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 1026922978950807610) (lf 1071957877793341482) (lf 1597575)) (node (lf 15369281669) (lf 1116994970223198266) (lf 15369281669) (lf 15369281669)) (node (lf 15235375299) (lf 1103492970118201376) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642341) (lf 828759097855049740) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046286980976582794) (lf 136348770959446) (lf 8781541999571487998020) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 1080980466318524500) (lf 95119232770189) (lf 95119232770189)) (node (lf 981896882577490058) (lf 1130534359763107882) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056371) (lf 7453340371076686266388) (lf 2056371) (lf 2056371))) (node (node (lf 99516339626131) (lf 8855392004271011168284) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 1130500272620437512) (lf 3959857203) (lf 3959857203)) (node (lf 46734747664404) (lf 134703731245130) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326221) (lf 891809487940616218) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 864790091615698996) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276715) (lf 1103503964429336596) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195727) (lf 891813890416492552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3285391) (lf 828755800930730020) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 981890281211904064) (lf 855785096081817648) (lf 4630683653)) (node (lf 15503515811) (lf 1008911876761583680) (lf 15503515811) (lf 15503515811)) (node (lf 15369674949) (lf 1103486373316771876) (lf 15369674949) (lf 15369674949)) (node (lf 15906676909) (lf 7969885229540465754124) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 1035951066443415563) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 1080989262411497558) (lf 4228259887) (lf 4228259887)) (node (lf 1062962225558880396) (lf 138000521297968) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130791) (lf 7305649325995941199894) (lf 16712130791) (lf 16712130791))) (node (node (lf 86871553228934) (lf 9150620974244193681436) (lf 86871553228934) (lf 86871553228934)) (node (lf 3557179428) (lf 1103512759717183496) (lf 3557179428) (lf 3557179428)) (node (lf 52232641372183) (lf 6051162634893771505672) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 828752502127362080) (lf 3293467) (lf 3293467))) (node (node (lf 87046201075363972919820304) (lf 98963160743988) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7084401006900703232156) (lf 1103478675795738646) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321377) (lf 8191264170624869285896) (lf 15101321377) (lf 15101321377)) (node (lf 1035913683047514123) (lf 101166076461092) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 581639) (lf 1008918476045942860) (lf 972874283515314224) (lf 581639)) (node (lf 101166882259080) (lf 1117004865827684428) (lf 101166882259080) (lf 101166882259080)) (node (lf 98531217821735768159698950) (lf 1130500274633703462) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436235950) (lf 909808493555564564) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288604689) (lf 126450951569419) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 1080983764853407834) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1130511271360757822) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 891813891356016662) (lf 2007277) (lf 2007277))) (node (node (lf 50031738707987) (lf 8486421102795223040044) (lf 50031738707987) (lf 50031738707987)) (node (lf 16577405079) (lf 138001058463756) (lf 16577405079) (lf 16577405079)) (node (lf 8120967257) (lf 7231799291609604079624) (lf 8120967257) (lf 8120967257)) (node (lf 3211569) (lf 8781415878990712094752) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 7527136375461634375738) (lf 2885984291) (lf 2885984291)) (node (lf 4362584112) (lf 1103512760656707606) (lf 4362584112) (lf 4362584112)) (node (lf 57731139018789) (lf 7453151215494289850380) (lf 57731139018789) (lf 57731139018789)) (node (lf 1026915282369413164) (lf 8781442903887011250214) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 286739) (lf 1080962874132037643) (lf 8781650069469870669862) (lf 286739)) (node (lf 10773348923200854310916) (lf 8412697184591615311930) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 1130494776672829472) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 7453205258689818394636) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 80999653353768227677749252) (lf 1117009265149542484) (lf 118759604682840) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 8855419056655101018196) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 1130507971483648042) (lf 58829979623499) (lf 58829979623499)) (node (lf 64877763379250) (lf 7969759133148945661972) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 12013723795) (lf 9150395794262824747036) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 1103463281693196296) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 1103492972668338246) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 855771894291628058) (lf 3318163) (lf 3318163))) (node (node (lf 103364831715468) (lf 1008900881645305900) (lf 103364831715468) (lf 103364831715468)) (node (lf 16711622837) (lf 1103478675661520916) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 7453232278088559411208) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162443) (lf 8781541979780278698016) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 102263641948218) (lf 7305793452179133595690) (lf 1335443)) (node (lf 125906229436549) (lf 8043735284817523802176) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 1103503965234642976) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621361844068098148) (lf 8781442889593360089100) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 253969) (lf 1035947770123173978) (lf 8781560015069509140550) (lf 253969)) (node (lf 130304007577741) (lf 1026940568519524438) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167988804) (lf 1130507971886301232) (lf 5167988804) (lf 5167988804)) (node (lf 9224480056518695862450) (lf 8191264177221939052564) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525670533) (lf 1026906483659030556) (lf 117108525670533) (lf 117108525670533)) (node (lf 11289668610479358230546) (lf 1130507969201946632) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 117112149942421) (lf 1103503968992739416) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260687) (lf 108863999754266) (lf 3260687) (lf 3260687))) (node (node (lf 14966595743) (lf 8855355988668131672116) (lf 14966595743) (lf 14966595743)) (node (lf 1126003273486450858) (lf 1103512760522489876) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123160269373598) (lf 101164197412872) (lf 123160269373598) (lf 123160269373598)) (node (lf 3219847) (lf 7969759141945038684196) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 1035933474257109003) (lf 972878686393663536) (lf 11074084997)) (node (lf 12416589991) (lf 1035933474525855808) (lf 12416589991) (lf 12416589991)) (node (lf 117111747289221) (lf 1130512369127571492) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929895) (lf 972854492306014220) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433735) (lf 1080987065200279648) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 1117019159478976598) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 134703329247300) (lf 7449731147) (lf 7449731147)) (node (lf 66528440295513) (lf 7453232285785140805654) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214780937) (lf 9150395803058917769260) (lf 2214780937) (lf 2214780937)) (node (lf 99517816152213) (lf 1130485979237498892) (lf 99517816152213) (lf 99517816152213)) (node (lf 4353854988144777773078) (lf 7453115184498247565320) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3162407) (lf 8781388857392947822624) (lf 3162407) (lf 3162407))) (node (node (lf 106113677893777) (lf 8855419039062914973748) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592303) (lf 1130507970141470742) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 8781623031379431981064) (lf 6913040483) (lf 6913040483)) (node (lf 1116978477548142603) (lf 7969885242734605287460) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1630343) (lf 1080976070084001868) (lf 972881985465417790) (lf 1630343)) (node (lf 58826892337187) (lf 8486529206778466173004) (lf 58826892337187) (lf 58826892337187)) (node (lf 1035941177349128326) (lf 1103489671985922086) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407076245678) (lf 6051252713483388846100) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187981) (lf 1117019160485757030) (lf 1187981) (lf 1187981)) (node (lf 35737416622125) (lf 8855473106447699329120) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843407) (lf 1103500668712976446) (lf 1843407) (lf 1843407)) (node (lf 7986864223) (lf 101165136936982) (lf 7986864223) (lf 7986864223))) (node (node (lf 85232590957989897410068490) (lf 8043735273822407524396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16577454247) (lf 1103492968776024076) (lf 16577454247) (lf 16577454247)) (node (lf 16711885013) (lf 738665108095582216) (lf 16711885013) (lf 16711885013)) (node (lf 3277107) (lf 855785095008075808) (lf 3277107) (lf 3277107))) (node (node (lf 3422904355) (lf 864793390150582330) (lf 3422904355) (lf 3422904355)) (node (lf 106115691421873) (lf 137999849668634) (lf 106115691421873) (lf 106115691421873)) (node (lf 57181383196708) (lf 8781316788803793485836) (lf 57181383196708) (lf 57181383196708)) (node (lf 1116987274648551468) (lf 909828290939273254) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 1106053) (lf 1116991672963498036) (lf 7969786166841337839658) (lf 1106053)) (node (lf 99517413499043) (lf 9150566947541339553850) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 134702523744288) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 738667311682322444) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95118293082253) (lf 125353386082390) (lf 130854232637544) (lf 95118293082253)) (node (lf 26941055082509) (lf 1008922871877861460) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 1130512369530224682) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 7969786154746709934100) (lf 2007251) (lf 2007251))) (node (node (lf 3556941843) (lf 9150422815860589019164) (lf 3556941843) (lf 3556941843)) (node (lf 132504104607917) (lf 1103469878763061256) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 1130525565549002822) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 101166075904026) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 1035922479409578028) (lf 2214846491) (lf 2214846491)) (node (lf 34638576115739) (lf 1103486372243030036) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338079) (lf 828755799051681800) (lf 6510338079) (lf 6510338079)) (node (lf 3293515) (lf 8781559994178788212768) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 1116994970222804999) (lf 7969885246033140170794) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1008911876090413120) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940565910645915652) (lf 1130534359092019232) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 60480320979018) (lf 972878683977744396) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 647199) (lf 119855827992666) (lf 8781650087062056714310) (lf 647199)) (node (lf 8707709976289488486564) (lf 1117012562409111638) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480331) (lf 1130512369932877872) (lf 15906480331) (lf 15906480331)) (node (lf 2007221) (lf 101165136298006) (lf 2007221) (lf 2007221))) (node (node (lf 954848892909928580) (lf 8855419025868775440412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12148170899) (lf 1103492968507588616) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 1130534362850115672) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227927) (lf 12348882970) (lf 3227927) (lf 3227927))) (node (node (lf 999903581619609750) (lf 8265096207105371308084) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12685107373) (lf 1103469879702585366) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 7305793433487435923464) (lf 1843297) (lf 1843297)) (node (lf 837755301926486044) (lf 7969786163542802956324) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 13221601413) (lf 1080969471201902599) (lf 7453340386469849055280) (lf 13221601413)) (node (lf 11879620745) (lf 1116998268758081600) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 1103503965503078436) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 7453160227091591118868) (lf 7584211023) (lf 7584211023))) (node (node (lf 1695919) (lf 1035953267681312868) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 8486511200076538052698) (lf 11879702699) (lf 11879702699)) (node (lf 1695947) (lf 138002266783818) (lf 1695947) (lf 1695947)) (node (lf 136905708437720) (lf 7305676347593705472022) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5972959253) (lf 9150422824656682041388) (lf 5972959253) (lf 5972959253)) (node (lf 9002857885867424759956) (lf 1103472078054785036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882133) (lf 828743704423596040) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309863) (lf 7969741125347505913888) (lf 3309863) (lf 3309863))) (node (node (lf 864779649745649808) (lf 9150593965840568942644) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691405471) (lf 1130512368188047382) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789635) (lf 6051198665889813790732) (lf 15369789635) (lf 15369789635)) (node (lf 837764098019508268) (lf 8781623046772594769956) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1122437) (lf 116557561380948) (lf 999906881764573252) (lf 1122437)) (node (lf 90067113590792198824411146) (lf 9150621000632472748108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1777863) (lf 1130514568285077542) (lf 1777863) (lf 1777863)) (node (lf 62129789796400) (lf 7453205263087864905748) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 11879587985) (lf 131950724382826) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 9150666047623862812768) (lf 62126769446957) (lf 62126769446957)) (node (lf 1974477) (lf 134702925938750) (lf 1974477) (lf 1974477)) (node (lf 7919747166) (lf 7453376400973216923670) (lf 7919747166) (lf 7919747166))) (node (node (lf 15944730714125) (lf 981879282807259180) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974287270054) (lf 134699570495500) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232909905947) (lf 6051252706886319079432) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309887) (lf 999900283084193824) (lf 3309887) (lf 3309887))) (node (node (lf 12013838499) (lf 918836585679126586) (lf 12013838499) (lf 12013838499)) (node (lf 106115691323553) (lf 16845832218) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074083391570215076) (lf 720652908340920332) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 864790093830291508) (lf 1071957877524906022) (lf 864790093830291508) (lf 864790093830291508))))) (node (node (node (node (lf 1597573) (lf 102263910219834) (lf 909828291207708714) (lf 1597573)) (node (lf 11611185285) (lf 1035930175990972474) (lf 11611185285) (lf 11611185285)) (node (lf 13624729795) (lf 1103489671583268896) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7453250294686092181516) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552966797) (lf 131950724382806) (lf 7969903271426765963326) (lf 112711552966797)) (node (lf 26391299260428) (lf 8855464092651374805076) (lf 26391299260428) (lf 26391299260428)) (node (lf 120410282221763) (lf 1130525563669954602) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 972878684514615316) (lf 2023635) (lf 2023635))) (node (node (lf 3556941829) (lf 9150449837458353291292) (lf 3556941829) (lf 3556941829)) (node (lf 16174686353) (lf 1103473177297993736) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 1130534361642156102) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 909820588183601178) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 1116987273641803820) (lf 2080595991) (lf 2080595991)) (node (lf 34088820293658) (lf 1130512368053829652) (lf 34088820293658) (lf 34088820293658)) (node (lf 6376087583) (lf 7453277314084833198088) (lf 6376087583) (lf 6376087583)) (node (lf 3228009) (lf 8781650066171335786528) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630585349) (lf 918839886428602432) (lf 909820590197129258) (lf 4630585349)) (node (lf 1368227) (lf 981890278997311552) (lf 1368227) (lf 1368227)) (node (lf 125907840311491) (lf 1103478676735262756) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177957) (lf 7453340366678639755276) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187975) (lf 1117012563415990362) (lf 999917871512141912) (lf 1187975)) (node (lf 8707709976289488437388) (lf 1080987063388209238) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480325) (lf 1130522265537675312) (lf 15906480325) (lf 15906480325)) (node (lf 8121147479) (lf 7453205264187376533526) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087519248516) (lf 9150593952646429409308) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550824099) (lf 1103503963624030216) (lf 12550824099) (lf 12550824099)) (node (lf 65427317923927) (lf 134706147213416) (lf 65427317923927) (lf 65427317923927)) (node (lf 3162395) (lf 1071965570347876378) (lf 3162395) (lf 3162395))) (node (node (lf 6509830173) (lf 9150539922645040398388) (lf 6509830173) (lf 6509830173)) (node (lf 12953559197) (lf 1103473178237517846) (lf 12953559197) (lf 12953559197)) (node (lf 6510329888) (lf 7969885227341442498568) (lf 6510329888) (lf 6510329888)) (node (lf 85771235803164) (lf 891813892295540772) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 7231862348606289805445) (lf 1116998268757737483) (lf 8781541988576371720240) (lf 7231862348606289805445)) (node (lf 101166882275492) (lf 8855392030659290234956) (lf 101166882275492) (lf 101166882275492)) (node (lf 12027664488512300269574) (lf 1103512761596231716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449927759) (lf 738671705165348884) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 1080989264223535204) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 9150612001129799385178) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 16845832296) (lf 13893198023) (lf 13893198023)) (node (lf 2056411) (lf 7453277321781414592534) (lf 2056411) (lf 2056411))) (node (node (lf 32437539397651) (lf 7822338316140471222316) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416606359) (lf 1130496974353940492) (lf 12416606359) (lf 12416606359)) (node (lf 8120901719) (lf 675614712641273864) (lf 8120901719) (lf 8120901719)) (node (lf 3244331) (lf 828755800662294560) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453079184) (lf 8855473082258443518004) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12819325087) (lf 1130522263792844822) (lf 12819325087) (lf 12819325087)) (node (lf 1035953273856082082) (lf 828743704692031500) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 954857688331354156) (lf 8781415882289246978086) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 221195) (lf 1008922874092453972) (lf 999907981276201030) (lf 221195)) (node (lf 102816082665643) (lf 1008922871206690900) (lf 102816082665643) (lf 102816082665643)) (node (lf 1613961) (lf 134701315325990) (lf 1613961) (lf 1613961)) (node (lf 16175177905) (lf 6272631656766815633428) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812111379) (lf 1117024657037197323) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 1117018059967381604) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174915729) (lf 1130514570298343492) (lf 16174915729) (lf 16174915729)) (node (lf 3187075) (lf 7969903249436533407766) (lf 3187075) (lf 3187075))) (node (node (lf 15944663597068) (lf 94565114232876) (lf 15944663597068) (lf 15944663597068)) (node (lf 1107989973884518550) (lf 1130485979774369812) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 51683154083866) (lf 8191075019440519381000) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227973) (lf 7453340377673756033056) (lf 3227973) (lf 3227973))) (node (node (lf 15235113123) (lf 9150539925943575281722) (lf 15235113123) (lf 15235113123)) (node (lf 106115288670369) (lf 134703730999322) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 855760899175301132) (lf 61029942616103) (lf 61029942616103)) (node (lf 981883684142137396) (lf 8191246172719034187814) (lf 981883684142137396) (lf 981883684142137396)))))))
set_option maxRecDepth 524288 in
private def p41804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c5e68063131645f466b519986c232328bac7a70e89262e16780810dbe133c319898b04f21d74381872b0176039c5f585791861456637286e1018203ac8ac51718dc207ec146514fa29e0c524bfc1e70102130425c8d0d1a5a01242078014862b45c46308c8503ca01944bf828f0dca1b8c3708315015e02d40ca9175186e460c66582b705c20f848cac3e32329461e88682fc862b45c46308c8503ca01948c38085062a25fc370919919960b6c1518ca701020b2c8ce91a307c20fcc11a87530f5645a439680d9099202ea8d1c97f230e0a8c65382cb010201940da8d3d22c6468605d872d233f1c1c3a99172a33b25fc8cc8ccb230630dc0718b49233606c4353869b04b60dea8cdc2db0dc20c3c1f05199a2e2318464281e512fe1b9437182ed056e0b84604807f2332465c0738c372302338a8ccc6e105c2461c042828d004a0c54264916301b206d469e5197858a46260329151a2a202ea8b8d18712fe0a9c1558ca7199602041619171032a06d40d881ad1a7a2fa461b916300c6039c05d872d0e0e1d4c8a79173190945368a6874ea2e3461c8cb8b4922e230dc18a918903ae060c5d88ce302960d8c5f45189a31245c68b89197169145c60a79170a32f0964671519585fa443411a51918f5a1d3a8c3d191018e461a8c8c97f231e460c61b86e50dc6464415e918703622fa40a79194a30f25fc8c782db0dc2461a8cac2571691461e8c383e0a3271ebc3a0519196f625fc8c79183186e037c8ba82db00fa0a3c37086df05420a346308033008230240ba808f0e3e1bfc39f919107c203540da81b1095234f45f48d2d020615e40b5519192fe461c8c7c6e50dc61b8415d82bf010e0b848c7431592fe1b9437186e1017a030406183e1062a03bc15d82bf231f07d4146518d89c216d28c5c7ad0f051e563a0870b8f5e1caa004c16b0e821d14381870b0e561e5405d80090929460e0d686e105b60fdc1f0497f92fe338a8a8d1510e61459e8b38175010a2dea8b4c6a70d3601ac036837a92ff45a48c08c3712fe332c1b18be904b6053c5a451818dc206b41fa83e092ff4614653897f0522318461b825916920d8c8bbc14f17d145a606180c9230a329c4bf82db19960a44630829316f60154050836317d209645a4814f186e060c8b447398e721e9c3aa5169976209640a58b48a29b1eb438a47358f5e1cd24bfd14d12fe45a48c19177230a329c1e48be923021b0c37c51698dbe1f8c8bb80c1036a06c40d68d3d17d2302408191691a5a444c68f854712ed462661b83f519c5461e1f98ce2a30b1b848bcc08722f145f625c84a492ff45f437086df12fe34f48c183e101ae16d28c0d181020630224bfc97f0af230228c1c38719c5460603186e107c20b041728143190a1cec0f49151846a452e387875692ff166c8a8914b12fe45fe2e88636a2fb1b9436f80c1018e03540da81ad1a7a302461b859b0af2459c69684a5120612e40c7517b8eae02ec3878730a2f30b8414451779812067c8b85175832e30228b9c1e9046945c68a68be8a2df0bf48b6c0bb22d71d943d68728a2d3302461b916722c601fc37286df0af224140b5818f031a1d1402980a50e1612ac3ca8495081e1304686516782e205cc0ba8bb116f6459602980a0a2c71b7c26884cd22c3347c8898d2ca2a3454434d869307161b628acc40907c145461e4915122b1457e2c885baa2b31a8c34986e30be21fcc36f898d133e111421d9158a2bb091430b515b8d821be28acc96b094e123c6965157844a44428aac4e50b69454e35d86d2a2a31aec37c514f86c2338a8a6c36319c5452e1e486fd0dbe261c2cd897aa2931b84174866f01aa0f828a3c6e307b20c74340914589ba19ba8a1c6b5088614ca8a0c6b10ade1b5a89fc1bf0b7944f60b1817aa2771aec37d51378d6e44da89cc6c90d620e2436c513786620d5a89ac1b507c2035c2d946db8d921b6a899c6b10db144c60e285bca25f07e401a512d838a0fa2895c5110afd44a60e183e88db71ac41c886daa24f03e420451258d621b5a190c6e107560eb419f8286861b0c8418680d8a24700bc01885dea24302640e8818ea23f07fc1718286a23b1a8c34a90daa2370b84142511985be0a1a88bc50d0a4507de0fb81f5221144561d59109010e07d41708286854b07d41528284a1e7139487951138112137c20f84a8a2231adc1c683bb06a929c6084813494df29bc53886210c4e29da538ca7b0c4629d2537ca7314e21894537510f85fe44363a7910b8f5a1d921d7c6e1076e0eba884c6e1075d441e1de86eca20b031406a81d8a2071e24880c7a70e7143fe1da833306a943f606580d1006907e60fb81f90d5d43ee1a98134a1f303c40d581d6a1ef13a406c50f5821a1472759ceb31cb6150c75550f3835e16b2878c5910b7d43be07890ed83560762875c57521c643920f0c109026d076e0f080c103b51b762b886dca1d31ac436e50e785ba19b2872cb390af22d02870c6b7044a17e22d7c089083243822d5c5af01aa16aa871c1af0b8e136c2d850e1896a135c25050df845e086c01a50dd878a1bb286dc3bf0dd94366247857ca1af07ec14250d5891e18ea869c48f0b05140e277850301b1434635f855f0da9433e8678a990aae2afa867c55b0ac22a1a866c5150a2e00d2865c6d50d0e0d1a864c2f70cf5431e2c785110af9) (q (ReplayFast.packedGroup 6 0x1cca8d7c74f0eae1bfc38787150f1646ba8fac00723d602144be914f01560b246318c971646134c07280ef23ea035c8be8c9b082211843c1878b0dfe1c3c38a875700ea000c11b51f583622fc48d5806b01b2136c8f9c23b193e47c63a981a323df1c1c8f6c72d017547ae04286e105c20a24153836304b9473e05d87290e5a1bfc38387150f0e46be8d78074815b001c8a780ab015a31ec8e751e98176118439691e78f561e1a8e7c0850dc20d8c12f8c8d05c20a9c1444d0b86c6097a63dc97d0d361a8c30f82c90dc61a94349847f09061a0429986d71a1619cc8e78aa3160e1d942b286ff18f61d3c57c4d0b92fa346c6858c8109a6103457c846123af1d5c3ce878aa39f1b845818a2104e20bfa4bec06500ce31ca056c0e9010a001c34d86a30c3e453c05580e7015a25f437186df09b6438c340917d186a30a43398633160525f60d8806b0dbe136c87180d905c23042056c0ad0592340c8e7897d23ad479611b91db83c60a328ebc04b036201ac37286e30d4e1a8c349847f0be2051c1b1802f021208ec12f835718c60a9c11851cf810a1b8464f82e105120d8c153825e9a07340c8dac36319b5340e05682c912fa2be41b18c6a95f307a411b497d816602b43ab870f0f1625f41b18cd292fb1184232840d0a7a11fc2418d028157001c8a78c6712fa473c05580db15f206c48eb8c89236a476a8e5c41108c146d602581e903622fcc16991b50ea21c0c8e58cc323c7136c5b351b585a601948da51db86c609928e5c08523aa1d743c891cb22fa32ec319857904f2126414784ab014945f604286df22f92be68e780db12fa2f248ed8af9164e038c60a814b19562e441fa91e18306075a57cc007229e25f48ed91d7239e036c655804b18ce322404286e50dc61a8c34d869304b2185c6638c410be60adc2ff8af90149477e1388a2095f3130425c8cb31976179c3198af8a3b72f248e780db015625f48a791d5000e319c16980d301aa06d40d68cc317e6305408180e3164e477412c8cc70bfe476a8eec6a70d360dea8edc04b010a019437286e30dc231040f282370ea21d5c381870f0e021e2c8ed803308160a3400a82b7009202942608cb2a3b71b7c2548479197632dc8ecc4110a8e119a8e7c97d010a453c8ea800718ce0b4c03286e1239e034c0ca8bf300fe02ec39687070ea6331c2ff823703c607a41468c88a39f25f40038c67229e473c8eb8c8923b2035c0f482d300ca46d45f991d505a601943a987070e5a02ec0d18b67198547660038c67229e25f48eb8c8903d202148e791d505a6019437086df0d461a6c1f0838722d2456411a80d90ea62fcc383872d0176068c66184e509c2187c65b8cbb0c1618cc50f816515c1475e04286e105c20a2415383e1070e097a8e7c07f17e546d611b85ff198d25f60038c67231e461464481e916c6453c8ea82d300ca1a8c34d82350ea61c1c39691b50c2e25f28dac07d032a06b405d80df182925f6633918f230a32240f482d300ca08d43a987070e5a1d44381879116c601f48ea86df0d4e1a6c8da80bb01b6037c06e8c15164e438c8e78cc306f62f241c3825903be310466385c9052a17fc65f854112f9475636f84cf09a6474e65d9113196d473e5f9806b231e46146448b6300fa1b7c87180f91986135405d80dd164e472c8e783d923a303640148146a39f01ac37290f9032247360848146a397135426b84d9197632dc8e3c633082215e424d51b58dbe2fcc0d181971986337e8718c1496cf1b7c2da40078dc20b94003819507c20e1c1b686e508121b7c8da498b933219644ce4007a29e471c4c5918f230a0b9403686e119be06b48c083e106da09146558b6707c60a4c00384c9239603e406c51cb8fd619643f44cdf85ca1b94370836108120f841b681b519560b3c0408b670526038466d8bcd09aa018c05d87290dfe1d9417f867319bd001e040829301c2001a8e4d1131a2d471e4c5918f230a46628e2c10317e1470e5fe911318010c0618080baa383023c17e8721237f1ebc3b351a581122d1626b80d89317262c125898b168a06c40d6824d234a2f328dec7ab0e6d294652a865914a146ee3718680a3731cdc3d5872ca34b2cac0a78c18968b0b948ac898b010a45c4036914f0dca1b841f080d907c610241b691a5051e2d12180c731060246de387876c968b1b7c5a291b5a1c646ce8d88c05034e2ed28d8c19f03462f825a2cb45195546be0028460968b46ac264800709b2039437186df049a091458a8b350d022d1426b90eb0ce617f4571400785921b7c17e916f0eca001c03180670dfe2f145eb875b222609e48d6c63317b546ae03f808117e146960f98055010a1b9437186a70d4a1a8c34980a5234e0d5c089823121fa10fc2f8498b85ca02148b8806d229e1b9437186e10d4e1a9415b823f13160f841f1836106da456420480d9234e044c8d28c8d179a32ac5fb82cf033e01fc26480850d4a1a8c031916f01ca2cac02584d709b2029487e84c1085146a65f8819f1789469665591a51889469e042818322c946961488c8ca3471e4424b498b836206b44c58bbd1816053c622825316392e26042817102e602840298b88931706b40d8898b182a2f240a78b2704a632aa4c5d14f05ca02148b8919903ce06b40d881b5032a035437286e3056e0a441b0898aa33b151c0a1498b810a) (ReplayFast.packedGroup 6 0x453c16486df0d461a6c889861f15960b846318c9709a6182c52788e7047646a43a987070e5a1e9405d82fb0cc12b2e36f911301121b841f080d5036a12a4019828d1596318a906c6e10dbe2f6c5e2808905c20a341f0803301aa12a2901c0ad000e480a565cc97193e182c2a38acaa4070e1c8ee4a758dbe022488984a509722db2387c6df18ee3204889867318e617f4581460981ce039458c42f98156001c8a79203241a1c3c319860901ce0be41fa921685f31824901870f03d2453c3198065010602ac16486e322e61d44381875d04f20bd417c868114a918268a7870f0c66484c9069203099e020c05582c9000e29d40cc819f243e485c1fa86e30d461a6c340861724420bdc3048b02a443293c3298a50a43f07a4032921d84f2486e3ae92198e061d448b952178dc61a8c34d86810c2e483c61a4a7583d2465a387d213241a480c032914f099e020c05582c90e1e461453a92171822066405d872d0e0e1d4c0a78b2304b2328c61e85ff03ca08da90bd14f015602b42679203241a484c3878a75230a471403282c9035a46041fa80c301ae075c0b880830dbe46a45f880bb0e561c0c3a0816b0af216d464f4a75a30a036c07380e501c230445918b5f035a0fd40258085014a13d40ef470fa41a480c032914f099e020c05680ab05921b94371828f0e1e0adc12c8ca3164619cc07291a922d91c3e8c780852426480c8a784cf010602b405580070dc61b8436f86a30d360b8414688b503c648548cb80e717d61a0430b8c350ce617fc571870f1606123c04f8a74a42b06640cf8beaa427480c8a784cf010602b405580070dc2484c5e2808705c20a3445a81e31772039c5da8197232d484e3198be4a4231d748df82fe97cb1b8c351869b0d02185c5f2920f8ce617fc581520d800e02b48ee520b8a822aca903c29116b1480e0038c6b229e001c05583c92406303c1fa86e30d461a6c3408617190219cc1f48a50a407453c00380ab015a480c6318bc100c6133c04182c901ce0664640867322da0a4461c8259029e2c82901cbc100c6133c04182c90dc2021c1708289051e2fbc0cf88b5181e039c8b68673190122d6353869b23020dea056c007116a02b2303cc770c163442056c0ad000e181c901920718ed48263d78720a2db45b417f5207800e453c36f911318e617f4640520581c245f45ad5203a29e02b430386df0bfe480c8898d28a407453c900c60b0bfe346a8d1c6df17de3004305911317f9181e0568007229e181c5f786098bfe301a303d14f234606c4056800707921824319920118fa139463986070df518268a780ad0792182437d80ad229e468c31992018dc61b7c2bc86530d022b9a8d1c1b1235602b48a780ab0592001c36f8c6317e201943058c97222613948d18c9b193e133c0d1857901761cac39687030e0e1e443a982350dbe182c64b91131936133c0098659093547fe077859780aa0282056c1b1229e02ac16480070dbe02b488984e50b2e22d46318c9f17e2326c26a91f38106468c03281b109ca47ca8fdc1a31a17342c05d51a381ca11e45914d0b8e5a1c1c3a9823a916b1b8404382e105120a341088d0a8b2f06c405684e5229e02ac16480070b2e22d431991f917de468c63e51f9810201940f48af904f21d448f8c7af0eb9468e8a78007015602b445a86330dbe1a8c34d857911eb185c57048b5810206c427286df2226300463b8d25034607a426a919701ca11e459c45978102139436f911305920a3c148829311ea19cc17b82f90b2e300463b8d250346019457c84d522f5165e36f84cf0c66468c2cb806523f622d22cbc4cf0c66468c04091f10b2e1c1c3a98af91901167e0e984088b2f021436f872d0176068c2cb819d0b3e2fb456c8beb147e015407781d30141468e0408b7518b231f4042805500ca03bc0528af9095613043a88d070e06103c8d148f589ca0b248fc84cf0c6619843d287070ea623d463e91fd80ca2be247ac6e30d021b7c47a8ae715f247ee2bc8beea3f30a4c148828f0102139436f911305922dc463b8c531a4a019457c805509aa1d443a987030e0e1d0439687a50cc209c48fc44e589ca2d9a8fcc0850dbe444c60082c901de13640508b6702e2349426a81a3017605a407380ff1852469c5d151df8dc2477c58151f798ee2ce457c80e5221d47c60408b5b16a62dd48f88af8a3eb065c0ba80bb012247ae39487ad0e3d340e042804b014125163708651143d1c3e37086df15c628840b189448daf1b94025804d032102b6003897d0d361a8c30f914f01560b24056918f230a1c3c5af8c63192e03842698c7b16461b8c352869b0d2611fc241868119461b5c64e85330ce62a8c2b28b0698f700e48d78075046e1c5400986ff0f061182387c0ad231e46148d580070d361a8c30f914f01560b2436f8d0318f61c3c04484d7094a13dc8f582931333265c3288998a3d725f45ad8b6d161a2be426991ae9a071b7c07380e501c22d5458690e31a0502b6003869b0d46187c055914f015a47ac8d591f50e1e45f626b917c8e1f0b2436f91cb0e1e039c0728b19162a2ce4875863315c1472e26784d31a211c3e4be86e10dbe1c3c6398bfd1a222be43198753143e2b84383816523d91c3e8fb8af90eae46bc3878b390f16472a8fbc6e10dbe2fbc63b86330822287c570846102ca1c4e3c680bb0e26))) (q (ReplayFast.packedGroup 6 0xdfc2ce81b318091bfe18a826b0dc247740558bf319022fbc03282c50dfe0f848a480d5035a17ec3358beb047619c4073910e8dff0c541358bf319022f948c780850156477437283e30dfe45a48ac8409035a459237fcbef058a01948ee86df0dfe460406a8195036a2fac8ce8c0501ce444c6008083099a45ba196c3f317ed0c56135832d23ba1a4c34d8993061e0fcc18e9185133a2fc418a82450db2301c4cb8625133d0c565f782cb23f217ec32986670629264e135832d23062fac8ee86a70d361b841f081b1176a264c1bd825b2409264e37091dd07c206c45da918317d60944902432d865a2fe41e68993061e0c1418986a70d3647dc12283771496301a8fbc667244230224c9cbf9065a1a4c35386a30d361b8c1e6895b063a0e1c4ce83770492091460385f3132e18844c94a4b8d461a4c12a86e30be647dc127869b12b6292c189830514aa188450d8a4ea3ef0c3c1c8831d133a264c313899e865b1b844aa8313065a289250dc6170c36139c335432d8d261a8c37186e117ee09541c58c070be6289c3138a1a84d70cb413586930d461b8c3708bf704aa2fb42f98a1b04120e0c4d1482d84920dda196cbf717e609ac8fb8bf90dc220cc14786e50dbe484c06180d301ae0cb45f68291052e2fc45a9828b05c6007460480a501421bd460285b109f6289417b89ef03a61012196c26b23ee1b84419828f04960cb45f78bf917e60b1c3708831105a48345f85213858e1b841358831106620b4147828917e20a445f6824b17de48360f49207a43609f28fbc28f230a47745f88bf723020d8c8fb8beb176a48160a78b14a4071b0c2c986faa3bf3334125824f18920a4465749a794ea33b23cbcced099e33f2196c1f5051509ae8ef826b07460cb414786df0dc22fc4043828b0512007401981f503f6030c06b82c105ae0b8c2548bed17de2fcc6048c01052e019411a8083099e2d4c3ab80a50f3a12ac3cb8497081e13045fd426b851e09ac1e689a717ee47dc1258255162a2fbc5f9806101ca45cc149875716a61e7404280550e3603bc05284c117f6480601f8074934f2fb45fb86930d461b8c2f983870706269c1048a4aa3bf0e848ef8b1517ee47de12d825917e60a445f651df97f21b848ee91df07c206c40d68bb5029e2faa8efc38717ed477617491c585b602aa8dcc6ff0811469e07591a6a3532fc43198c00a1cb439458a4be597ca320417680ab05d246a423c8264a35313748cec6a30d36465e30d866ea2cb137406c514785860b14631497d92fa318c64b823b0c06328a640c2ed01560ba46408245228e199a68dc063193e325c8e281a723393206122914897cb46141768be501560ba48c083630dfe03540ca81b50cde19ac8d58671048a1b7c351869b1782318c6078c7d0c36018c16180e7222645b42668c7683331344266819898f703a46814c5d8182031c8b24b85970a31745a6817316a531760bc817517012e165c28beb02ee2d525f2cbe5171a0ba411986a30d361bfc06a866f187b11e430d4be597ca2e341749181230a182417482c504660194351869b0dfe03540da866f0cd619c430d91ab08ae30f48b68737099a327a37fc6e10dfd30f617482c500ca07a48cb84c90cde19ac2fd8671221e2be25f2cb8d05d21b840ca86fe971b0bb40554b0387ea03c40eb4afb864e0d1a4ccd215176a065c5dc498b81761c2c3ae46078c0e481c5af47378dbe326c8898c968e33021c17086e1051a078c8cb423d83d2182c11e470f80ca45cc11d860b192d1c1e3d587528e072c0c6294607852e0a4c61e42f98f561c620cccc77222631ca056c063017646e40a140ab800e453c36f86a30d3602ac16480ad05f2181c63b8bc1240a444c031861f18e6134c8ee8d1b18c602040cc8c0f035a460406b8bef033e040c05d872d0e0e1cdc0a185470b6a31f20ccc08109a6018c16486e303321a0464086730bfa477c8b64607815a001c353869b06f6019438182f9015a453c05582c9000e1b8c351869b0c0e096434086170e1e2f6c59c8d290ce617fc0a78c2923020b8464d91df23ed1c3e12c86df22264804387899922fa463a387c6df2226480468d870f0592262c339894504e2328a4c5c06523be196c5918c97178a053c0a58c11171a31ec0d6918107ea2d7c06191e08c0f1c0c17c80ad0156001c8a786e50dc61a8c34d86810c2e181c6298c5d1a3619cc2ff82b7187a477c4cc46078d461a4c37185f304c21b945f286071a360adc4c586730c9e328c1488998931702244c58291052e325c5af8ca30c1603a40258afb014a179c25e8c929a37022437086df05c20a3401984a901aa1bfe1c383e08c0f079403282c90dca1b8c3038d29160608dc4cc86730e9e0adc37f82e10eca22d417f80e718512f9636f91131a5219cc2ff8afb0bce11d467f4b03851e0a448c28c9a959703e43d2c5c903bd1c3e07280e122fa2c32381c0ad229e02ac003870317ca2f02381c00701560be434d914f0dbe1a8c56591130c3e1c0c37186810e1d1c0e003869b0d461b7c8a780ab05f2480c05687a500c62b2c889861f01020b240f491730ea21c0c3ae82790dc61a04910920f05ee346c3058b0295971b8c351869b18ee1a0430b920f1a511e968a786e1241a1e9464d8c77010e0b8414688b507c2078c6148195036a039c6928c0109aa01fc8cb47a580c6) (q (ReplayFast.packedGroup 6 0x31c03086e1250e32146048c3719fa34f48b1807f01761ca43d687152522329c14681f518c24a4e01e8074a523302403f819500c2458c05d872b0f5e1d743a080d50182031c36f839903d209dc147916702d205b400085791a5a129425591f5251f45f45bd5287a4761e0c0d889970dbe4a1c63e8cf5180a4a3c64f83992522133c26991c9a3923492948d28f193e07a4602807f032a035406380610dbe02ec395872d0f5e1eac3ae878704fa18cc69291130952345c2059282a51f301403f819501aa034c06380610dbe1b84146803303ea12a462c8d25007a133c945c0bb25131ca43d69288a50f48ec3c181b125164a1c94781b10dea0c52947c4d5032a4546030807f22a14a362bc8cbaa5171e0c0d886f517f14a2638a8074a50f1bd463652858dea323a941c60b08c149fe3198a1309360e6c93ec6ef24fd2cf636f86e1167a307291ec633142548ee3c181ab0362265c06986df0dc2038c07280dd17d630746188c37182a2d54915917d18222cf661483990c6615e45094783932e2cf40ca80d3018e01843708bb517822f8403f927d24761e0c5e2828d00664a0c5f482d3250a45ec07280dd247a2f22942c0d5019a17ec305846f17ad4a0e59e8bb5132e2f8406380d50dc2034c3c18bc517820a2491d927d00fe0654030866f0cd617ec940917b058a0c4c5e4517ba2f608da3c1cb3d132e2f8491d8bc124fa2ed403f819501aa034c03082cb0f062fa4337866b0bf608dc3ab879d0e6202ec940c0e50cfa2f223c1cb3d17820b2c4cb8be124762ed403f819501a6018436f86e10f062f6c2bc863314261bbc37a839b179e22d45dc80e301761cac3d78791093649fe20984150d1d1e0e93e8bb500fe065406a80c700c21b7c88984a509522f5c2558031003e102c20c860b17a600fc23087830f0a1e1c3d687af0f561dec380872d0866005405d851f01fe038c06e8b7f17722d3c0c18136932f06cc0da8996a4fb034c06386e103c607a41468bc4a4f71b7c26784d3247d49e606a80d30cde19ac2fd867124e749cc11d52778c66323a93ac2c501aa034c337866b0bf619c411b9273a21a0c0a936c28d18212cf60a7814101a649cc8ed8b3d17f222d45f551db835e06d460e4b3d81a605040a7927324ea1a9c34d837f24da053c0a080d501a622d459e82c505960b4c60a8c11186e4614189866a967b01840818141032a01c48ed87570f3a1cec0a18b3d0a8e11dc612527599ea22d4618527382821a9c34d927187920dfa937c28f04ed49b60a7814101a61a9c34d8c0f116a0dfa4f4c59b13d143ee02c90faa4d70e641e9526985f21da218ac0d3018e1b840f181e90629499e2e185aaa4cb130405152638bf619ba930cca7243a318292fc66f19954976688925b89ee129292cd17d1935495e5c08c88a4ab0b341618caea4a7035406984cb099e345c69e92518c2619ba927cd3d249b18cc69241998dbe0662925c2d5194d49261f28302a48f102c922c54708bd490e630824b19c5476e06980c70dc245cc11a91db1821490626a9162a47f30a48898c248eeb1e9c3ba523da4562d3a91dc6df099a13445ed911317ad1c2e00a80bb0e161c0291cc73104ee48de3ce8762a46b06c41bb5233821248c2917d22f181148760fa921ca46301ac0d98146a45f0e64653522d895232ea914c1a100fe48a2399c73308ca1e363bc878ca457021437082a3051148a61e981690eee489e3ce8746a3d747ac05d52258e5602ea3cac39901761e540b4522399120e64657521f810e320290ec6e1010e0a841454bdf86c2101259ecbdf1679286e351869b1435486e1cc8168a42f0be43915215873209da909c5110b1e15fa906c2db07c148160408276a3ef0f341f34c818dc232028b8c7a70ec145663b1879d0e49452604280ed0556165a885d18317e532060fd82df0519249608d8121124930b63b180150f3a1c325efcbdf1772056c5894bdf82a6054458c4b3d97be30b40a78b3c970319f43354a4b8a1e159429249938e6202ea429d183231d20c619383488dff1bfc67e475b895233b237fc67319f10c561468c8e84d71d6c88582fc846708cc069831517e61bfc5fc82c704d61a9c34d824117de0ddc032838710620b8c604899317d6066c1f280e710a645bc37a84d3180a13945fe499398121b7c37a90e31809256e19383a2906301945f891ab03d24872119c6ff062a09ac418823317dd20c65fc89930dca1b848b8883112aa0f344ce895a90631b9437182b704962fda119c3150dfe1b941198831133b0e1c20049938dca1b8c043808505761faa418cbef00ca0c545f986ff17f20b1c13586e50dbe1b8c3708993133a2fac6408a1312aa20cc4188a4b17ee1d5c3a983830f3a1eac4d1870d0ebe09ec5f8828d0066078c0fa82bf01d6075c0c1809f1702129c4fb811f022e30042468014990326745f589930dfe265c0358bef062a2fcc5fc826b1902036c07081df16a602142814c81858e0f346404a4b80ca1b845254c8180ca1b8442a82fd0ed21eac3a98a4ba2e608d48ed8bf0933b264c37f8bef00ca0c545f98bf9058e09ac36f819b07ca039c4298a3f05fa45bc3b484c90b3a1eac602875309ca08ec8ce865f1811264e37f8997132606ac5f549978d4e1a6c1bf4993832a2fbc032831517e61bfc5fc82c704d61b7c353869b07ca039c4298a3f22de) (ReplayFast.packedGroup 6 0x48b418a921f2356018491f81b3180a341c9178b74a47f0b349168315243e46ac030814f17a62d3c5da922f807e47d2916d1cf09a613448bbcd3d035e06cc8bb8c36a39f4a7c20951638952326a399d1db19ea06b461846f186c2336a20ac3611799104e2098415195e06b40d88c15029e2f2220ac3150826035406980c70dbe10548ea8ccb0cd6494465b84cb24b632ea20ac315243e104c64482cd17e60e648d5819501aa034c03086df0dc202ec39587af0eba105465b91131976494466586578c66284c0f8c27d0de215ec0f84493859a0e64008801302de124c13e4415862a487c8d5841319120b340ca806101761cb43d5878701aa031c36f8cc7082a118420584112459105606a80d30bf617f492f4413862a487c8d5819501aa034c209866f0cd617ec3098671082a0b1c32b81ab035e1ccc3778315243e46ac163819500c202ec39587af0e8203545fe8d17192e2f5c1cc810302de45b42bc829314ea3442399c0d5018e1b7c3998d17099a4972399c0d5018e1b7c26884cb24b6349232bc415058e035406984130cd60c5433786130bf6195c90f91ab032a031c36f8c250dde132c92d8c288ddf01848e7441588260c5406a80d30cde184c2fd8657243e46ac0ca806123b610546088c1d184a30c416181b109a22ee405d85470e65105632b91db08260c5406a80d30cde184c2fd921f2356065403081ab035a2f3c8b58ce919ea151c268871308c9104e32b8315243e46ac0ca8061000e45ac2098415062a487c003916b0cae46ac0ca80610dca1b848b1922101761bbc3968beb182210143d5839913de1e1c319927aa443133c91046ef835e195c18a8007243e45ac20a91632356065403080bb0e521eb43b286f5193e336c12586ef18b1458e18a921f235606540308c37194e06bc69e916301761ca43d6876524861bbe14882fc882b0c5490f800722d6195c8d5819501aa031c03086df082a1bbc6048c37245e06ac0d78be91a7a040c8b180bb0e561cb43d787ab0e821e1c0b785791a5a444c25492471a3d1bbe03083150cae001c90f916b082a46ac0ca86ef247e18cc91080bb0e5a1eac3c3927ba442035406380610dbe1bd432c92a7035e30a488984a924f63092953c0d5018e018436f8d25222612a468b927b88161182910c6df24f6135491046efa35608cc377923f9822269e0d786f5193d1bbe0ca86df07321bc437a86ef134e1d743d7872b017649ec910c4d3035e472252ad1131a49269e37186e104f60bdc3408a248ddf1b7c3708a13099e15ec05d872b0f5e1d7413e81f183e207bc3474415a43e46ac0ca8413a3b630745fc8cfd191e33d40d59297179e02ec081872b0f5e1d043c889070c6615e424d841302de1054377839b0d1d241e0ca92970dbe33b48898ce90eb7151c05646ff862a487c64791ab01aa031c03086df007a079c00a8279081618cc3ad4657862a0354069923f0cd6001c483865707ca1bfa32bd23f062a0354069866b000e1b940dc8405120e269c90f916b2356065403086df0dc61b8452a86571812329c917895113d627bc15d916f092245f46964657862a487c8d5819500c2195a52ac315243e46ac0ca806119fa195e32b916e934f0354069866b0dfe0bdc06a80d30cd60c5490f86e1134e27bc91782452441269e06a80d30cd60c5490f8651194e0a4492149078dca06e418a80d501a648fc3358007080a487c3708907134e27c452a8271194e323c952c6f5193e4a8e0d991df829e2f124d3d21f07ca477c6474907862a487c06a80d3247e19ac003916b0dca06e4202819500c21b8c95183e5134e2fe40458175031e0aec48352a3a3561b8418089f114aa196c9178cfc934f03541f28cfd2546133c26989a6a5470c5490f91ab032a01848b6523f8dc648fc34051cba396347c2658d2ca54333d40d98bcea5371ca405d5291a2fa33b291fc31501aa034c91dc2450cdd25461f2839912a145ae92a82c7191d265e05d916d0e521eb43b29249191e0a446244783a2d602ea18ac19501aa034c03089970f0606c40d5923b0cd619c4948831517de303c6368c7d033201fc07180bb0e521eb43b2923f2492319a91fc0d501a62e0491d431581a648ec3c181ab132e031c03086e1062a48fc61880e3253e330c1f2927503c607a494d529f81aa034c5c0529b851a327a91fd29101aa034c91d866f0bf61e0c0d58195018e018436f86e1247e2fac07191c324da0a3401981e3095245ec0418c00a4db46ac5f881e922f5470e36f84cd09a2470a91fd29101aa034c91d866f0bf619ac3c181ab032a018436f807f253649b494e917b099a134491f529d81ca19f460a526d81a6031c37081e303d249b294dc07f062a4a4406a80d3247619bc2fd866b032a031c03086df0d461a6c37080e30c36115c889929b03c607a41468737099a342a94dc67122f608dc266874f0f5a19f43b2924919754a6605d83e522d745ac1814315a5220354069923b0cde17ec3c181ab0362265c0ca806117f2307418a8cf500fe038c8bd92978dbe13342688ced252b444c674529181aa034c91d866b0f0606c406386e1252a0b4416282cb191e4a44657529581aa034c91d866b0f0606c406386e118da0b341638c6318ce4a461898288a4771e0c0d8923b250f4a1c16982d518d94a1e64282d119f948ee91d8783035606c44cb819501a6)))) (q (q (ReplayFast.packedGroup 6 0x25fc3af87ab0e092dfe39b84cf194d125e39981b3036a0c5490f922f092e2d66925925c892f1ccc0da81b3245e058c0b8815f08260c5490f91ab032a030406380610dbe02ec39587af0e821d743c89245134e444c5ac8c3723b630a42498633092e09ec255808d051e029c5aa4b5982c605c40d98413062a487c8d5817302ea053c5bf8b4f22922d624d3c171184a05cc0ba8b9f16da452462e89a7189d491618a921f191e49ec653522f82be0c5406a80d324a22ef2399c733245e2f840a78c30a45f1ccc36f857922c2444c614922d829e2f6a8b0c15f177b30940a78bd6920f05d453a4733862a104c0af8ba9243e10548d5819500c21b7c0d8865707320b3405d89070e561ebc3a0875d239e05a4007827d0e66345c69e911324991cce0af87329753035406986df1702490468b925314a9241e0b88315243e057c20a81b10cae0b341cc91ab032a018436f80bb0e561ebc3ae91cf120e345c69e8c31222605cc0ba8d2517522dd43198c5d051e09ea483c6570e6715e437a86ff8dbe458232bc6df19d233d4889857919d9105639b8579193d057e18a921f2356065403091cf245a057c6048bf1177a0b3c05d415f8cae473c18a921f0dbe1b8420a815f0e66284c48381b5191e33f437f8bd38c6633b2483c6df082a057c37087331426241c8e784570d461a6c0db914f0cb218545084733920e195c39981b523b6053c5e74733882a241c91691cf062a487c8d5819500c21ccc92780ba8e672f4c20ac9070cae473c18a921f0dbe06e40d68733191e33f437f8bcf0a8e33b431985791565057e0af89070cae48b48e78315243e46ac0ca8061248a105405d925f0dbe06dc917914e882b241c32b8315243e46ac0ca872b0f5e1d040b58103082a2f3a922c9070cae48b48e78315243e46ac0ca8061248a02ec927925f836a497664782cf19f9493e18a921f036e453c16791dfa3be3042922c65717a616340da91db238f053c9504bd3920e0c540db83611832053c48380d5018e1b7c5f0857917b612a4923841917a5241e32b922d239e0c5490f91ab032a01840a081b12542323c67e82cf01761cac3d787910dfe471c67646ff862a487c8d5922d032a018432b91cf19fa323c16780bb01aa031c36f84a9248e1064673415f8cae473c18a921f23561b7c0b1815f0dfe06e40d581ad0e662f3c6478cfd0a8e0b3c5598633120d48be1678bc5193e151c32e8ab28dff1bfc0d8831506c22f3660c814f17991bfe0b88657245a473c2098315243e46ac0ca8061191e33f460e82cf02e605d405d8b9916d21cac8a48c5d0f5e312414787010eba1bfa5ded1cf01aa031c36f92ad0952491c20c8bfa971312ac2524b59978a2d3c5de8c5d134f079c9374657862a487c8e789a7239e48bc9568315243e46ac916819500c2492c05d872b0f5e1d741cc8b5904ee0a3c32b4b59a39e0c5490f91ab245a0654030924b01761ca43d68715000601d232bc657239e48bc9568399062a487c8d5922d032a01848e7924b01761cac3d787410e521eb438a84130182092403a8001007200f40b48c0b17122d628bbc06124b9195e8e7922f255a0e6418a921f235648b40ca8061249602ec39687ab0f0e1cac3d787910eba1d0406080c7035606bc32b91771a0e2f8469e8d25081e040c319816904f6125c0b8828f095602340538b74a2ef018437a8d0d1a5a2fa420792448caf06bc0d591cf245e4ab41cc8315243e46ac916819500c2492c05d872b0f5e1d043808657006e016c02e805722ee1bd46968be918c2104408181e7002945de5f08ba916ea040c0bb81688caf06bc8e7922f255a0e6418a921f235648b40ca8061249602ec39587af0f221d743a0865703c609f492792a708224a8a32bc1af239e48bc95683990cae0c5490f91ab245a0654030924b01761cac3d78741019a031c01a80fd02de4a948e7922f255a0e640ca8315243e46ac9168061249602ec39587af0e82033432b80c7006a03f40b4817124ca1e443ae91771a4a2dd420892ae8caf473c91792ad062a487c8d5922d032a018492580bb0e561ebc3c8875d0e82115c35186a5003e102c214925f07324a9c8bb8657035606bc5f08d25020618cc0f8816e8caf0e6418a921f2356065403080bb0e561ebc3ae86df0dc24ac40d986571a494ac61cc8315243e46ac0ca806101761cac3d7875d0dbe1b84958865717b54ac61cc8315243e46ac0ca806101761cac3d787910eba1d04081816902e249940a78b5518524abe319827b011a125a953c3990dbe1b8495381ab0dea2fa469685470af22802956c315243e4aae11991a918114a9e1e48195254e05c493292a902ea2cf461b52a996e22dec2bc849b8c66126a932c0c1018e4992953c39902da4a962bc92a38dea34b292fc315243e473c4d3cca7134e497a94fc315243e4a8a93dc315243e497e9528c10a4970b34925522fa45a473c18a921f2356065406a80c700c21b7c25284a9096a45f4255922f194e324c16a925da48e02ea917c40b003e00c491691cf062a487c8d5819500c20b3405d922f24b7491c37a8d0ca48f1ca43d6871500c24802917c315243e46ac916819500c20b3405d87290f5a1c5491781af247f4804683522f862a487c8d5922d032a018416680bb0e521eb43bd871f0dca063c9178c2116aa00fc21980910a3e04dc5c2522f859a) (q (ReplayFast.packedGroup 6 0x1bba1cdc5790dbe1b841cc839b004a008401380cf01a20a348b1416780d6059c13991b519e909ce0af86e50dc61b841cc8c9f010e0b8c144828d03ea1374506416780d6057c03086df0dc215e41cd81670cae0ba41f0836d07c613745cf866b0cde444c338867d0bf631dc65d80e5058a49ca0b3c06b073615e40b3816302ca01fc03086df08ae13445cc84dd173e2cf467680dd0072022425284a90956102c04887230e421eac3d787050e56005413980ba973f1374351869b05d219bc1b6861a973301ac0af86df09ba0c5464d8c8f01121294174866b082b13fc06c439b8af2057c37286e30dc20e641cd8415010e0b8c144828d03ea104c68884d9141b19ac06c867d120f03bc15f44138dc2021c171828d00661b7c27184a887370e642bc816302ca01fc0af80610dbe115c268839b01f2137418a8c9b134e022425280dd007203642558091058247aa1cdc4d108ae15e403f80610dbe137418a8c9b1822269c04484a501c600e425591f505820b1c92b431589ba1a8c34d808719020b8c8cb415f81a603540af80e501ba0c545f98b5322fa2e04956431582be0374072831501aa034c36f86e1073606b40d7841314ea241c4bf8b99141a33d46928d3d073248f2506cb99120e057c06e80d5082629d41cd81ad0dbe1b845cf8a13141a1bd45e94a0d920e1b8436f8b9f01a6035418a815f01ca104c4bf839b03562fa450085410b2634dc2e48a0c973f2e6406980d5062a057c072841312fe241c06e8a75073606b40d586df07322f3c67e8ced0c662e7c9058cf0973f0e6c0d6841317320e6423b8ce89733034c06a831502be0394209897f073606bc0d689f7a43e476a4bfc66b24a219f465b490782be037406a841314ea0e6c0d781ad01ca034c32b8907173e471c209839b035e057c06e81ab13ee15e468b847702a634c2483c9070cd5104e1cd81af035a06ac0af80dd062a487c36f86e112fe104c8ed8ba90732284c5008bb90c662e645a74bb99a7a151c5f44ba98dbe33d45e78cfd16d2151c8be8bd31565104e4bf839b035e06b40af80dd01ca2cf45cc8b4f0af2104c6614b99a51e1bd45bfd17d16e92d3e8e38d2c88270c5490f815f01ba0e6c0d789a7035a2cf41cc81ab13ee040c4bf80b1235610442bc8d3d0c66104c1248c58967b33d45b48579252127de8d6917d169d269e64f8b5f0af249624bfc39b035e06ac0d6815f01ca0c5490f80d501a61b7c370866b250225fc33e92231986151c500497f82be039406a80d30cd60e6c0d780dd120f19f45b18cc322fa4a3224bc67d19110e6e0af80e3062a0e6c1b08c188737057c07180dd16aa45f46148315243e30441cd8c370c661b7c3708c1d092e0e642078a131842123426089f6892f057c07180dd16aa45f46148315243e30441cd8c370c66039460a80b12356307459e8399186206cc5dc810308260924605441380c200f40f38c2d04f90e6e0af80e301aa034c94e866a82bf0c5406a80d30dbe057c1cd8bfd22264944956439b82be104c18a921f2356065406a80d300c2125c48381ab035a06bc5bf8ba901761cac3d787410eba1e444d392510dbe269c88991db12fe4884081816f07320e6c67a8ced24fa126a4bfcbe912fe33f24d3cbd7192e33a44bfc103073205ba483c49702be0c5490f91ab032a035406980610dbe1b845cc81b503662dfc8e78907189e444c5e6897f0e821ebc39580bb22c21e5c1cc8a13029e196c61b497f82d605b40818399179d241e8e78b99036606d424b815f062a487c8d5819501aa018436f86e12332269c483911322c21e5c0818399142605bc32d8743186e1bfc3d5817509161c145bd89f512fe490a483cc25120e472a4d3d199239e034c06a831502be2e640da8b7f0366125c209921f2356065406080610dbe02ec39587af0e821d743c89167134e444c910810302de0e640a78c1ca4432f3c5ed84930935269e6748399134d46668e78b99179b06d49224b99862a487c5cc91cf01a603540af8b7f229e0b3c8cc4b99a39e0c54209815f1752125c90f91ab032a018405d8b9906c206c45e64b998e561ebc3c8875d0e8246ac0ca86df173205b40b5801123b60e646748cfd2226126c6764b99832a030406386df02e2476c8b3922119d23074889817302ea33b45cc8b690c66014c24c84ab0145488636f86e10732269c509911324371bd49265167986e33f48b38399051e05bc0078276a3b7323c64f87338dea329a24bc15f08260c5490f91ab032a035406980610dbe125c0d681af0cae2dfc20a8ba901761cac3d7875d239e1ccc8898b9f03e2471e37a8d2483e30e6431981f0a35b2f842bc8bda973f34f42bc86fe8e67093c669449782be0c5406a80d30dbe1ccc0da81b316fe125c627911324a245840a78b9ea2c32fa42678bda989f06cc8b04b7f96fe0b341678ce924a233f25bfd21f191e325c928924a892f125c39981b3036a057c18a921f2356065406a80d300c21b7c05d872b0f5e1d043ae8b7f2226494462791c702d2003c081827d235a2fa28e3c733189e06d42c68399238e3072627c315243e4a7c6084b7f97ae325c67481032435125e39981b3092e473c5bf8b9fa44230da5bfc315243e057c5bf841323560354060806102ea2e7c2678a7524592e7e0ba80b902c2058c37086ff22ce2dec2488489051e0aac4fb827b18c2) (ReplayFast.packedGroup 6 0x31f2399c165000e02ac0af86e105b61db41f041f180fe057c03086e1010e3204170918518fa0a341f0828f05a6078c1f182350eae1d3c3ce87ad0e621d9405d82fd032e330c8c18c3082c305940038d3d099e01fc03081a105aa02ec39587af0eba058490f81f1193d05860b280071a7a133c03f81a100c20b5405d872b0f5e1d7463e8161193e18cc1cc81e904f905860038c7d02ca34f4267807f0342018416a80bb02c2330c39986731a7518c6318868e8e67021c16a80bb0e5a1eac3a986e10caf45b4147828b03c608d20b0c0870e561ebc38087290f5a1c7c003807f00c21b8416b922b05120a345ba828f03c600e45eb808f091a058400a400782ca057c5e687330cae2d1462980dd167a0b9445a800698a71ccc0b28bcd0cae2d145e982cf011249040d1807f00c21b7c05d87290f5a1c7c6298007195e324c59e4b8985262e22629cbcd0cae2f860af82d911692d160d1807f168a0b646298b4505b233c25a2cbe102be022403680db16892f865f08cf18dea4904166806101761ca43d6871f1996022436f928f19270a4c26b8b8997122f5a32bcbcd02ca324c678865701ba2cf416d8c528caf05945e68c9319e2022436f80d70952102c1609241034601fc03080bb0e5a1eac3c391c502ca2f4c0308657250631b2678c0890dbe035c254840b0582444c92081a300fe018467880bb01ba1bd49474cf18dea1cb43d587872482018468f859b08bd324e5e6815f192622d46294c938e66059464986df179a444c6788cfd248201fc0d18bd3059e018405d872d0f561d4c11e80ab18d933f60558ce899e32f845e648b581121b7c45a4c9382ca2f3439981a300fe0e6437a8c9301ba4a3a649cc8503d20b3436f80892482018405d87290e561eb43d787150eba09dc5f08ccb17d20a4c20c8b7b097a129a5f0c6df0112057c45ac4d701f622d42544b998c063502399c1650e662e6490f8c8f000e0db48c191de973305943998bd32482068c03f8b9917c20b0417082d70cae31b4657860b189f03943774be197322f3436f80890dc22f824a1c6510ca625140b1894297a7453c67e4b9982ca329c63182d317311cce5e68bd301ae0b0439982d7189e314e8be8ba8989f059436f8bcd011212a420c9241034601fc030925b017530b63058d0a97d301849008d0c8e6705943994bd3979a059492081a300fe018436f89a717a6487c92580bb0b5e491c64949a78112057c37080db01ba269c146802516892f4e0b283c9250e2f3492081a300fe018405d87290f5a1c7c37a8bd297c30a3401984d709512f5e01c809297a7022403f86df0dc2329c144828d051e00cc0fa84a718c212ac25c803d01262dea5e6c579179a2f5c2bc816525452f360b285791a5a2f3464d82cf2482068c03f806117a602ec07180e5185232ec8c186f519d92f4e0b285791a5a2f3464d82cf0e5a1eac3a992a319da125c5e98c76979b05942bc8d2d2482068c03f8bcd01ca037465d922b16e12f5e8ee8cec97a7001c1b69183235a053c6144bcd80c21b840438c81051a31dc0fa82d318a602ec01e9288892f01848b9416580fe057c03086df02ca125c5e6808909c6104c2548c9f0832341c01f917d16ea03745e782c105ba0b9c6618c7d052607a413b807505f21d7a5e7c08909c61b7c254802707370e6c3354bcd892e059403f80611a4a2f3416082dd05ce0ba41718cc318fa33d464f80e503d206845e78d1717a612449034bd380c202ec39487ad08e21c5491f4bcf899645ec3018d3a979b137424b8d2502ca01fc0af80710cd619f46618273193e2f340d091b119ea0d8c1b68264979b0b0c072866f0bf601845dc8d1724a231f40f48af922f61d4c24887ab0ebe09f25dcc0e509961bba5cfc303221a45ca506d1b523611db61f98cda892f125c17182e705ba0b0406b80c90af2068c03f86df141a444c252917d0952102c5cc8ba909ee018433285fb173e1db46394b9f80c213448f78b9e9753039406e8b62973f01843c38460973315e40d1807f00c2269c39b80dd007213449454a0d85c60b9c16e82c100c2326c65d8c7701ca07a469489071a2211c467f803f00ea1c543d6874f0469241e07284d10c061bba3b6c1e90cca17ec2ce917a892f15e40d1807f02be0184370849709ba19ac33786710cfa17ec139890719da326c65d83e101ca0b0c1f183030ed21db43d5879d0ea61cc457c80bb18ee13449288d10920f1b7c48344978af205940af86df09ba19ac337867d0bf609cc24b8721120f0224254802707351c860af84dd0cd619f41398721120e0364036806f2339241e65d86e50dc61b8448344978af2068c03f8737134e125c26880dd058e1bba139c6e1010e0a340128272920f02145b882bb05261f5a390ccbb19360f2437286e30dc203e40778c29080a10565b882bb052625421cdc6df0112105425242738dca1b8c370808705120a3406c81f5120d059e07e814682cb059c0b2839b019e0ba41398cf487372f841cd8cf5029e30c48c08cda87371b841cc8273193e0094010828c82cb058c0b2807f00c20e6c39082c105ba0ba41718b3d191e4a5c65780dd00720a4c8f5808e8e4313740af86df0cd61c8404484a5095213fc45ac02701b11c8626e866f0bf619ac33e839b0af2059c0b2807f235a33b465d80e5029e30a445a921f24a2326c68882c309a2))) (q (ReplayFast.packedGroup 6 0x1bd4916463589b233a2083c4dd09b2347a082c307243e001c0af86df020a19745c0914f0c6a041c2da86f08cbb0414183921f000e13748a78635020e136c37846318c6202ea31ac105060e057c16c836d243e001c03f8061178a22d41678bdb017647a4318d1ef0e55041e03f86df0206151c559865d0159041618382d9243e001c03f815f00c204145c08b5901761cac3d78791020e48ac03f8061060e487c16c810517022d6405d806d000e057c36f86e10c6216be1cc882318590416183921f00fe018408284dd16b202ec2d784db19e916be39587af0f221374183921f09b620ba082c30705b2487c003807f02be018426e8b5901761cac3d78791020a041e6478bd3116a47a4676410580fe018405d872b0f5e1d0400386df0dc218c41cc8a1322ee05bc37a86f31a1a041c08285af254618d434746318dea2dfa1cbc3970c6148f64c48ceca45f487c003815f0dbe16d4916c6df0dc2345c64f8d3d22260e6491e8d24a4571cac3d78791060e487c0af86df244316d4417c00700fe34f464f882f1a4a47a6208849a8de31bc464f4a558342068c67a430782be0c1c52a849305b6453c92084cf116a472c2728d2494ab0c1c37082db02be0f841f99169000e1b7c52a91e901f622d45c080d918ee453c04388b90c66318a8f4c307000e29545c0914f0dc20b6c0af83e107e645a436f91e919a6444c07d8cd701b2021c45c8633191947a652a83070dc20b6c0af83e107e645a400386df0d461a6c22b8cfd229e187c30588b3185b03ec06c4a55860e460c61684db14a930b618386e105b6057c1f083f3185a13646694c1982be0b6c37083e107e6460c60c4c2d89ba0c1c8a786e105b6057c1f083f318d601fc03082d3185929560d1819718610c661659172860f001c0af86df063203ec52a84c917021e5c183929494ab0c640af86df14aa2f3467a4a55863203ec003807f02be018436f86e1034629545c0928717a602ec39587af0f220c1c674806f222633b44c480d905ae49fc64749898dbe021c93b88b8860f2f4c63686df0d461a6c37084570c16187c45788b315c2284406c865105ae2b8c647830704e2262252ac31918da01fc03084d709b213746768ce9250e2f4c208860b23d10c660af86df063213242da8a54a3cb1b7c264815f0b62472c649c0891925295636f8493248234f426984cf14aa4712249c4c917010c665eb91e51702482c0d0807f00c247945c092870176001c36f86e10632115c889849324420e6490d8a12a44301bc0af86ff8dea327c302c0fb23c5124e0d0807f00c202ec39587af0f221d743a080070dbe1b845bf86ff01f60e640f48493092a208c0b68277095602340b8828f014e2dea18cc00702be1b7c351869b0dc2187c8e286050c1622bc5708a1107321bd43288c9f06322b8a302c72b0f5e1d040d0800700fe1b7c3708d3d16fe0e640b78a110de6041c08286050d1d2e0616e8b80a3cb137494391e509b247128f2c6a30d36115c30f91e5241731f437a8c84a3cb068403f806101761cb43d5875301ae032c00386df0dc2482c3058a1107321bd48f28c9ea417068403f806101761cac3d78741000e1b7c3708d3d16fe135c9518399240f284c8fac16f0c6a1bcc08381050d1d47be3d78790a3c7021c16b80d8894b0224252431985ae0c628e7c06101761ca43d6871500ea000c8bd43198dc2021c144831901b1471e1ff81d6a38b345c37a8d1ea373318c3998b5aa36b2e6464251b196d21ccc64751ad97a60ba40af86e107c21b7c37290e32371466636f9198a32f1a8c34d82c1232d001605d87290e5a1eb43d587150f0e001422f5199a1c630728b3c19713320db460e51638dbe438a8b0c6df095302242545155a2d20362510c6710ca625163708945144130962728c24a21b01b416c80d899bf1b7c66f4d318dbe438c608873316a934a6653873316f533f6351869b19f9348e17392509a0f0f944f74cff8dbe057c26485b10996438c2e18c2902b6348a002c00500e933f616e919699e3022436f84e102be16c4649c4f5094932060af8b66800f2f5c0034c7382be1b7c8aa8c7298a7021c39487ad0e2a0184370828d03ea4a4c61c4be183c645ea50fc061143d2f5e0af91e2979b136c2da4b7f8e5a1eac3a98ca7010e320464283c9250e01849308b4583ca08d259ec45709960c5464d4a0d858e0b4463349a785c609ca0f8c6df02be05820b2c6df02c313a42da40078dbe059400381612226345c0f889a7105e33d450686f19a7a1bc416784d300fe01840f48a1f8c1645ea417c9a700fe068441749a781ba2dfa417cd3d059e1b7c8898d1709a6022403080bb0e521eb438f882f198645f426b8b8916e920be36f91131a7a345c26982cf00c202ec39687ab0ea62f8469e82cf1a2e018411e8c7c83e305940038d3d0dbe05848898d1709a6022403f8c9f190231f4169860b134e07c467a81a1105d269e0038c9f02c203944d382d7198520be36f91130dde345a0b0c165000e34f403f815f0d461a6c3708d2502c2036c07180e501ba30c46618b752306021467a8733193e18cc1cc882f167a0b6406c84d91a2e185469d85fd143d2cf60728cc301ba2dd43998c9f016234f463e81e904fa1d7c3d58753167a17fc69d4b3d8162018457c476d8c16287a399c2d7245505860038d2502c21ccc67a46f18de2) (q (ReplayFast.packedGroup 6 0x7c41cc86e1000e1b7c00885a114011bc63ce81d70e8e05c40b6465d893607c400884c902be1b7c26584d10cba33d46768c930b61197600884d10996041400383990cba33c467f465d84d21b9436f86e30dc234948be82bb16ea195e149895289370414008815f093632dc68d84cd09ca330a24dc011020a132c2688cbb19e2330a0f8c0110992057c0f892410936134c26786f10dbe472224dc15f0dbe34f42d890e30b8630dc0ad8d368933475466541f1802204140af830709321cdc26681f1193d12662688b3d19e2327a183c4c9134d09ce4d38c888023041400880ab00220ba426e866f048a0044174810502be1b8418382730586126426e866b0ce20f841f1864d079201fc03091ad18fa068c3c14499860e09cc161815f00221b8424bc2e907c20f8c03091730e9e1eb43b283030ce21374335427382be0044174810500c213745e78273092e49441b68b670e7a325a24bc30702be041400882e909ba09cc33785fb179e326c32683c900fe0184351869b18c646b430d91471a1647cc8d94011860e0414003807f02be018436f8a55092e487c8b580bb0e561ebc3a0875d0f22195c32e882f12fe2f4c674911319da2624319849b0932004400984ab02d609e40b8828f05262da407780a692ff041c8b58a5500fe1b7c37083991426208c0b7816d001e03fc0b88277051e0a4c1488a7512fe1bd4319922d09ca3442417c65d0cae295403f8061060e041424b921f22d602ec39587af0f221ca43d6871f000e1b7c4178bd323d233b4044917d09ae2e245b4482f8cba195c52a807f00c20c1c0828497243e45ac05d872b0f5e1e443ae8741000e057c36f86e10732208c0b7816d0022003c07f817104ee0a3c1498291105e25fc37a922092ff2ec45bd8c6100b22b8a417c6e10dbe001c1cc882300fe031426d84d7105e4aa437a80a117620164630465d8cae125c90f800702be1b7c6538c8f12fe041c2da865c92ff25fc24b865702be487c36f85b523b525fe24b921f191e195c6538a5500fe0184183810522d602ec39587af0f22136c37a882e8caf295403f8061060e041424b921f22d602ec39587af0eba1d04173865712fe13743378d230bf61bbc674497f85ce01b4003807f02be1b7c3708399104605bc0078277052613745e7866f01b21c842fd80ef1a462ee45b6465785ce487c26e866f1a4617ec3778c96892f195c52a807f00c2125c94380bb0e521eb438a8bc50cae125c5ad8c8518e625fa5adca55092e4a1c03f806101761ca43d687151a1a01d232bca5500fe018424b928701761cb43d587530e561ebc3ae87410e521eb438a830708ae195c5ad839918da08f45e94b5b8d361a8c30f800700fe1b7c3708a13104605bc0b68a11001e03fc0b8865904ee2ec45f4828f0526016c5bd8ae381de028232bc69b092e1a8c22b861f250e2954183800700fe018436f86e10cae31b46478bd3010e182c570917b03c61944387c28b051e45b232bc49714aa01fc03092870176195c6428c630e1e32044bfc6f518f91c3e06b8c528caf125c52a807f00c24a1c05d872d0f561d4c18386e112fe1c3c0438ae30ce2195a571c69b0d46115c30f80070dbe2b8c3058bbd0b5d2b8e03f8307190234f44838d408e1f115c3878ca692ff125c52a807f00c24a1c05d872b0f5e1e4437080cb01ae136c571897f05192b8e6539285105d125e52a810500fe018424b8ae324aa02ec39487ad0e2a2d6c5e2cce908e248046734b5b80fe018405d872b0f5e1d743a08307000e1b7c3708399104605bc0b6800f02e209dc147829305222d6c03091a095c71374082815f15c6269c6474ae394aa13741838105058e2f145714a558342065c8cc8a54892f2f5c0829255060e001c03f80610dbe1b8405d872b0f5e1d043ae849718da0e64411816f02da003c0b88277051e0a4c1488b5b96b647fc61c44978e5a1eac3a9849697af115c26e8315232e323c0d08ae292ff078c8a84307820a0c1c4bf80aa84e70b84139497f860e0f24082807f02be018432684dd05d209cc3378c890bf62f5c4bf8c67235a0b2c8fd8cc297af0ba426e866f0d461a6c22b861b06c232aa183c105060e2f5c5bf4307820a32bc0d09163243e0c1a8b1c10509ba32bc0d0800700fe057c03086df0dc2283405d872b0f5e1d048b18d1b134e32046449223240e330a8b1c105195e068422b8315060f0c1c6444d1b8dbe474a686c00322a12f261448c8e978b057c4d34bbd8ca22b825bfccaf16b3332c37a8cc2860f01fc030810524aa02ec39587af0e8209a4003815f0dbe1b84911882102de03f4081830695c701fc03080bb0e5a1eac3a987290f5a1c546318075000608d239ec457193e326c5e284111a36151c39e878d08bd16be36f8ae70cb22b8a183c14717910416003815f0dbe0bb4183806d243e0b6408284c90b5e25fc5ac8bd301f6036432d88b896b34904003815f245a1bc627291e48b5f132416c8457116a2e048e54105860e04140d091672306458c52a4105860e0b6490f806d05da001c0af86e50dbe04142d7918306da1bc44bf914f23be03ec45a80d9010a22e40c786330f8230a40ba8b708de313645de45af820a0c1c16c921f00da0bb4003815f020e25fc379922f0b5e1bc2379cbd301f622d491e80d88b5f1b7c37085ae8de34a14653410789b6137408386350cbb) (ReplayFast.packedGroup 6 0x1bfe37286e305761b7c3708b6316ea15e44a9860704b21bce353869b06ed126607480690dca340c8e6818c83e306ac1bf410789321a9c34d837f016207c408381b308f2196a31ac0651a1507c60f88499800e12620f8c69b0d4e0dfc34d810701aa33f435381b303e2196a083c107000e18d2378c0fb09b20362139c51121b1041e3708107010e0b5c146802504e61b6607d865d89b60362139c0b104e6196e0038b490dea2d0231ac273165d1266597825b1999041e05881072555125e18480d8865b0c2c06c41078162041c139832c87372884512432d800e1b7c351869b0dc22c845978b3916920e643198a1321ca139430f876d166909ce353869b03e3096c1bb415f8eba1d042bc800716422cbc0f4839923ea09f2083c0071646096c64640b584ee003c0f4816f18ee15e463e40119436199a003c0110736041c0f8832d015e02d4008800702be01843708bef17e609cc043918505c20a3414783e103c64652139c007065a02bc05a801102be1b84139849717e1104e2748cfc865b00441cd832d020f07c4008800717de2fcc162810701550cb6008832d07370d840038bf6865b0cb407280e30022001c8858bea865b0e6c370801102be0b041f0800717de0b141968bf2873707c400883c9000e2fcc6008bef0736133426791ad18090e6e0038c010106004403080bb0e321cb48cf8bf083e30044003815f0dc20b6c19683e08023001c5fc81f1000e057c36f8499082601b490f848b0736004436f9113000e2ff431a800702be018436f8bf3176a46ac60480e509a602ec39687ab0f0e135c8b0840b08be151c2da8c048c6b057c26b91610062051a1cdc06d09c60b9c1cd44138dbe1264003815f082600468c6801088271b7c24c9113000e2ff40f88499141a041c243800700c230245f98bef2346134c07291cf235e002c11b41078dbe444c003806109c6104c8b0841917f62fcc5fe8bef17e200fc07280750e2a1eb43a7810715f1126624c865b09324a1c0f88635000e057c604827317e630045fe8bef0106133c32e84e5002119760728087000e08cc03086e101761cb43d587531a1608d432781e30e1d18d624c86350cb7487c1394635893207c494384572396001c36f8c0918022fbc31a860b0106001c6278bf28933001c26e84990cb6348c5fe465b83e21374506800702be1b7c6008bef0b6a001c0af89a717e2020c5f980e500c2004460291c32341126626e81f1000e1b7c5f98c01058e020c24c82e70cde17ec5dc8635833600448718bea893307c40038bf302be1b7c2da800717de020c1638011180a241c603448ba4aa45ac64441f1800e2fe40f8815f0dbe16d4058800718121bd46024273800e4aaa0f8c1f101ae02c490f80070466057c60488b5235107c600384db03e213645fe41f181ae057c45a8007002202c494384c901ae032c00382330dc230245f78c012352020c399828d16a6078c06e8a1e83331a9c34d824f06f1041e3018c06820b462c38a40b189ba2e02008c1a91809001e0af801101b6038c072800701622ea460a808501560ba426e918122a902c6003801101c63062003c01101ca038c0588199020a057c00380b10dbe1a8c34d810700da0b6445a81f117a61bcc67684d90c6a18cc67c86150bfa2b820f8c15f000e004408382d9116a041406d86df0dc20e645098823221a136c90d815f000e004405880db020e1b8436f8823221a136434986a30d361b8c124824f0be6350430a86d9141e28443118a16820f04140af80070022037405880db0dbe1a8c34d810716d22f4c042917d19da18cc45b81f109b203641858ae70ca623d20f8cc6d17a61b7c351869b0c3e33a43058ae0820f04141348007002202c407186df0dc20e6450981f108ae444c08386f50c6648b48718c28820f1b7c0af801101b61b8400381050732208c41080b101ca09a408380d9061619e450a41f18dc21b7c0038105073202c450986a30d36187c5088659190a2e6468f41078dc21b7c50986a30d361364083861f142219648da41058022039405880e3020a066666f8b7e820b004406e80b101c634c48d889f7002203748dc80e31a6202c4694815f000e04140cc91c500de1bfa0ccc6df0d461a6c22b860b0c3e22bc37f4105800e02c4351869b09b2187c8e2860b0dbe2b8432884f10b5d02c60af84dd170200440728273195e0e6437080070dbe036c5d48085104203641738c6701c6305405780b100fe0184353869b06ee45cc1c386f10ead004608281f1015607c400884c9020a057c370864d05d20f84337866b07c619c42458bcf048a0f2405c91ad0932126c0cc8c7c893701845cf449999761334661448b85d219341e4815f060e2f3c64d84cd235a327a0f8c011020a001c37286df0dc207c424592410932126c1cc8a130cb634f48718405186e13fe1f289ea8937004424592410dbe1e5c67a911323c9122e0f880110992057c24d806d1a460b9c5e7848b19d2132c676448b899219ac0af8bcf000e1b7c37083990e42284c411848b01b213fc4fa449b802213240af86df09364a5c2da8cf48937197424d81f1020a001c0af86e50dbe1b841cc873721c610144f583e518491cde39b81f1093600441cc86e1000e1b7c63e80b7017201fc0af80610d4e1a6c1bb9173070e1d5c4f5879d07ca1d1c618816d01f21cf60b881d68e6f))))) (q (q (q (ReplayFast.packedGroup 6 0x338a0b2c98b04f902d636f816521c6059405a810717f2301413b86f5181109de13b84dd000e2c5437f847901a6467213bcbef180a001c58a86e50d261a8c34d86e30802096423f8bed17f617dc2418c03180e11e42f38bfd0c36180c29e8ac282cb02d45f780651802020c0838bf9141a2fcc11986e117d6066c1f280e702ca09dc9558c09010e133c05d87290f5a1d948b79249051e193c5f0828a84ef039c5fc83e517de019413b84cb17fa49e4272427781061bcc073819b00ca4a620b2c107016a2fe45f78a0d17e62fac0738c010106066c0328c05238602ec39487ad0eca49243388165181219cc603416580ca1374335866505c617ec93640b5820e1b7c05a8ced04ee438c32b8315035e059218accf50af233340038b2f0d261a8c371825908fe339c2fb8315189232bc37286df0dc6323c15b8291130e179c67c4277816a041c6768c1d04ee1e5c5e98caf01ce065c63682c500ca01fc67c85ff1a15195e67a857917a632bc351869b0dc61a0430b8cf90ce616ba13bcccd195e30740738c6d058a01940038b2f0dc209dc27482591892079432b867116ce031c069866f0bf608dc3a787ad0eca0bfc147829117911c3e171866e8caf13a436f86568de713a436f86710caf19ac06985b484ef30740cb8007165e01fc67a84cd04ee0c5623c831484ef001c59784dd195e039c03282c501761cb43d58753191e09dc12c899684ef0b1403286710cca17ec57c40b58dbe09dc87180b482cf15ec34740b5816a2d3c32b8277016a041c0b38b590dea31f4351869b0dc61a0430b8d3b0ce617fc52883cd1289059e50681a100fe001c353869b1692321469e806900ca15e4379825906fe31840d590f903ca05c411a87570f3a1d1c0b3816a8caf041c372899c860f0a444a94277816a1a9c34d8277060e4a8c0b08d24860f09dc353869b02c2041c05a830716b10bae3198d3c84ef041c05a8a0d034201fc36f827718ee32ec61483e501ce0bac9518d250b6a132432b42eb997630a41f28007167201a4372840505d6326c20a8399010a03a432e849084ef041c05a86df04ee2f34183465780ca021c37080d705120a3c8b743978b6e03a402581c702e213d40514307820e02d432d830724161b9420286df07ca195c1cb8a3f0ca246ec5204397834201fc0738065141a133c05d872d0f561e1c37284050dea0f9423c857b099e0194351869b0dc2187c68b84110c16119c4f68a4f0d860e5a32bc0e700ca28340d0807f1a7a490405d86f30e5a1eac3a98259046a07946304307986e1bd461842778dbe332c37a8bcd198507c6032823682bf001c3708b4916462c6431983991a0d02d608386e50dc61b8405a808705c60a24146802503ea0afc0af80eb22ca057c353869b03e1057e08380b5010e0b8c370828d03c61a8c34d815f01aa19bc13b8c3d000e2c8458c860900ca0f9493a4277800e1a8c34d8c3d164d057e37186e5010e0b8c3708289051a07d415f8025051e0c1c50681a100fe09dc0af800716422c64304806507ca45ba13bc007164e057e0749164816b041c353869b016a057c63b81f1193607a40328cbb18520f94073927482bf02d4353869b03e202d4353869b02be05860d9837e82bf1b94083840509fe057c1cc87210eda31f42bc873682bf1c8463140b5820e28340d0807f0dbe057c63b8c9b00ca07a41cc816104ee438c0038b39073228340d080b50f5e1dc432b86ff89ba03c437f81de816b001c59c80f100fe1d043ae80b5051e340c8d381710e1e2e8a13bcc9b19761b9436f86e30dc20aec5b8829301c2254c13b875d0f5e1cac05d859d21c634920b0cc9b073232ec37286df080a30a41f2816109211bfe351869b08f2140438c44918dbe1b844f589e91a49105664d8cbb0dca1b8c370841482bf041c37286df0d461a6c37184dd1042438c07c872f115e1244042815f009620bc379415f8dbe438c0838a0d034201fc0038b211682019490c815e8caf06841f1926a89230e640838a0d034201fc37286df0dc61b8415d86570dfe0a4c07089530faa25542bc849118fa02ec0f492388caf001c36f86e121ca195c58648af873203e436f90e3000e1b9437186e10d4a2c9c66185790de6208c12c82b71882254c14a8b63009602948d3847f0906450c5c88cb3197e14844fd472f81f21b7c87184dd141a068400386e50d461a6c3718b231912318c64f8065099a15e4379872f010a012c417c25908f20adc30d80a509ee1992397c00716461b7c8718c9f01f201fc5af80e101761ca4395872f0f5a1ebc3d3871f0e821e6c41781d90b6e17242d28c9d0a7a11e464b482f81c201fc0b8816b04b20004303808e9043137408386e50dbe1b84202882118c6319c607839907ca27bc4f5848f0af2279c63e84f50b61208626e86df0b6a1c823c8c259056d1e0e39780ba8e4301943728107080a28340d0807f0dc213fc39083990eda1cdc2bc8c3107ca039c4f7849101761cac3d787410eba02d41488c5904b2336a39bc6e5080a1a4c36f86a30dc61b8437989eb07ca11fc12c85f71842302c39b8c348edb1a4c36f86a30dc61b8466185790de611fc12c8cb30bee310466387378bce283a390ca0d034201fc6448c11193e039c26680bb0e5a1eac3a9847912f913fe00386df0dc22c8c5938b1921ca0e6427f47198c361992387c0ff02d1) (q (ReplayFast.packedGroup 6 0x1056032875f082a1d723c8c2931c691d9e3b3817502e6379a3b3ce0f02ee39da3b1c2591c250006040839904fa1d8c3ce8725093200040474753858e1d4a11bcf3103d2020416382591e320a4411b82788ea7039c1f282fc846f1d743d787670ebe1eac3a98065058e08dc3cb80e70f211e5e16382fd07ca1e467ca860308f23e1a3c3c2790eba1d8c3d7879d0ece1c9417e808f07c61cf23bfc2930522384a24cc08103420e6424c81688eef03c487c8d0301460ef4324879108011dce1f280e707320b1c7f7808104b23e940f3829104d609f23b6d1bf0eb91d16078808118ea05c40c381690e861d143d587a70efe1d8413e827b0026000c0f3828f1f4a029412c84ab06ae08c42f08445086a3fea39dcf7f0eae0b148fc8151213e11ec39d90a28eaf0a4412c8fca8e77180c84d4731858a09647e590a3052247e43018479213511667d68259203d02ee070806503ca010411a87570f3a1cc4386873b017600540a184590e8f11e481a472b858e3f7478e8ecf1c3602040d0839900c6040c070829304f61d743b187af0f3a1cac3b38747017605a40b881751eaa03c417e83e303ae06bc3a7d00509a21d0623c8ffc8e5f0b1c394872f1e3e3b640d0810300ca407c39f87570f3a1cec2418479028640ec2a190348e7f019412c8b451f591cbe163872f03d2020403291730ea61eac3af827905221cde78c82591e611cbe0f48081058e0e6413e875f0f561d4c39747338c063bda397c065058e45ca394cfdd1e3a3b3c03187290166120c801872f0ebe1eac3c3847f08f23fec7fe8543081a117a397cecf02060e6404080e9058e09ec2cb82f502e248a2394cecf020606847ee839901020b1c394817102d21d143d3876104fa079c396cfa504b23fba394c04b01d202141638d030146165c147875d0f5e1d9c17e83e307ca3d5427a81da8e4317240ed460780fe181a2cbc081010a09f413d81e7051e165c7d246ff82060684072839901020b1c37f816f02d205c438c9005029e3d5407581530dae400a38cc59b0b3a02b237fc0810e8a1e9c3b0827b029e052c1478f55234e3a22379c07f02e2060c0b480ff1cad1b5e0d785c503b1195e2e281da88df01bc237460782de126624c827c8b5f06bc2d944e5a20a16ca24cd1710e89104e3ce877685d70b4403281a124d60bac8b9439ba44e1d5a175c7530f561dca008c05105b61a9c34d86e10c0e0dec0d883e100220c3c8c240118cae1b8402882db0d361a9c303837b03620f848c186e50d4612640c782eb0466004427284130c3e453c18e86df0b5e0e6c0b1894312910e6e370839a802308cc37082db03620f8416d86df0d461a6c18e82570022185c8a786d70af216be2d7865315c11b5e63e8c9f16ea316469d82cb052a17fc8fc449980a21a6c353837b2306126402881b12335126602881b109310bae028869b0d4e181c1bd81b122d2460c16d86e50d46063c17584e50826187c8a792ab0c66318c6088b5f192e05d430587c90db10bae17580b125550bae02886e105b61a6c353860706f606c41f086a305d60c740088617229e19442d742eb8af202c417546578332181e12d860700a21b8416d83f307c206d417683c9000e1b7c87283e7147d181e30380510dc20b6c1f983e1036a460c1b189990106195c90e8733230a0a3c12d8007162a2c648728b1d161a040c020817501be023c0b5871f0cb71eb439f465784b6001c591863301622d22303c05106c6001c12d8b1289ff45cc1389186892301f407082970082023a245c25306fd10563d587af0e9a1d4c3b3820f046e0c5631082fe85d70bac64f4307806211520ccc0071655057e34986a508fe04ec2418532816b018c0328bc080a3001c05a8051162a094c5fb4051816a001c0af8051016a487c37286df0dc6066418a830704a6093415b8cd721c60e6436f86e11956336c2bc895305223112183c3150732066402880b5243e001c20a830704962caa183c007164e1b9436f86e30dc22c7415b8306882b001c8754315816a487c0038b2304a632320ccc0b504a2066213bc1ab01b10666003824f1655014602880b5000e057e5978253199901463728199080a02d490f80070dc61b840288b39197630a464d841507ca0e644f7849102be34b4328868113e1057e025921f0dca1b8c17384e90cd6195c12682b680a31b940cc8405016a057c23c80b503321b94202815f062a1b5c1cc805101ea487c24586df0dc6472c27f808504a6093413b82b7014a13d42d544ff8732068490f91ab0d461a6c129824d0c2a196c27f86e50dc60aec3708ccb186e181c4a846d783421b94202921f091646ac3718c89194e304426780e707ca09343408ca30ce6215c4cb44ff944213fa18ac315016913fe27f86d7182a03845aa46d781ce037c5b1465b80ce334a32bc0f50dbe021405284fb0b5513fe05d87290f5a1c7c27f8c1518822d8c0ba8041052a023a27fc60722d9014636f86e30dc2013402586d700a22e142638913122a123c488431585ce137491d415fa43e001c36f86e116462c9c58c84ff0732057c1f282e709d227bc4f5866b091e13dc4f34199816a001c32d80b5000e195c0588315016a094490f82d900da001c3708b49164618cc1cc88330db206cc0cc4315816a001c18a865b84a22cba32bc25116710c5605a80b104a2196a13bccdb0dea) (ReplayFast.packedGroup 6 0xa4c1cbc2790ebe1c1c18c435183d20b1437f827d04f20e641498e3e846f09ec3b9823704f60e5c78f902b1b3601fc0d083511eca0554746814f1db20424029902b01ca3264162808500ca01440ad903b203e48c481e8857046a07947d68747206a241c81f485787ca1d548a591910e96264c3b287530b2a0a3c0e380ef02e202821a8c2c501ca0d440d58c9900a21cbc7468159203e40ec0758856916f0a3c45ac8af0149215e0d585c9105f0e1c0ef47778a1e1a3c300903e8ee308d43add14b0e3601d2397c05311690d46075902b034201fc64c805106ea3b64081814b02a63a3481d805303061b5c417903d01aa0d44018833d06fe1b2c237903509a21d6a1cbc27b058a08dc032808103d20e5c3978db51e723dfc072814f032e055418c8ef11d4e1d448a591f1132609e41488fcb0212014c675808500a2056c84f92312142134484d906d0e8f0424035836706be0d4c09d852d0d5e07e421180348e7709f48f887708e5f07a404082c500ca0c643a88755229647c43a5827d04f20e641478d731e2603940aa83e5029e066c7338eb9132604243978171038e16549188f428e5f042462e8146872f07a416283971b6a039418c8751229647c438d8279051e469c7538597807601d21cbc05101d607a416283190ea247c413e827907320a3c1488f1900aa0294050818717fe22ba11bc27b0ee6165c13d872f046e3d94815901f1e3e01fc073819707ca0b1403282591f5a079411a875522961d2c4c984c90e8e40f40d983970b6508de39d82371e711d5e07f84988e7707a416283190ea247c413e827907321d5a397c27b0b2e1cbc1ba8ef10e7640aa2cbc27b0b2e1dce82b8f29202a1cfe1668737873207a4398c27d0dff1d7c1bec70704690dd61ba86a106f9165e025808504f601442cb8f1f20561cbc3bb81710dfe0b14059847f08f240c481f9035081a180c395c23b0e53475c23046ff993206ac45b8e8d01fe407c0d0807f058a019439f87512296464c4c9816b0e8e15d4871903c8b2f09ec16281e906321d448f8827d04f20a4439883990e6d09ee78e8ff91fba3f941cc82cd0342165c70d829301c209ec3af8761246e46f48ba87750e4a268c1f183e51eaa3fbc37f8d8f0072023c0b881db0e523b3c0d580f903ad1ca6081814302de054c2cd90030b8a401237fce1b01c23f741498f1d0e56096487c8fa502e2079c00045979e3a3fe40d08fdd059a0e647f287291b1e1bfc7aa83e507a61dc48f8827d001e48a40b880ef0b2d1bfe78e86ff1d9e06ac0d0839910ae1dcc0c18e888ee73c741cc81a10dfe3b3c0d5877310af03ac16681d70b2e0f8c3b0877507a51dce78e80ff01d61bfc76781ab059a0e640b8922907c6077c0ac87458b92400a394c0851e3a3fe40d08fdd059a0e647f28c7500a21ca43b9804b1eaa06ac3bb88b7030e3a241d680ff10ae078c3a2835f1fdd1c660d4871889ff019427f400981060022135c2c304d50006166800093d301f48e04397810a0e5a4f3c06522f5057e026815e934f020c5dc4907858a241a24dc2c509351ebe03391ae89330b3424c47ad810248523d5c2c7249108f6033823c8f5313348ec47a78dc24452378c06f0de11e8e16591f88f43001c87247038e06014236ec6b10db901d6030807482d301fc0b4423580ca08d2049c07d012509e6040827882d701fc0b5416f80fe05ba231c06708c511860338460811f01f4047445f80ce117a233c06708cd1196033846482db01fc0b6423980ca08e211dc0650475050e0318142892b020c24a409180fa024204ac07d012909f6040827c84f7020413d47058f561c123cfc7ab0f3d1d363d5874c8f3b1eb494d478f8f5a1e3a3bcc7790f511e6e3bc87a28f031de43c047998f3a1e82197c7a7065d1df63d3879a8edf1e9c3cc474b8f4e1d2a380c7af0e011c463d7877c865f1dbc19740158e220052386c70d00291c2638480148e0b1c1400a47018e0200524d1c39903420b341e9431980ca0c624ccc1ad1605265e043911e9317021c88c4989810e446a4c3c5c521e50a9604382a48943022425040a9810a02a2052c085014917ce35985f286b31adc1ac435b8d6e0d6a251c0890945129e04484a6851b021c1464285810e0a12143c087050d0a26043828892ff021c86b428b810e0a2a1d5c6e1075514d635a85348b0f1b7c2c345898dbe16222c5c6df0b15161636f85848147021405140a1810a0282053c085014d051e03581468be31acc2f845f98d6617e22fac6b30be917de35985f68a771ad429d45378d6a14da299c6b50a6514e635a853886af1adc1ab435d8d6e0d721aac6b706a90ec637083b0875b1b841d643a98dc20ea2008c487002125f6363912492ab1adc87f4953800e2d024a8c007167125260038b34928b001c5934943800e2c8a492c007163124560038b129223001c58648f5800e2c5245bc04b116b060c417475d85d245923a0c06909920364174900909a61d02135c26b04f11d5e3ab906c8e631cc483643518182014c042813518ba028c1a983510eb922be26186ec905f03ac04280a30142075c4178649077a0ada42bc0eb010a0e6424c8171014602840eb8649077a1bb435b86b5174224944d1482f81d6021405180a10c92208615886ec8fab09647d6474789a21d1a3cbc04b01d2021468180a3026a0f043aec649056d))) (q (ReplayFast.packedGroup 6 0xae621a895101760ae464c8d9b0caa3a341b18ed90e5e053c7b2472f835a1cba32ac36302963b6215cc4350176195415c8d7306c6053c75c42b98caa039c3a280bb05721e441b1814f1e060d8c02980ef116a0a3c05080a503121d9245ac1e9058609e43d1875f0c060be477b807508e200fc77948218d621bb23c8c155029e0d8c72b4655886a254405d826b17fe35cc78981ad0e5e399c1b1814b1d7110d632a8fe5202a0b2c02580e908fe096423c905920c63ed482d85e70092180c20687a323fa0a3c3a880a50e2212ac21a46558caa3f7416287908f2f0b142ff8673221e07c23c8c47f04b2120c23c9031207e3eb481d90350092179c0f28603081a07c43a887590e221e343cd843708c6155c31546558e8a195412c84791e8a3c6479e82910f0f180c3d14745808a3c72396c5470285195603882b886a300bc1184127824e084c01a42b981de02ec022826b05720d4459b895100a6039c0cb81e900ca0b0c0408655132648dc13c828f0e0702840528189115d195659b895100a61c0c6c3872d031222dc26481e90ca91c0e26481e9052219563d189eb0bf619c432a8dcb08370ba4336435180a609641a8818904b20b0c0f4841b04f20a3c14887030e8a02921a8c79718f50ae60f482c3083609e414882b91ab2052450842b984b23a140a4835084d701140f4808101760f2415c80e504d627d407c826b0572011405d81ad03d2166471a81ad07ea0d8c0ef8df302a61724725459981ca0b0c040829300721e1a135c26b1ee603bc13580bb008a0ae43c88e7706c63afc0cf81531f2216640da8f9300a6309c07280071042062445a81e900ca0b0c040828f04f247c491284d108ee3e1a2ccc3631d7e040c0cf805301ca07a403282c301020c643a887552296464c8f89101132609e40a184c9051e02840b8816b0aea16647c985c30b5920860298c2701ca001c0f482c301421cb41478f4b04f200f44c3479182963afc1b18f728e8310347c3472d8e5a0ace159882084d70ae4072804503d2020405d81ad01d61d044f680eb035a039400381e91d3a052c0ac8ee919aa421439a8fc10f4a06b402a82b101d602041f1826b0dda0a3c05286450eee051a0fcc1f904611dfe03a914d06311d0607581ad07ea077c0eb81830dff0d8c37f814b02b2172477f46ff9cae054c2e48eac86a30d8c76442b9808a07a404080bb07921d0415c8e0f052603841a842b98dfe038415c46ff83d202041e486ff0efe353a37fc6ff08f21e444f4c74f0f451bfe12c899902e21bfa3a0c04513d2011405d81ad0e82254459b872f1ab236a407581ad07ea077c2e48dc5029a28423a0c0eb017606b4042806900961d0412c82b1141e1e8c23c874fa112180c83d4741809603ac3a0828f05221d3c0524a1186c635a2507c28f18f6029423c84f5098613dc27581df01b2447417491dd0c321bb4693920f1a550ae66a782b904b238d2506c4d908dd1d3e1478c7b030e1d3a4fdc4c3014927de66b8cd50dd927d6707877f85260d4237fc1e90efe0b0c13c87a30dfe15dc7268415009211fc72049f185d227be27380d8857307a4161877f072d0ad615c86eb05691e5e07480530146192415b83c101d2014c0518797027e0434241914293db469c0c1828f04d60f8c0eb49e993d235ea4f5c2c3242209e24f4c9e90e6a3d2a4f4c2591ee51cd60f482c305221cd24c3c4151f290ac602a80eb0562061c05047d5805e051a3bbc02f021e0d5c1184773888a191488e85f08ecb2f6c5ec88ae8e9f1c0c3a2cc51115d1d060f482c30e6b106c13c46ff9faa180c23c8fcc883707a416186fe808b01147aa80bb0836363c7f78363029e3b3a398c0ef09820292396c0530c0303bc050441b808a3d5407382c30176106c70d829302ea1cb42bbc04103ce1166047915904f1106e7aa80e7032e106c7f7441d81020a440f3826a883703a404282c3010209641b18fa51d9e0a440f3806304f247c49128741036a1d3a022c0bb008a3fbc1e48e1b08363e940d683f506c609647678d8f01f2077c0a987448837038414981b90102079c1a8c3e904d5011605d80451fdd09ee20e841b0d5d01160d68c7718ea0d8c3978ecf1d1201140a58d8e846f1d343af4045858609647d290070522079c02282790ebe1d3410785e708fe3fea05dc27b01761dca0f6c3990e6107ae0bb8756817708dc13d805101760d44815901f1c3e3d941f28f1f02ea07ac7d680e119320b140f68d9b0072053c0aa89e91db23a340ad828f00d60d9c1af810900b20d4c81d8135027614b40c781f90d5e0efc300823083db387c7b283e51e3e05d43ea81eb858a04960708041052e27a205dc27b06a23c7c11b8e1f017640ac22c8d9b203e00e4070875b0356068416282350476003c0f681eb03ca3eb42bb81251d1a1c860848146824b00e407080750e2a1c5c32d873502d205ac57d8777024918062eb8855006915de0b881770e8e3a3222cc45901c20b1402081e5052e08d43a8919124121d9404782fd02e20f8c87c40bba0560dd476c807f0342040c05d8d9b0072038416285770eb608ea2bbc0e1058a068403f81030176366c01c877102a640ec0f581ed070e1c8481f81710c06180481a88570e8605ac2ba8987207a15dc347485785f201d205dc2c504b202ec7d64747821243ea1a8c27b03d20b1411b83511c02) (q (ReplayFast.packedGroup 6 0x56424c909e94373a9c7588eaf034213540b249f58f463ba245ac1e905961cea3d1c14b1d39108e12a84228de702140eb80d900d61bca3b1c1030296126475340f3801e07a4022876301e635cc6bd87871b5235cc16587a3032e1cfc6da83631ad205446e288b507e6372407d8b3712a20b2c0f4808113f6286c4f385ff13ea372a50dcb3712a227d46e584d308ee36f24fac2db01f619f45a78322916b29d46a747a380a601646a787a31b0d1e1e6bd8d59163a05245718b2081e7003c0228a1b04ae0b2c12d84790e9e03cc04288b48573383c7a58f951f0e0a543c340f381e6096c15c44659f2a3e1c7c98603034611923a7c2cb03d21d3c83691fd07322d4c3a849ed9d3a3dcc0ab908485730b2c7b98197057122d671a8f731f821e8e0ba84588ec7003c16581e9008a03dc4fa81071ae61e8c3b188b493d30b6c1914763859607a40408195035a06ac0d78db51ad2371c3a2c3990e33040c38c8606820f003c022825704b611fc23c810703061d143b1873f13da3c6414a8e008e8b03dc16d83f7035a077c2808323051e27a2083c2570596041c3a28e011e323cec7a28041052a2d024fac0f703d227d46b98d5915f205c459083f7035a077c2e48dc5029a2b8a57ccda901ee0ffc58181db1ad21724508c14d1b8927d650d89f502e2096c5978a1093eb03dc12d89f503ae076c0d68b27009613d405149f587ee266459348b583ae05c40c18d4f08b2361c12a8da88f470fdc6da873b87321cec45a474584ae03dc083873f0e8a1d8e1658e3f1f96428c0208295041e1e8c2f38603213211d484d410784b6013412b80f7168a2ce408386610d6a27d23a3c25b1ae5025604a84239c7e11647e5409589322be407f84591bcd003e0228f1d012a363c03087631eaa038c0aa815b029e3fbc74490031d9e04241b192311ff2401400784d108ee3ff2210c42308421aba007cf55032e059400781e70f2a3e940b891490e8d1d8e04a8d8f18ee31d4022876301ba386c5b18a0f1d111d8e3b18fee96cf12fc5a44763808a02546c78b631d1203dc1ff8b671c362db40b887631ff206b41b18b6903bd1d8e16684590ec52db61ff80f703b62c0c5b4c5c91d9e054c8014b6798ee31d4507ca0f234d2d8e07b814b02b23fbc767900316b70ffc5acc1ab0f491e5604082cd0f292d561e1835482cb0204166839902c92d4e8f8827c93eb2ce44fa91a6969f0ab4376439783d20e5c8d34b4987fa1bb25a2c3f716792d062f3820e967b06b48f04b39855a062463d49fb855e27ea59ac0df1c692cbe1fb81ad05b6293a595c77513452c9e83681e915cd2c8e12d8b219b6a1d5c6ac4b1d9ab205cc6bd4b1981ee2c0a05dc0bb04712c5619883549627096c80f4b0d8b8e077a52ac3f90dd91d1e3b387471be605d475f474782e22c343a38a551c692c3670981751e952b9e5738e34960706ac8e34af99c2607ac7424ae783d63a72571cd6906c636a253ac17508b209546c34a5582ea3dca528c197033e3afa527c3e104f30ee413c4a25859607a404091889443286c6b94a1f87fe3cc250dc25b1e6128560f68db4942707b471f4a11a0da07a424c80ff1d39283e15689f5855e1bb21cbc28f072d27b6165825b1f82422483a85e70092083a4ccc30f18f509de0358276930f06840cb8f7e916f19f4191467f8cfe1bb245ac3e313451e460c486ec8ecb1904376476384aa3e923aec399034205a23a2c3f70e6b06b40eb42798672442204ac0951fdd09ae16d81b50db108de0da826a841f079c13c8237041d198609b813f02160d522ccc40d08bd025612d8045812a0114826446589a2279a20dc1b100d61d72022c095008a407a20ac4e908350c5616285ff0ce61982135c2e921ed02ee8eb8464808b0254798804503d20b1405d8293012a09ac0ba8599082a010c6d4847f20e902ee04a8f31012a38d4135809501760c546d48155029e3a74774872583621c8218ac08504d6065c0738045058a025405d80e905730ae418a4577a176135485c431580d202040328ee903620c648a5899309920364174908b09a611e483d42b982a2120c84240958572025418a8fe488b30a542bb4315a02a38a418a8d9f086b037401c877e882b00e406e8458862b405471482591f6a0a5423c90630f46180c82d4095857202ec0228435012a0d8c75c8315029e35ca18ac0e71e3e07a41628e01052609e412c8f19008210547a24095812a0c541b1814f1db11956193839c862b0b140f483150072166218ac363029e37ca04ac0e7012a387c6cd817504b20c540208fac862b0b1412c903f1f5a079414b808f0e461c943a68707236e083c18a81f0812b195439a809514211cd632a8151012a353c6e2804308fa36e204ac73502ea010c073829303d20b1413c92370e4a12bc04a47358e6a1d8a32ac1e901ce0b142cc8d4f0ec607a4162829104f21054726459981ce05d41498458886b011416282b9017610d478f8e011e2607a414980e1035a19546b980f90b31195612c89991e3205c42bb4435808a0ae405d826b1c3e3d9421a8d9b0caa1cbe1fa81ad02a62b2c81d465586c63b6221ac0e1058a09644cc8fad02e2079414b8041011e1c8c392874d0e0e46dc10781f105fe188481f40459e3a01147ee42b9817610d44a882b91b3e19547b5814f06c63b7a32accb906c61cbc76f814b1d29) (ReplayFast.packedGroup 6 0x1cbe18784008e3312c443446f38ba218f2330c50f0b05002e032878b23ce452c8f6800b03e1181e02b80a288cb104422cc4610847041403a4397835e03e432e42b980c6151c3d4910302850ab601f820f81ca01d2106c2c707ca264c20983d2820f012c05140f385ba19f404ac4dd0cd1011632484c6801f0a440f389ea800301140008fdd1626366c0078f6502aa056c0a7901f1d1a40ec76c8109246240f41b1902b05a2038c78f819700fe019423b903509a21e7438a8075007a0252007c00f203d01ce07b86f323c1003e5898d9b001e01cc64d8c9901ba283c70f4073801e2c4c6cd80731c3e00e40798ed906c640ac16882551f5a07943b840f39626366c00780731c3e00e407981070e5e40aa083c2d10ee103ce0f2809584aa3eb2039c3ff01ee469c59e82ab20563eb416881e5007a1dc2007cb131b363a340a581591db240ec07b8b5a80030114007800101b60254071807301ba03cc7078f73059607a4032810700a627ec6138007059609547ca8f4b0f220284051828f0982083c2f38f82820f3c4c2118e7702b23e4408383631efd041e07f80810732126413e817102361d7c8a4874d0e0a3d2c106828f0142015c23b87411f0503ce0798f3101e6001c0838e3503d7469c0c18053055e0ab4155866102cb1ad4376410781e627d40d5816520da041c45a87a482cb06ac3d141079d3a056484240f387fe03cc70081071cce052c0ac8eb916b23d02079c3ff059607a4079810702ca37cc1b18a1282cb040c0a98e4b0b92077c0ed81ad02e2126471f410785960e5a079c1e901e606ac0ef85c905960d8c39b8ea702b2427a079c7450b92077c0ed81ad02e21d8c72b87571de102560228a21012a0004007804501e6041c6d48001001e011412b847902ca2cd415c41658002036c0268045167227ec4fb410781b6096c6bd80df1a9e014c4fd825b166e25443c889fb169e0282079c1e90f0e096c24189ec812b03cc04a81071b5103ce04a8f31012a000406d800f008a03cc0b281ab0f4636a423c874e81e7120c6d44095801e0b2c0f480450e8e02541b1825b1429025600080af01b6003c0f4804507fe03cc0838d69012a040c0f48db508ca12640d7873c81e70ffc22c81eb0b92077c0ed81ad01e507ae12d8a1103d5119616581e91b6a371c1cc827d0c0e1d7c8de859b0285116612d8d6883d7096c6ac4165a10a3a740a68ee881e705c45914001801e0b2c032808101e600040b28f1302aa056c0a78f311cce3d0475c810906c648c479c8f43033611dc79e84d12341059600080f3001e01140f5816508b21c9423245978362051a232ca5108ca056c0a78eff1e02286c5124465859607a40408ebf02a63e4423b846488b348cc0da873b1d7e054c7c885c309b607b60da85b282cb011400780f300020b2c0328081130e165c0f6815b02ca427c85091a109a211dc84d416583d6059406a845903db0b2c0f481ed1efd197e01e807482cb1c840b24459859607a41cc827d0ebe1d84383877503e2268c2fd81bd0cbe19f48734165930e07a4032845902ca1c640ad814f143f3bfc7808a1b89a2287a38cc399059607a40408ebf0e323e4a2cbc001130e011400780f303d6286c0d984590b2e053c0d9815b1dfe07a4165839904fa1d7c3838f0323fa180c50fc4771ded286e390898708b2165c39dc15b029e1cec77f473f8aea16b239dc5c30dff136c2d9459783d20b2c1cc8ebf0206054c3038f910aea499a249c60f0c221aba22ccf7f029e3bc20f5c42309260d8c21182cb03d2019422c839904fa1d7c17c81eb0366165c0f480651cee2b8c0ad84771d5907ae4c3845902ca13241cc80fb084601ac39d815502b207ac7c88e0f0dfe02147c980d909aa0b747cb473b930e11640b284c90732108c73b815b1d5a1bfc23b8ae28dff170c91885ad01fa15d430344939d3a05547b944599d4e05547bf442388463afc0aa8e568847052c0a78e76800303cc00782cb008a00042118e67143e11640d681ab035e3ce475c8f4302a6124c7a084d108ee3cf222cc4591e61124e1658065010206948d0445981ee075c0b8818304aa380422c8f18884703dc0a581591e623ae45ad8f408003011407b800f0e76000404ac2db035a1bfa000c045001e03cc04a873b084600040ca81ab035e41b416581e901020e6484387191dd1000607b81e903ae077c0b881830b8e41b432f8e3505ba19f4000828f0645108e165849303561cfc7788153213e17240ed81710306108a249c0f7059607a403281d703be05c40c185c7084606840b284930cbf0b2c0f48065073206840b2827d0ebe1d84383917503e205b42ce865f21791cee16581e907ee0ffc39d906c8de70ff41ff91a70306014c15782ab0cc21ad45a4409581ee02544fa81ab0de61e8e16d83f70dff293c0eb46f3812a27d40d587a301ee0b2c0f4806520da0e640d0816504fa13243b09175116a286c3798ae6812b03dc1ff8095035a1bfc0ef47458e8a052c0ac8efe8e8b395c0a98eac812b0ffc07b82cb03d201943a281d714ea05c4042825501291d160f48195035606bc3a280ff029605647788eff093217240b881da8e8b0b2c0f480811d4e395c3a28eae94eb286c07b81d703be1bc40b885c90b8e29d4571cea71d5e3aa40d084d102c9286e07b80d305ba075c0ef81710b92171c50d8a7581fe)))) (q (q (ReplayFast.packedGroup 6 0x119e30182c501ce002c233800d002632ba3d0c58d01a201ac03480270dbe24548b085470f422242049c297012535ee31f8c4e9ae7079411a4d5d83d2279a6acc2cb23f9353e47e82f710b9350632186ec9a7b0ef415f4d378046005c35b86b50275004600889509a630ce41d54d2d8d0e0d22694c5c30b6518762ea85f28c33187434e86189a4b033405f81de8cff19fc1324d23a03a0a4c8254d1f8d761bda68dc1e5195d345e208849488b3033405f81df19d1000e009800308b134461c591329a1b0ee40c64d0b8c7e17c2683c3bd062e1022674c06b00d233a2681c6470dd914a6090852899ff49a417f4cfd80da01ac0348d911da2053c7ab4cf980de01ac0348dcd1ada150c6e04cf58cd61872678c6c10ca61bda676cdab02a23592674cce719d2355c035806919d705246b24ce980d6339c0348d7899cf339c0a781551ca9339e739814b1d79337e0a78f7699af077c1df81d899a701ac0348d6d1afe05246ae4ccd8cda332e665900d1ffe17f48074ccb999642d42ff90b69997180c30590c4998f0e2c09f4ae3878a2b8a661c2ed04c132fe037806b00d23b9c6d3814f1ee132ee036806b06620dea65bc06f00da32ce2ea861a995f0b144f347af8f5e07c2655c28d050e329e19c8ca3876e0eaa64fc1e5193b0b4c0f84c9b8a6604ea64cc0d5018a077a64bc0ff02ee05aa649c3b90dd9323e2bc816e991b067c08181429913109c3574c8589c6109c2514c81890e162263ec38708052b9e1d98ae698f701ac8e84c77811a060263ac6e107661bb2506ca0d090931ce2e885e898db17ac34186d298cf06b45a24c6398823186344863698bb0ba43334c598d761b42629c6eb031e063402980a4989f17542f84c498b9e17a2622c65122fd31062c8857c987b193c2e9863698730f14324809f057530de21d844b00690c1e00d830684570214043864704560af261ac085010e0c3c10e82b4986304745f74c29852e3872612c0890b1130863639132983b10443854c198c7e1bb260ac20915f5304632686f8981f08942f94c0b8ad614ca604d0d11131301e11082b497af0ef40428087062e2f5a5fec3bf010a2ff2602c1150321123673781751bad1226244848d0e15300e2e885ea97ff09c45e9c08717a62ffc0ba81771ce12ffe5e98085010e376c0b98e0697fb074c0c74bfb891e18da5fcc56317892fde0448bda97e72fcc08e811b0ff52fce3da81210f792fbe28685590a492fb62e8827117d7123c31e4be9824214925f0c085031d2f6e289858a97b30f045e04bd78c860aea5e9c085010e37ec78581791cc12f3e01c8465899611925e6c30f05752f0610e82bc97732ee47964bbd97822ef473a81771c152f065e08f0e979302147868dfd02f2398a414c6b710510e7e193839e90c7219c2b088628f8f0ef43e34bc58a1e14925e0ce6502f237fa5dec17302ea37825dcce3102ea3dba5dac71308bd2ec602b80a4975319648ad4ba384e20e720fec1fd03fe1aba5cfc0810586264a5ccc791078a028a5c8c5b3018214225c4c0fb0a112e160298b8181da0a8c0524b7f835a0362150c2d7054207d414245ef8c4e17ba5bdc5d10bd92dd65a2910896db0bdc1f34b699bd2054c6e84b63852248125adc57909292d6602c813a96a7067c0818168969f485c0474b45810e0b8406c4b418e021c5a59ec05d00692ce60f3829524092cd62ed876d8d961aba17ec2c305fa1db49024b2f89a617f42304b2786620f0c1ab4b23811a12ca590c639163b0f24589c26907512c0e34186f6855f0abc57cc0ed01492b9e1ea83ac95c7027c0c9426b84d61022478c5cf0bd5231e28685550a491f1e18784088e3308741aa413f8d9244ca09cc13f003604e2258c6510df10e86041807d0742231c27a871887430e843e3807f00fa06fc0be43a1874223c425888b18d92449239ec5330b031aa42f844b1896222c403f80830e7a1604463473d874223c425888b100fe020c2b6873c94eb144c8a143918722100489983c90d721be2528c5a709451cee2898532896312c403f808107860ee439d44b18dbe0e8447886b109621bb2442c0ef0a11213e104829c8f2303bc05243a18742213c44289870aa61e4429a4a258b2216f2510c5130a69213e35d884f0da9286e1999108942b144c29c4a13813e0642508c31d0d012276223853a90d31aec3b8435d877608941ae484f8aae2272414c3bb0dd919861988358874711342fb43a1874222c408a807f010601f4330858302fe221434688690f8d0e86258884f13da231c08a807f00fa05fc3e383a110520e8c89d8a0f8b1a161a4fdc6270da5213e08a850b0a26221444e85570a49201e328863a87470f2436f83b907561a6437643a180fe02041d183a1064e0f241e68807109e0e041e189f783a6100a4fac5930b7527b635d85670da927ae2ec80348b0316442c0479180fe020c28585130f21261e35d86d491cf0c7420448d98a4a1a1436a48b5838a1702434c1310692201a3d4c12f0a711e962ec85d700691e8e28985848f23160c45847878d7e1b523bac1d1039603623b8c5530da91d8e098835a8eaf0bdc14d474f824605fa3a6c22506a91d1e2b584470a651d061e483e88e7b1984442473b9052256c40346f385c607d414344b1896221a432288e70de62362258c08300fa12c2379c08301021bca39bc6b90da9) (q (ReplayFast.packedGroup 6 0x2c4a39ec6e10c7e208456e86bb0e7946ee27b83b924361b8431f88212376123c53684470d7618fc39ec6d50aa61cf28ddc6e10c7e20848e591bb243b111c6bd51cb888e18fc8e5521b8dc20ee431f882115ea111c8e5c58123950c8606981b506413f563228fd4a4330f2490a46858b22310434486850c7a1bec8e6c2692399415e82b8538a1f70f243414aef8d662b6c7578aef0baa1b8419c86cb0d5e2afc28590faa42b0ce4831c3b907551a0e32886370d061be2602c2f720c50d2e1e49162853b0d2c14e808b180948461e49202a41f1aa430b520b8d661914649520785ee4722902c2030be948062aa89f4a3ff155488a51fd85ee19e2753c5d50be902667428ea70c8a02628fdc593227d47e614b834ca3eb1064253519b8d82194c8cd51f38a2243ea8f7c6bf0da547a602980a0a3cb19142f851e18b221bea8efc6431f49477620c8e64a17b164485e51db8d96177435751d98b36164456051d5a2120eac1708286a3a71ad43208c74a3a309a431e51cd87920eb28e5c5330a72154c08a8d2ca393070c1f651c78bb208542f94d2d9a5a1b523b8c6bd0ee147162ec82190be5470e2158b7aa3831b2c122837ea37f0ce41ee83a8a37b154c29951bb9d5e2bc28dcc0590a7146c68d88a94a36b431c54451b386720ec28d8c55b150546be287850d156d324e3708c92a35b1af436a51ab8cb246a636086f6a34f166c55c5163848a458a8d1c2092195236609088d8a3433cc431b519f8d221a5430a510ba21613dc252c4d709491e2e3cc878a87130ce457383d50d920e244c58376a337164c37b506387da418c14f49eb8bf217cc22889eaa0c705e41a64a93a0c62a4a8ccc31d08011e7e3cf91eca32f156c4d9510b89ee442a04cc3b9223e127474285870d521ab43d383ab0bee0b8425e8451050e063c04c802518cd465635587a6a31b0ce48c4c6cb06f5461e2ea91518d9645428c1c3ab20570f2437d4099813240aa8c0c2091e1d45f61e483b0865b331c4f1431f863e0cb28bdc557138545de2b89124a2e71934807497d8aa625f2742c3b91d0945c626b84a319131094644516b840618728b4c209069945268a9834d0692179c8a44eaf8ba6196431b4ea79d4e3abc75f83b92055459e1d9833907aa0eaa8b1c6cb1cad4556046829c9d4f00bc0188ea6a2a3091430d514f8626440a8a5c1231dbd45263468526a277109c2ef4e7d9cda39f40ba8deea23f146c2c3499d87aa267276fcedf0a4d44762868526a0b34164576511b8a1a10bc29151198ac2261a88ac5930b79443e20f84df0945442e2c384251cc9440e11082b6a1ff12d426b85330a2a144c2544f45877a3d1287dc59b0af943de0e18fcca1e71b0c2cd86faa1d7135c25450e58b2244ea86bc1bf123542f62c98aaea173113c3d450b5870e0dd2850c4432141428e15382a304b9428609a8538a13300bc018828d01ae12a2845c1151061422635d90758aca1b5227cc4f901b141b60dc83e8a0c7156c54050598aaa2b2282bc115069140fe7fc86d4a07b1a341a34fc193ca3f044eb50318ca219d2815c13b0321403e1228618a01b00c400f813aa00f109c254500583be063a801c0f9031d3ffe2868ab49ff7048c4184fcb884e3f2a7a1c1ff1e853fe62ab8abc9fcb0f2437c4fd5888a313a7e6c58f0b793f2e20c85f09f83318c4e84fb5888a3c0a7d6c1c3030117a62e786210bd13bce1878ef29f4b0edc37086ec9f2f194432c8aa294fb16442c98a7c9f2b143c6204f938b362aea7c1caf50b222ba27bfc1c30b793dce06981de9ed7156c3c34f65879a28227aac3cd14393d2e1e692029e8b0c3c15f4f4383ea17ca7a0c5570f0d3cee4038b009e733a6475286f51d413cc634583489e5b25340918aaa975f2e9c5cb86f5175d3ca6329915a9e3f080c1a64f1d82460d2278cc55515a13c3e091834c9e0708842fc4ef384420afa0fdc1fb05be0a32778c4730c313ba62928edf8d1a0d2276cc2e30cd5049e11181268f2b06843ca477782121dda6c3c4d11b0d323e3118d7e9723136c5c842b9834e0ae224dc0e50935024e02080928e0301943804c638ca2318a3d6c1a3191d1eae16687ac859f039c3d5423d859e08f2764c1ab028d2e6631088f0929303bc5cc435d871a0d723d0c0cd00d201bc4a486df01a21e842da89529c6b0ccc71a42a585c20a92115c3c1045525fe16f897e9d7f39dc75780a49d7301541184eb1894a128c21285869d5f007400f8ea7850e035c2514e8d8c161eba744c01f1cc93a162c386ad2211256e03f808112b539de06180c5050e00cc2514e7589d20b8c06c4e718ba618f2732c4d70945398608a834c9caf0ce41bb4e4d82422fba720c6c30ded38fe2b785330d3e4492688c6c71a2138d61da83a89c631aac30d4e2981ca1eba70ec6ad06f5386e19983b5075537fe20684629be70a443a94dcd89c60b8c33447af80061eba6e5d089212e18cc8124dc9885e2dea6e3c59b04e53716552842f14ed36e60f282d10469041e07481069b6b01340f04da98a26161a6a0c5dd0069262e0fd898a8ccf0f146a046658cca035c3334d9f80fe040c0cf870a9b1f15642ae855f1535361e03f80670a7a068c38985989aff1af43694c9d8c16327239fc58709510e962e1873e854b0e941524b9fa40a48dc5cf4caf85ee0fb2380c08103d21c0248ac6a90a71) (ReplayFast.packedGroup 6 0xe2436681f70666086c31f8f42843708bc1c486cd03ee0ee410d8ad915b6194435d83330df21cf41e48ad70d9609141c18e56843708bc10d83890d76147481f8a968a3b08bc1c486cd03ee0ccc10d83b90a3a297487d8a988a3b42241c442f18d76433c36a422fa4160e2436681f7043608bc19982f1151a158445a9157147d0bc619985912232455c51881c50b7d08be10d83b907121b340fb8333045e488428e82f1004a009c9248e350792439488c88788a3b086c1c486cd03ee14743b683330ca244644b791fd22ae28ba3b6d119151d147610d851d07111d361c183568a3b0ee488c85911566488c52f4389a47214743a689d315ea232c1788389131e0f246318e348e9b1474663821b15522ba478c915e8a3b48e41dc851d0eda27343a68adc8edb14743b681f7131a22fc4da82f115d526d6199865123fa455c521476d843648e493089b52402270228ed20b0a3a1db40fb8a6d11a20bc41dc833321f62bda3b6d239077249843b64c6393161b241c28e5690e315cc506451d8a3a21c40fb833322ad21c61c4851da416086c28e81f710e22984446848f18c60bc455548718a3a07dc2c8850f1f2a499417890d910e13e5628e859118c6123c7ca924ea4cb143c86c8a7a8a3b086c28e526187721d36199874c85e30ee4199922105e11d361c7874ca4bf08942fa451d8772147292dc3b9066619147a152578792386a927d131145508be096822f06b5490e09d9252a4730d0c04c52238d0a2a3a8dad253232b015c0c850fd986e17c2590c24b0c3502666638098955b108430d49d585ee19da4ddc01d005e490a225c44b0be9147619c86c923aa00cc28e49ad8ca619da4d5c121069122f61dc832118a6200606285b2867f194437b4099a416086c0fb833f172202623cfc2f70ca219e219fc3b9067d0d0627084a2867f493c31f8d0b1e86112c21d86ad067e0d0487e84a30b15026604c858883ef07dc3cf89d1043626d47a089c08f3f086c0fb879f137e482c4d889d70a1e278c59090d88f3f482c0fb821b0f3e0ee440088bd0ac20ce41dc821b241607dc92b88bd8d0a26aa400d11913751e7e10d89b71e82270a3b6c9d3100226b4401922313aa0bc631f8f43232a0cfc1a08c3683ef482c0fb8aad15ba086c54882f10aaa2ada178c98d15d20ee446088bd0bc21b8419c873d15ca1db42858523085635ec57586510b8216ec33c8675033a165407382f10f3e18aa556caad236a48e4287925b1f2b1554533848f1f29496e53691d921b148e678c8af4a36b2ab42878525022a0ce491c515fa2be2bd2556c21b15362aa4530848f236907de0fb8aaca4ab09342424aad93da2ab27fcc56511b12ab610d8a8b1e822ab20fbd20b03ee3fe419c856124ad48e61dc92549ff30ce47fc83b92472123c88482690c7a1a2c92d525d8c7e187292dc3b923aa00741a49259822a494a91cc98714c7155c5314ff99ff2261a8c1c63f0bf107de0fb83b906721aec2c89182952b0f241d54a5b8ab6296a43ec1c507d907de10d8a5d04362a5c247887f10fa0ee49118eaf15322a5431f8d7b0c3a112c21d81f72471495e1dc850f0a4a045492ad1d5003a494e0c6819101d602923b6c6b30baa1db2928c2270bf11146322801f013a1144579524f8d5617648ea52438276490a535caa917522a92190c0c706410086010923e8a3b00bc28e8a6a85070094100828301b149269249238a44300ac8ea4fc1828e0dd210dc44704353d0e8ea8f43221138fe2e9864f0c712c862c789ca84370ee4590821a95df13842d9421b9c7e086a1c8c5930b22270210dc391043604c457792211f8249369238986a49702fc0688508a493033c14352478ace157c4e150df88060954202421b8a7614e428b85150d520ee4915922115de0e442fa9247043608bc86f90fd017e1422923c8691f81491686889c8a4870ee487583ab035a06327e0c9e313a226c42478fc0a48302940c9523f87560eb4043922ea47b15744c1523b817a031c0ef8be0a4730ee48ea922f867e0d0401a522b810a06426a7c3e51f211fbe6a787eea1d706340c880eb03bd2bce87584c6948f089c2fa498f95e6263c5b68a46885310a401a4e41932e1aba60cc6b318310e461dc83911643144c5fb8da90b16138419085b295c310642514ab38ca2347a342c48f0d0929ae35986e1067e1764357497d891e318a1c8c44707211cf62e986591642456a1c8d23924561cf4535922f12fa19441c889778b2639021c8c97d0ca20ee455b89770cf20bb417b8391146925f65748ab30b2633c42dd897d15c148be9178ab494d70ee43708d7b14d62b945748b138ba619645d483c9162548e639e8591077216fc2dd81b90aa6063429981150d5a0d241d58687205548be90c9202a45b0ee435986e1183148ae4f6873ca10f421c83b84ad1c71486e36582450baa185a82bc50b0d1a415a8e5c48f1d5d2bbe31f921a895f123c2574a6b8c7e208239ed1cb14d61cf456d8651155a1b0c7f2921494d729ac22691cb0e7a0ee4915844d15dd29ae8e5873d24420ee4535922b8ca2488c53192278b363902911c651091e43548e6868294d729ac24791f3157d4886322921b877246562f891950bf143ee247880704d243ec1d44aef94d6123c57751cb95b22af4361859b24321bea8ddc1151e3d1cf61dc91bb088e1cf2589c6390672))) (q (ReplayFast.packedGroup 6 0x49ce365861aa4e31a9c1bb4f7381863dca937c05b027549b61e1818ea4d70d9c357526984e20a62675cfc71c760a548124ce7a47a26425f2cce71af233ac6ab4911928a2f944885267894a0142932c4410a2a14e280bc2910ca93ede04391089f5f18fc2f94c29a02230a47d34e21a042413c1498e369c2b385480b8e2b052a3eda70ace1505220a5c7104e159c2a0a4c7d752618dfe162292dc2d70511493e16b8284a30b01742f84be5a30a2f9414989429f2b07d41454ec1956e3e545684e799d8239e46ad814f1cb13b069248d6b02aa3b02924c149029635f2923c2e10519278e4f1894ea2c345840285243884a12822cbc37b0b2e0dda91cd1d9156e164c56e40c581820312899c6c322651d3616683990e9948a6174866ea4470f341f452218b0e0d042c55213879a27e2905c6cb1d621aba8e1ca190b26282a8afca33079a27fa8abc37b2243044435750fb818603041f0503da09e3f0c148902093c7269413889e2866f0cd419b80349d630cec7584a8580da033c542473180ae1cc2758c33d00692a2e37b86fd0d82288c1e68a5294fb29f454549c1944e1964511477d93821df2730d0cd006a04a429a4c638d5a0dda5a9c3cd07392a2e53f859b1515042e085810d0d5d2af619e8376955f06b41f04a95879a3ca2542c06b019a0f841ba477d8efa28ca4e0c5651381294600b802700d201bc22a8484945b0f2425844f38aca13ca4e0c55f145925b6555855915a51df62ac8a3c8edb00a43b645078aca157c4b644f38abe2a1225bc4b70dd90c864ba8559130507fe63e898703fd08be311862713bd07fe19c822f0d6a07fc3be89c1207a0c8404c81cb07720eac28391d4864302642e5832109e616d20ffc33922ae08bc1dc81ff13822af4117833903fe27048ab8eb1207a0ee487d8a9514a2470c29d4a5187723ac48ab81ff067208bc4e090fb152a39824e0c0990772144c8ea803314a107fe8ab8eb1207a08bc0ff899f13c60df6104834d068e04543458a310a7507fe0ff822f1d62455c19c9121155e457c1dc9109031e09a4045884f138226820ffd03d03fe0ce463180990396051c0e88eeb06720ee40b88393075647548848f3307ba078c4c58b5306463fc43a1904f058a0df28bbc4430a7507fe04c81cb03a20ce41dc87a709da07fa8afc9e5139629963618a64a24302641dc8da90756475488491210642169c0128b44a1f727944e890fb1361455e81e88b0a2671b045674507804a141a528cda914a2162a54ac20913062a544c6503d845e15ac04c4b75847e0dea283c4f30a0e2dd27ffc6c322ad3e562478a669e33143c7ff4c7d8132074c1dc83d518f935061c688e6958b3d0c1aa422f867208ba3b6c019027648aa141c9a1041227920ffd22107564754884836103fe0a0a117cab307724754117876c86430ee41904abd95a22a545744ab389ea0262557c3b9156e2bac36186510df20f241d48269131d29962cd833e8d0b1b1c8bb40c5818a16d233bc6c922ed0cbe19787088ab70e3420144fd8c42193c33b416789fa13b406c409982ce156c04c8685198e2bb44ddc55f15711a160b3855b0132331c4c38aec8ab7059c66380990d0a2bfc4dd855b158926ee04c8cc702ce1a144c38afe92df174c31c468592de26ec55e816701320ee47b58aaf0b221a145598a6509ee2b1a55ec33902ce3c623a6c0ff2451059e19c81670e9a25bc4dd8ad907722a5455e474d9f2a059c3a690d112f11d367ca874d12de40f44c345db8bb635027caccc702ce25bc4dd8add02ce331c8ec8ac120c61b0c8154a95952a43ca3a6c74d1f2a491c89951578a22166c2a786fb028249c23a6c3b90e9a3e540b391330aca157c53f5133930e3e5288cc2031461439621e85389f2b059c66389d702ce331c1dc896f02620d6c4688c6324423e5281ec55304120d345bd8115207940fe1c3919882cf27b40b3500584120a7275fc58d0b790a761a68347022a1a2c518853882cf3afc66390050772059c2c8910904d20ee41d583c921e61bec4c18687053940f6215853a82cf278c4e585d102ce431a75fc96f198e0ee41d58ebf1377144c4dd500592de0ee43a6c1310e993e5611182131e86433421c85389e87084c111803488d71b2c12285db08d6186a78cccc701322bb41dc83ab0792480c564496f8672459c4b74ebf8792480c55b496f9d6225ba117c3b9045d3ac61dc8333045f1e9c1174e779316098272bd0d914e51c7e3c7871e8cef300c33b8291131d2e7e1618b9e9c6b193431c477d8c82324a2d2c7830efa1692631c3b9005e4752581c58d0df52bbe02c83509533155488d4a97960618e20b3c6c32406484c0b383c9064a0eaa517c58f145d0e16364838522652a3e0e28a8d8aba170252fc121069921f617b887c946310ac2f64a2f8aba16f24f7c5910b262ad24e9c6c3067d2706328898e853b082414e49bb8772161c2c5832115dd26d681e857e931f174431c496f877226ec8ea44f989d613e2465c06f13dd22f61048346916b108423748798856342a3b6c01d005e490a1ebc18d031e07de029813a8133026492d81f707720ccc3d389552212386c35986e107ae1bb43b68321117a200640081de8edb16247588ebf1cee0354802451d95de162a1ebc3d707ea31d462980c51cee0e262d98588845f0e0c4aa421b8c9a47f20fbd20b0772) (q (ReplayFast.packedGroup 6 0x3dde8358fe9208e41c429e92d29edf180c7bb4f5f8212051c063806b20a63d7c0fa803508163dba7bbc2d10e553dbe7a88f6f1eea3ddc7b8860305a214f48eb8462a0a73d447ba8f771ee207a4301853d09a202ea6c3d053210241e47fa8f37211e039c1628d86a5ab326c10e8e1b05094b4e2688466a5a3078c1434e8d89a63a32967c0dd00e94b36171828ca5930e1c8eec24504bd402607c85ca9ecb3d9451d4e099c123ff42fe90089c13180c2ff90ae9bfb38240b98dfc9e1b05dc7864ebb91ca1fcc10488169aa71fec3ef820911011d2e174866a838f071c3a5876a81bf11fc06f85311aa60e1c676cced02b636860a78eea9ac7358c0ad814f1dc1358e6b181511b413ade01781349cd712d48ee4d75821604d26adc10302d5354e0dc80df0a6248cc2e54857877e063a3a4c1fd0509037e23f81b901be055c2b585cb1aa639e22adcdc10af236f206fc47f1ab635d406f8197033a39aa06fc0df08fe156c6ad803907c616dc0e388570e9135d60a785c31aa6056c72c4d5b83724a642e18d531ab635460a88d509aa7170c0d985350a2e051a2adc1b925921bac75d855b1aa614c475d812b08fe06e42e581b502ea051c6ba8151071a3ada965c6030f5d3aee6a9853108fe016c75d52c99aa614c402d817508fe23d44148ebb82ea05c409a81091d7635d2888c4110996118275dc15b02a2357a6bacd75029e3aea6a9cd531cd315ac29a4d5388fe05e40ba852b1aa6056c734456d8ada1b6a875c4870b09327e8db82ce927b0db41b2840685fb079c14882fc883b37746eb841d1bb51c9e3c08726923b24f40e2891c94e306ac0ef4a11a1d606ac0c6496b809a29c24b4c04d0275259e26f841f08dd00362ff8c9f0eb21e6c314400b80161184006801313cd259631f8a1092c7169c26b858492c3039467f807492bf331c3eec96b130e2584663855f12d51f6e02e823086170c2c1c2896a86170cc41c1830b12be259a185c38306621adc3ed87dd0d9609141bb837b079206c496389650c4e25a4235830b04463d0c3bb81110dca258435792c121e6258a185d11106154b1e11285d5258b0d5437585f28617255412f830b07c1257e311862512ca25a4112863f06b217cc2fc8115088e257c9608a4b12c54b0e0988b26a5831aa42c3858b084e0d0295fc9750ac626424b8c5670aca25c2190c50706414af60d680f103b14aee1c382450d9649cc30b84e70cd60b741ec8400a573433429952b58b421e0a959c2690ca94ac61ed8406a5170eec7c5524b877608947c552118c2612127ffc381226d3e2e1c08b14910b12e44424c758c8631d27accfef0af23c6a782c60b0bfe4202714c2c51c511c2620780490e113bb63c680149d8701849454eb389a2166232ec0f500d206d432e4e5b8996104422f4cf981fe065c0b5472d87e21bb20d3c1a70e59334e20685210865234610188bf80da01a41314891846209823b9c773249520e67b5885c868b0d14347482f905e21a495e92b51072034406685b31a4a224c0358cc711a222fc4488cd3070e3bb2669c06902960e1c6d6489199a601b4035889107ea33e41bf4cd380d6334c7598e7b029e396a759c14b02aa3b0a45fc893019a02fc03581df10ba334c0e28e7b02963b0a41cc82f0046005c09d81150aa6034406685b31a4a331c409883900da36a419c8fff117d33e619c8839906220e2448c06d00d648441ba482f905e261c95b882f912620bc2ae92bc905f20bc06880cd0b664af4449806f00d6164c67c8f0502963aca417c023002e04ec4498cc7105e27b4451482f9eb2224406880cd0b6633e444980bf00d63e2c2ae8f05029e20bc7cc4f8b80de01ac776908d0a8641fa7acc0d1019a16cc6d44d25998e349495b8d25114615744494d259eb24ac439b92bb01a203342d992b9112601bc69281c51f1534969588d249eb34ac439b92bb01a203342d992b9112602fc03692b303be07147ac52b38e6e4aec66392b2a57b331c45152bb8e6e224c36488d0a573331c42e4cdf9dda337c6d6472989a6079439452b78ace224a958c893256e4ac244bcc8f112d4ade2b38736a56b331c40952b38d721bdc30586cb11dd224644985930b222242958ccc7070e224c06880cf019a4ac447e85b311a21b2c477866d0ca64252958c06d00d20c7413252af888e342a468c5931145224e4688892a55b1b2c1c18cbaa557189436952a98d561a741bd52a78ca63bf2952c47d0a71234666388d10abe1afc66386d511a12d065a08074a547190c18b8680a543028c15f529f8d9649cc355837ea53b1b2c65d4c4f888e313a779c3bd1de5011604f80449a830eec6a043a38c8e3c0a070c6450745024e0708092a38b191c8e244ff82123b22244c083091108360cd820c84eb09d427f51d7a3ae08ea394c60b0e5232728fcd1f907d94a6e110861ca53315ac2e5471987821c6294bc5f1238e30da94ac0f922c94a4e13f83aca5230c9c947c11b069132de287811d0a49303e2ea8c0e948f0cf419d86cb196e17542358c37148e3ac2946ce9f1b56052c775528981a603543355287879a1be2942c0850112131a941c0890b154a063378680a4ff09341bd40218772021c06380c9149e0082074c0e90149004612b8249002149f61018afaa4f71aac34e8378a4f316d42e551338d7644ca93bc3bf03a6064a93ac1b507c1) (ReplayFast.packedGroup 6 0x23cc6bf863f06261fcc3c985f3092a1aac884883d04e203cc128825b1abd03ce0438d990bfa03cc6ce479383ba331c6a58d7f06261fcc47988fb01960224043824904ae351c138883d236648a470486590f2636263018dc2892b07746638d4b1afe0c4c3f988fb0c7e23cc35985f30bf21aa494188c3088a21cc247849504e220f450d83c799260f1a24ac089010e366c1288494878f021c1e38d83a3660f245d44d7f998e23cc47d80cb019202f404280290032021c3348323120208ac32392d31ae208843278817107a0af42fc83c5088a111c96087d1027a223c461812302c639b26bbc3c517c135c60438339075d357e7ec86032039352e8c381dc9a8f36643018d889a47348c719455b810a021c2ad8d5f1a8e0a446a54d5f85260a546c14d4584a6186a603c085010e301a464cfe70c06417a2a5c6a11c61119e6eb85e71bc5077666381dc876323b446488e9116625f443541dd91ca0774480862111e61b2c2a541dd83ba032c064808711f60ec41f18d45236620f41e6846707060cc438c87f304e2357c12288f30cde35be32c902c9abf031c0148fc088cf021c8d9883d010a00640158d5f04b20934118825706ea190c15d83c50fa243e42338bbc9abf02140438d5f1acf0c4c15a4d5f810e1fcc75d82711f5135161f188e50196032406380890032021c01583e1149e286c19c87d1075e1fcc75d82311a8a357c43984fb11aa16cc93081c324723d326afc089010a02347098d4d9b92123c97e888e9a8b031c05e81d6876323ec06580c90032021c015886122ce0c745eb883d0fe609c41d88ebb04624b24479866f0cb23eca1d8c86122ce20f45eb87f304e2077447283bb1f16093427b8873076223cc96f861899eb09346144c7b98f60dea1d8c49525fe0ec224ac089010e40d43018fdc876312ac472802d0032021c4478455085e40bc3018fda83bb125467a81dd0762006401585fd1a8a188466389011a9a0c741c38bd704ce08c41dd8d7f2331353641e8861079a456a0eec0c9018e021c8d98a1b15ce0ce452783af03b9351666388e483bb00640158231018e02f40428cc70fa2353475d8d6f1a8e14040ba81dd1aed33d666388f28f2736243198d928a97091406580c919e9125624a8db307920ec466388a70a96151c37d44959b66032c0638089092a35c42d9858b0d3e1aa430a86c78a0237f224ac495018e00a40a344958bf60ec40448d5f1ada35a42bc84d108221b1c24a879323ce1182363cd6d011235a46af85790d8e309446146c78d8e02246b480851a8a00b400c84ab095a359c8a084549b7b021c6cb4db38196032406380bd0d9636ca6dbc0871a911cbe1de872e9b67091430d86ab1b2b31ec1bf4d81876e0eb26a6c8611202032405e801900560c8c3f982311d760bdc6c14d4987660eb250dc087076a286a688c7ed11ee09c441a455b9a92360414b8d94876335346888da70ab60ec49418d718196031c2da43b18d3e1aa4356861b06c235c40438d991b660ec46db455b9ae202242ad4db7873220f26a6d2fb198e02146a680891b7a2394310890111f64c046db84ad09ee21ca980c4f7005a0064439845525ff123c97ecbf71185156e2c4855b11854bee479838b1b4d27ae32289eaa58b1a7435092c4922b113448a80e0a5f314642c5523f8aa645da4edc3b7247d04661958119069127662738276845f08bc4ec862513b54bde88686168473079411c52e58d160d1a6bfc3c922b5248e49181210d621adc2b289ca92471ad435b89b312461ac435a85671511248e35a8a7f12464b9435986950d221ba435886b50dce05340ab815915122a0463685071afe2a0c66e8be318662d0c0e881ab04b6094c12c82b724e6185c23682e318f535fe35a86b115124b946bf52ef83a6172a491c6b50d6e4bbc2b28923023626ca25ec4bd08a94bd6242860781de130430352f388e23422977c6b10d6e4bba978c02d08dd4bbe4e586b10d6a2a240918932a5db1acc35886b515454bae2b286b30d6a2a7428091b10c462a4a974c9290242243a551caa1155618845524a9d8d661ad455186250c4e2a72551c6b30d6a2a7c3118aa2a5cf251c310894ca5cb1ac435a86b725ca272c0908a88a5cb159435986b51502189c543850125c7159c53f4cd3808e334a68ac5430a823452970c6cb06fd4b7e326898ea5bb1ad486e52db8d6a4b661bb837b0362455c0a34c6d841231b296bc281075d4b5602980a89a7b08843238d3ca5a7088494dc6470be5490e01c8ec2a3af0ca41a4412587ca0b1c09250798dd6063a838c6b520d71b7c37640e9809603a2829c0550f21412602d8532a08f194431c4f0d8c8e4a6a6fec4e90e9532ae6558f0d1bf93dde32285f89ebf12e402987909eb304342c34f3587062c52797c08705c64a526c3c6e9031932ae0bc8dfc98c72b3c2ac8aa48b730b4411d44678212093412c846703663f02233c04f08f2120c12c824d04ae11fc27f84670b711df634f8c628b73424c6c38f7888cf04240a38195080e3d7c2338ff1209e41f4837908d05a2180c07384d10015119e0848147032a035406980c7116201ac7bb904707ca1df42338f2f1fda0bac80e81f5219a4b52233cf77208e0f942338f351fe60bac81181f51955119e39d84d10b7214f451b8467146a13d429992431eb1411e7f090512092412c268840d1edd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c06380bd005a23540ec8131002216c4527864108aa2f0443f886310f622e46e4886490ff21fc4668dc910cd218e0798089010a16444c3908710c52f064f688c4949f0eec7ff80c7017a23540ec8131249604541f580f31782189c45d88cf17f2222a008d28b186a1adc0448011149e20a2476c6230c4e23b25e0c8ad118a2fe44404a4f81960324044808500a22444055824d08f24672008c011169123561dd8fff022a286c92581d307d606e428080f311aa189c4568827227a1f1246ac835117644f43e647e781e61fb431387e691930eec7ff48778abe159443b43eb984a171c1c440f381e6331c1f58389118522465fb80850052006438ec13724da04ea2f0c08524d90fae66383eb0fa203cc46a85e10786223c7ff811502621c72447c3c324751c765fc888e8bc3331c07983eb0bc220f43e888d5010a205c448818b17c235dc08a83bf0fe621840e2912d23f21c72448c1b9198e03cc87888d48bc31f442d6c3b903b90fae66388fb198e03cc46a81bf018e02f40b881d907d60214043848f10e616b478585e1143620f413887f3078219245e045e182e200a400c8817026a046c72e45ad91aa06fc06380bd02e207641f58575019600a400c857902c620f450d8817026a046c2d68e7a87d705c404480850052006478981630ece20f450d81348713032c0638089071105de14a82931d0103ce07980cb005a05dc342846e84df0ecc7db41778a0205da136c3130d0105de13681770fe609bc1de8087010a2f3448088fb0ca20ef4323864911ca21cc8bf92bb091e4b044614177810e09bc573883d11f62ff43e889010196032404280290032021c13886510cd63c8c712816302ee230c7488bf7026d09be48080cb0192031c05e8085010e218447d826f079219ac1f08a4f0ca235c43e887f306460bdc7178f2b02ea0faa137c861010e46cc137883c8a97192486e426f91f624041e684b10d86229a136c0f301964bc2079c26d070a03cc136838304de23cc430924b07762394310890123320f245d488fa81e709b41c183310e3209bc50d80f300e20e1441e88f30fe623241e4889111aa152c4728621120223ec13885e1040613dc4398d4d1ce117861338b5505da1f440e183ea8a9703cc136826f07c60e1450d883d07060cc438c87f300e2178411288fb04ce09c41768d7f053619c42a5489184da286c079826f07c60e1441e838306621c643f980711122089447d826716aa09c41768d7f0fa20a6c27d808d10e52326136838306621c6413783850fe623cc50d883d0196032404383cd11f619bc1388d6e912309bc47988e50c421404480471d810a021c6fb83991c0d041601c8105259d09be136826f071e3082137c26d01e601c450d883d07060cc4122871904ca098c3f982ed040649a447d426d81e601c406580c9198e09b4430826f0e3a09144488619063a19aa38ec0f3198e09bc3f9808704da2184573883d070e01c400c802b11e61c7418e82670462259447d864d0f37174c1e3471d998e23cc13787f3010e09b44308ae7107a240447d864f8ba6193c1e3c2710c7109be0798cc704da21841c38071010a0c3c5eb8d3d04ca240447282450c4223ca136ccc7102e0214043826d04de35c41898d5f107909be1f18cc7102e031c05e802d00520064015826f0d9609146598ebb04622bec41e80210fa204d40eb8cf484df331c479826f198e006401588e51d7608c447d8cc70fe6021c1e3883d04e23eac2fe898e878f021c6c1426f998e23cc3f9826d07c61784359863f11f609bc176871d04e220f41e381dc8e3b09b433880f30536152e01c862f259e1e6c38e426f998e23cc47d85d304da18fc6cb883d04e238d4340426d87c603cc663806100e2032c06480bd0112021404389010a961fcc19182f7112223cc47d86690c9e419482f901b1e5638bc46484cb082209c4136826f01ba00e46cf883d1dc60db48d94891803200ac3658245196622422a5ccc712020f8c6cd88e50c4223cc12286cb0a96032c06480c7017a36641e48d949b33331c6b88d991079366e3238221180e18746bf4d99902e021404383e715f60bb410182b49abf49f415a4d4b87722f82246c48d1cbd351e7028f0902ee39ba67ac1bd023639ba60ec4cb18391e4e322879281e7331c0794793888a4a122adc82304e222e224ac2711046123c40d41dd86723eda079c1dd01e6301c6a5808711f623cc3f9879310c2156c67a883d04e2351c24a863f1abe09646cc4cf59a9623cc47d80f30196021c8d983392452442437586591b2e232417b89008ab71e4c43081dd01e6301c3f98d4b11e623ec06580c9010a021c2ad86691202193c17b901b1c5e368c14a824d1f75156e0ee80f3180e1fcc47d8d4b0c7e365c41e827119ea156c1258dbc99eb0214043825319e9365e0658087236648a4340479383ba03cc60387f311f6021c8b38387107a09c46cb81dd01e6301c3f988fb22ce20f41388d4b11e6032c0648085010e1e4c1268d9b0cd22404327901b1c4a0a5c7d94d9b8c7e366623f85f88f2707740798c070fe623ec8b3883d04e2352c06580c9092a19bc4b244959a9623cc47d80cb0192021c33489010c9e125481c40f39a96032c064808701e644e48b3831d061e23ec479883d0cd224043f982710c9e367481c8251092b180c7ef40f39a9607740438cc711f6) (q (ReplayFast.packedGroup 6 0x18f60008a1b11222fdc40e811d037a16b61c18e72889b08145fb87bd01e63d043df430b91921ee45e98a1b103216b4226827110a908ce42a8847107e0fac40c4205800213dc1028233061616b450d844d1a822154423883f10962fb440c444d9a821f62185c00109ee08141198a1b011216b431e876706161fac3f1844d0fad1d9e3d8808710ca206c3b38163037a3c2a3d8c085011a156c3d88833037a058c6fb455b810a021c2ad81bd1c0d1ec60468089010a123c0de8e0e8c7b1f043db87c50f761f2c5f687b28b5b0214043864317b111360b181bd091e3c4a1f5c271092908ce27b8117000200a400c8232840b13dc08b8001005200641028233826a047a102c2050c7e13dc0008a1b04560fac11987b70f761f2c3d98271091e11343e1863d0d123102226c63f089908ce50d8001011208cc18587eb0fae123c0b18c011e2606f441487d88467286c0008089010a16b43b3808d046620cc2478e0f16e206f4414881884670004042816304e208cc6fb81bd105221523b3c81b04e221b22d6ca1b010e125440d816317e23c2c0de8829107d12560448085010e023470f8dfb091e058c41943eb9436021404387c110ca1f8c046855b1c0e2d7c0de8829108d081627b8117000200a400c8137023e286c11582050f821f8c2ad8bd2840b000408b84f7003200a409b811f1436022404382050f6e1eec3e587b3091e09c41c1901e840b286c000808517a60f2c102888710da20cc3f5811d011a058c6e9420594361254247830a823f1ffc3da87f91016123c1e54117822e046c079811f040a0064014834302e204d400083cb1a5a2fdc079923f0ace140445588cd091e219a1e5c089010a1d9c1778f1302f2380208bc11f01e6000408b83cb17c20ee4042818b022a159c280883110490f2e2af87be822f047c00080f3010a0f2c08b818b219646b4101925d0f910f2e08f8001010a0f2c0c58117822a045a1e5c0f3010a021c3e291a321961ecc1018d66840b0d0c00c802902760fac000808503162fcc079820507960d241939149103a0d346b88d5287d708140798001023e0d0c00c8029027602140c58bf30b5a0fac2b287bc8b5b159444343eb85de2f4c06580c9010a18cc73e834d04064974337420581e6000410242ef811202143b38e66823f000407982ef023e08161a18019005204ec042818b17e634b208fc0f3023e189417783eb040a2fdc1a18029003204d42d68d2d02361f2c3e48fd5104e1eec3e1848f218e1efa2d6c7c10b03046c696444d888e160460543eb85de03cc08f8627000234b404281150236062c3e242ef81e60bbc43b43cb8aca2202177c0f3023e189c1a180290032081409a82ef0abe2262177c553113909be2269284840b03cc08f86250002021483c818b17c204541dc8349064e0d34415916b10c5047e07983fd0002045c04281150316225208bcd2d01e5000645c800101e6434444f4001800206e407986270f2622642af84f50b822312008c0f31022189c31288051faa2022000c8b900220fac0dc80f30112021401480191006000440887ff0ff2189c31288051012175440592d3091e1f4c08b81d3026a1ed4413808d17e6379a08bc7f705ee21fa000c80311720fac0dc80f3018e02f413781d70002045491583b9078a045c313811f195e212c09088271085047e08a87e70242209c3ef41178112021404387b110b622ec43788350fda0fb408f811715f60bbc17a83e905220a5c10283cb0912387a000c8b904de031c05e81d700020d2419385ad10c5077607988bb0c4e22b2000c0f3117209bc1f581b900020774428883f10de189443585d525a632bc4af485181e6123c42a88f70c4a23a41f685d505ee4b4c3f541dd81e6211c45d8625116617549698caf0fc5000613780f31172022404381dd11ee0004312824511d1077607988b903ba34b41fec55f113d077607988b9018e02f40eb81b901920224043862507fa0fb442885d525a60c8c3ec8e95202a061413881dd10310ff633991a084df200c0e9826f07fa00640148011026a209c5f9489582361f32413c56b11390ff600c80290022200c0e9813507d6022404383871cc63a2c74e882707ee0ff41d68e990732208c40d848f1065209e0428ddf01123a740438e8b1d26301c14987eb0fc6123c4af426f803200a4008880303a604d445c83eb011209bc45d87cd02360e1c7318e9d0af2438c750426f9006074c1f581b901e6189c3e288ad02360d2489e832504de209a401c1b901e6200c44a862711aa231244ac8b901e627b44674803818e02f40ef8803010a191c779480381e6031c05e81d903be00440dc8803144a434444a4a25877e00642b392591a59200e40188d58ace170245cc01107d606e407980c7017a14040ef81d911aa22e440187ff0ace289246acbd7013122e645c82ed018e02f428081df17ae03cc0428087070e27b441287e515f6080c1488c289173031c05e850103be2f5c1f580cb01120214043831d070e16c4808904d1e4a414471385790fc6208c14a8afa90ff0fb43fb487b81e6212c313885a80230fac06380bd0022075c1e1922b02620454079887b108e292c421487b87d6004406380bd03ae0f0c9158115026221ec0dc922290f7286c079881d1496208a431c0f3104e189c41a4011a5160064925820307763ffc1c083eb01e6) (ReplayFast.packedGroup 6 0x444c6f347bd851a328c14347b987260a320a1c00b034e050c6f585430b6637a42e287f91ba9181630287791bba0b1c3dc4605804637641698def0016137430247398346374a231c00b028d08ee16985470c161ce205dc33d022249aa009c2dd22c9002e0058ddd00261ef46a1400b9bda004c6a1800d1baa1f0c6ec8195058a039c241847908fe37a46f28de30c061034005823b09a21d646f5878d0366118c2a18dd0802737b43e18dd910121ffc0718dd5035637440d78deb035a378440586030a8e3dbc00980ba8fff20243e18dd9032a1ffc6f2860300160b446f081ad036220120fec1fd051920264048deb09a2202e6f287ff88ee1ffa11dc0b90f863764301823a901306cc0d788059ba21fde0a78dd48f8706543e18dd5001a06ac0d781ad1a862da46e98deb1bc201fc6ef824f049637746eb80e5058e00f440247c38f861fda402c4771bca134476147c3829e1f0a401c0e701ca37540068d4289bf0b2426f47b98f7237823ffcde916d2056c0d58dd48ff711dc6f247f9829e1fde1658d428fc71bd46f54779849e377a26fc67306050c56037800101b22d1416082e505b6376c6ec8ddd03d21f8c0f880e50eb21de418a863309be379a3fac6130fdb139c23747eb81ee09da3f4c2e709ce19a2314cde3081a18a23f3c251080d0036165800c88cf0b9c4ec42cb84a6377a006c00d090637a2006c00d1bb237b400080f100d211fc6f184dd08f2379420682cb1bb6319c1718de1072e37ac2688f6e859737646f684791bca180c006847f1bc6000407880690596034c1748de11ab21d643c68dff0a7a37ac6e98b0d07c60baa165cdd903d20b2c26e839704ee37446f58dd30a82498c39c400d88fe37b46ec8def08ce1ecc00644679bda19cc3df400d9bae119c00647e38002180c2ff8de513e237ba3efc2c105b237640f4873983e21ce464647d9821e44823ebcde712ce37923e9c0f901ea11dc6ea8d4302b637a23e6c7b31bad1f2e8a6823a8c0b0b141658ddd0c0a376a3e4c4dd1a511f1613d8b3c8f87377c1b28dd08f83180c6f6465d89a219746f547bf9bba1ef612d8dde8f770a4417f478b86ca377a314c5fd08ce2cbc3c586288f730d846ef47b7810235723dac0011bd919762658de701121972152c6730bfe0a9403f8dd2854b0b1403289e71a3645b40f181e91bae0a3c6ed82a513120e9c8ea44df89be01bc2ff8b451bb607a46ac879723220a4438a8dd7221e12d46f182ad1a861ece12c8dde8f630d8c6ef47678b8e16ca38ec24b1bbd18f664e8de4838f1d4c1f2819b038d17861aa913700b204da2d8c565152516b67aa8a4c8ab73dd46bc81531d7913ce0a9815902b6394a25ec971257d12562798af50ac62aa21e5c40d165d0c2e6e28afc85df34fc68c860b18fd08ce02e84548457015c35986b5045504f602d813c8457106425e420597aa344c5ce8d15124507760ee85ff0c0634720eecc830bfa31c208fc5b10712036208bc829077e04e2079c5d317f50046098801081bf09141324011878648aa000c0f3010a000408b820503ba004406f811f0ffe204440588910c4a062c40487b50baa2f4c96982710fa5047e00881dd040a000407980850052006408f8891061622ec31288b30c3a3a9c83c8447026d047e0ee822b01be0e4c0088205000203cc042818b11921d9c3128233044a303c375864506b61ab494187c10fc6211c432808d0ab5037e008800101be286c41188910bc223243db863d1031037e0088205022e000406580c9010a1ffc3fa880b17ee22446868bf30f6a0bbc5e986330cd639f2008c117000200a400c857501be047c3fa80111a9604d208fc0df03ba081400080f3010a00a400c8a1b106a20cc312882b044a3f5430e8ea7103641e4223848f0f6e04dc1e540df8aea037c24a8011800202140c58205022e004408f44958002037c1c981dd040a03cc11587670c4a08cc60786eb089b089479a4233810a062c3e488e917fe1fa206fc205022e000404280df0466204493687cc8467037c0ee8117000203cc042802900321894119871c861708940ee4233810a08cc3da880920f2313a119c1310f9208940bdc4471d4d037e08a839303ba08140798029003205c40b18135026e08ac137830b0c4a44f40bf826f0aea05ec0df80df249608ca06fc22b0fd21f943ec85d501be497a185c7ed1a221254437426f8c8a09ba0eec20501e6032c06480c7017a0c2c3d88a1b10c611340ee85ad0c4e1ecc3e681630f7204540bd885b071a0cc4365824518f505ee0de817a8f73081422681dd0f62286c43180f30b5a189c3d987cd02c600041c18bc88f671ec400085e08b5b3024079444d840a1ec450d8863000203cc0428bf71122062c2d688c910f61ecc313844d0f891ece0428891031611343e647b1840a045c07988110c4e20123b3c08503161f346888bd28b5b03cc445862711010c2e079830b11be189446d430b91da03ca102c205000202149368001010a08140c5889120f2045c01480190ffe35dc5f0813b0fa60ee43fa880b04e20c2c402826f0ff2123c86a8e710c9a486c404430b90162fb427b87f8840b0814185811701e62fdc84487fa889b06f41f1889117a60e4c3b3430b80020814448830b089a000404281bd0b5a0e0c65545ad800222442d64767912203240638085023a39741cc83e11779))) (q (ReplayFast.packedGroup 6 0xab45b4847d1bc503167978dcd004e13dc1a0400f81b60b7c6ed82e71bde0194401800d1a8637b4339871d1bae003c06286330ed2379c17c8e6b0485036e036800b234a379c0b780db1bc905be036800b09b205ba06dc06d0016036c6f584db02df1ed406c40db80da37b4032800d1a86002c00080d909ba37bc2fe82c90e72269a062c2c30f7501966ee8ded046a0194000800b0bfe180c6f78de505ba232a032c0c5001a350c0368dd900d6019406d8dd704aa377a06dc239007a1d6a062c23501b637bc0068d4300160b4c0b791e31bb603146ac91910e2a069c6f284d30f5d069e0068d4300ea00fc0568de308e62da20b7c2d3000200346a1800b01ae13240b787af0de237920b7c00d0189036e000800b002500363df87b31bda05bc6f7800100d203d400580db09b203646eb827d1bda19cc1608803001a37542ff81e503e21e5c38382910ed2376c16782e11bc105be6f6800100d203d400580db09b2036440182ed001a375417382e305d237646ed8de107ca1ecc6eb841d04ea0bf206dc0f51bda00040068dd500d2002c6f280db02de37bc26e80d905ce0b8c1748dd91bb637846ac87070ed237cc3e6416f9bca37b433987b308fe18a206dc0f51bda0004034800b0c0617f46ec8def05ce4592062cd4300ca02b6031846280cb038c6ea88031bba002c6ef83ff15962da2009c0fb0025018e6e98063018a37bc011802900160b7461680c509ba37ba031cddd00c608dc6f280651ba2008c014800b02de378405684c90cba036c06c40ad9bba200c0628def00ca37440cf807f046e379430280fd001602b42a385431bd61f246f4416f80c6200c017816f054a08343dc8dda82df01946e880230052002c26480d9028703d406dc0f9015f1fdc6a14063900603146f780631bb201946e8819f046e379430280fd0062035c17482e31bc2376c1cc80af100a0a92062c0c51bba200c06d40c5818a035c11b8de500c6376430580651ba2067c07e800b05ae0b6c6ed8de103d21f7c1cc823b0a8608f46f58de90ea2464c1d2816e81b708dc6f284d300ca37440cf860500fe018c18a8dd8818b08dc6f284d300c6376430580651ba2067c03f86050c6a08dc6f280651ba203f401180290016036c06c84db09ae37ac15c8de680c708dc6f280651ba203f401180290016018c06d88031bba0b6488680130db2135c6f78deb1bce37b42fe82b880c703140328dd1033e01fc11b8de50c0a018c6f78ddf04a637b46a185fd0ddd018e03f80651ba2067c3028063018a1e0c88082371bca03f40d38deb09d2050a062c2371bca019401180290016132426984d11bde37ac17380d9067a044c28d80c4841b08dc6f280651ba201fc0cf80fd0c0a02b42a18de90a8e37ac0318993082648948c9820d07a605a46ea83e302e2195a152c2371bca01946e8807f033e03f430280ad0a8637a42a38deb00c6264c209922523261d741cc89a302e208341f186571ba909f61658dd884870ab46f1423780ca11dc23c8b691a8508d63bc8dd8815f1d0c38381e90469019601882371bde090c3e98761046e37bc1738dd905c6376c0f4860500ca1f040f840658ec208dc6f782e71bb201946e982e91bc20b8c6ed839905ba377440180af01ae01fc30280fd00621d443839193100a47b2121c761046e37bc1738dd905c6376c0f482dd1bba200c1748de101ae374c088810f0c0a2d345a585fb092637943db839b03e108de3b082371bba0b5c16c8ddb1bb2090c3a8827d0bf6356213ec2430ea21d8411b8ddd05b2376416b8ddb03d218f43b080d7006211ba121cdd30ec208dc6ee82db1bc20b5c6ed839905b237640f480af01ae181407e803123e2464c13e816f0c661ffa11bc2a51bca08dc6ec876101ae00c4121846e854b08dc6ec82a51a8601846e9876105ca378416f8ddb100602bc061807f0c0a03f400584d313261e548db817109be0f8c1f281d71ba9137e40184df1bd90a966e98761046e37641728de105be376c1cc8de1001a37541f2880305fa09346eb42378c0a08dc26987c31bca17ec23884791bc6350c3e582ac846f019440180af1ba601fc3028993236e08dc6f082a51a8600346ea82cf0ce637b2152c0af1ba601fc302876101ae00c41528de5062b182c31a42a588de17ec8e7423790060a946f640af8ec2035c0618dd30c0a008c01480af016e068c0cb81a11bd637546f08237001a0b946f78d431bb20c547468de4862b002c18a8dec8ec31d843d88de08ec3374c08780fd005e0f243b0876b22ea1e2c27484e30fc637aa3c5c76b22ea1d843eb8dd307921e2c6ec8111021e00bc5a68b4b0ff217ec2498de50f7a1ede0d0860501fa00c41cc87b7100b05bc26587ff8aea12a46f347f98cde1d823f1cde70f5a0e643de47d38fda37923b5c10f0ec2374c0d0807f0c0a1e2c6ec80650fae1e0c01480230016132406c87d31bd61dac3aa83c9005e03e436c8dd51bba0f9418186710cd217ec6ac87bc8fa713443e98de48faf008c014800b01b645923b0c0230052002c6f7876101b6036426d87e28f7b1ef46ed47619bde1e2c6ec87610bfe37b23e1c4d3099e1f5a3b0cdd303420f243c58dd900ca043c302802f0f7a376c0f483990ec209f43198de70f6e00c401180290016132427c84a28ec301fc30280fd0ec247c48ba922502de134c26785751bca) (q (ReplayFast.packedGroup 6 0x224c0e28ebd109a228c2a385b319bd21360358069046a154c39b8cba909321a411a484582620f0c29c86ad06ad2106036806b0e820dd241cc571105d1a16342883910891a1642088590d0a261c42e46858ce20344067806f00da1a142b8884d0cda194c859900b0c06430a420c8590ce20344067806f00d62114420885d0d0a23dc426866d0a7a1504953484190b2154c422806f00d2155c42089070c4e12142238848920f47bc42248f790b21a14678884c90b3211442c85011073224c663883891db016c8ca448d888a4792093c031004615240938f3482f305e4246489983f60ada0bccd4702f205cc6fc4391872222644e648e98c8a187246fc07d0106380246dc0c714360f821d4c3b7075123562b5853a919f433429c48cd919a3bdc2668efa919b13442658f009197464c0b648c58a42011c21b48bb8dbe1abc45cc51b0a3200d2305cfa11f1a182c7ad48b7a19e22ce57b8ad30aaa2aaa458c075105600ec00548ad92fe45e41bb47e1810a0ad43f048ab810e39d244fc0e519fe0ab244ec0dd1d1922662cd89c2912b425c7828ff49123002c74782931d2d2216289851b026d05de0bb800a90ef266c4d08621132921be323886f238a30da2a4c383164d14fe1e2853f125224cc1e08e4d121d14fe1e288910a7e152429c8513124224e44998dc7129515261e283c1121e0edc84589168a7f14fc2b588848a7f0f144a58895112222141e083b7122e0ef4499890f064e14fc84585348a7f252c490850b0a2624e48fa848f0d1e09cc2c6853f0a9221dc77f48958ba2174c4a08f0d128d224644284fb078a0edc48b83bd123e24cc4a683cd0d8612c44a5488b8a2e04d2443c23f04c522161e283bd123e24fc1db89171e9624ca3b5c6eb06261dac34048818ac632da3b5c3c50dd608843b58f0290ff088418991830d021dae8e286070ed521ee04282b490df21bc2f84879805204d243bc5cb0356219a437c7a5045a17e2436d1c521f921ae108821f0069219e80481d70b950476974811d023626fa432c3271355218e57891ab15e90b4637592c10bed0b3616882cd1fb1216e0b9922290ab08848c148518386488a353c3cd073d07f635086990d4e1ab40fe454d8a22166c2a6479781f21e5a425c1c52445211e24f92f89087132c68b483f8c923ed23f4c6130fd105be1e0816e80c703ec031483583562b2a419d18f122120b654e92ec905700e4967482989ae2212412c4e31db1208e29e8eb2903b05cc67c4021805a0082051c1830145206e34d86a30cca186c27386df22261d2c02848199a3e2a2a408c33d22ad202e07284648eef006c3bb4809829a4922010c01900412016323914e90070cec8ed47ff80b244ba3fdc1350272016c39d47f987de1bb2395c2d30e551fde34f8e1c8fcf04bc09485da8fc7142c35488790a451f7e2b788b08faf190c96e47d381321f363248c928f930efc18d81cf08111d8e3b192a28f8707d496644e5835e13923dec5d51966185417387ba865b1ef4196426b877e09ac11d47c18482091433447bf82c615fa3ded0d1138d1eee274866a8f7304540c647b7870e08ea3dac24521691ece1e690f28f6319247d247af8d66340a3cbc4dd01b51e5608e8c768f17191c1de830f220508e61de82388ef31de4583865916111de6328865316091cae269860b0e550a7e046829e8ed70afc15a83b725991d9e28085728ec713741de919911ce03e406d42378ca608da3b0c0f703bd1d6e1dc91d48e733d44766814f1b151c9e12486808e3b331c4c14713808610cc39380908e0f4b942f546f18cb225ba231c4870f450c360338462815b0c3405646ef8636102236cc05904c510a6097853108511b1e0da84e90d8e16ca33ac6ab067a0cec61b8d0a8cbb0c542ef9123003a04d232bc4451eed18f61a98b588c6b13345ad4629831e014c0c6460580b201540c8455b8846396a26fc0831839124e3f390b481d71c3c91483a8814703ac02980a288c70f2c2698712889f4a5c8e387a5186e4942225c44f0a7110762ea844a882706f41f44405878a06321e9c5f30dd62c521d2d073204a0e6479b43a18782087479a438187760cc49458381105a10021cdc6af25c204440a343158062007c09a42fd85fa0474090890c85fb249c08d89bc854b363c152856525c50b7e2b291b080cb01947168e170522388a165c94d0236279215cc6eb08010a966c78ac11b1e158c544427d9562164c56b427593de2b6a121d28d048639540ac8d648487054c0a68d56847b1a7c356837884770efc4fb4239862e100211bc6210ce908d6676855a841b111c29b86a91a1507a61e1876283cb10ac2438044834f4a9429a416f845204cc1ad4143a4721bda092c6ab0d3a0dda06dc2e916fd031609c8be4815f05e409240ad877e1012032c06520320a547dc4065852e0a4c7d8406385ba22da007c4b91d121e42006c4b9014d002e0568dd1028600346a180ad16d21fec031800b001e02dc0a380ae801f00346a180651006003c6ec82c50f821eba057c065001e3764162800d1a86200c0058dd1018a17ec06d8def09ba1ebc2688deb0ece02ba06dc00d1a8601940078dd9058a200c74640c580ca003c6ec82c5100603146f7860b09a60e8431a40c59ba201940078dd9058a00346a1800b1bda180c1d089a7120e379c6f580af018a376c6ac91910e2a) (ReplayFast.packedGroup 6 0x1fbe10b813e81430f1405047e78262152224bc31b092d005e00b88ce8fb3005c45547c5802e22ea3d5c01711711e9600b87fe8f43005c4354797802e21ba3c6c01710d91dd600b87e68ee7005c3cb426b802e09aa3b1c0170ec50c7e00b831e8853005c2144675802e19d22edc0170bb502b600b80ac8ee3005c8d24759802e1f12009c0170025036e00b80da8e57005c4ed4729802e482a2f7c0170f49047e00b811e892f005c24b45c5802e4ae22cfc0171e5d140e00b9294889f005c22744f9802e398219bc017066d059e00b8166898b005c75844bf802e13e21cbc0171e850e3e00b922e8717005c4f5435d802e319a140c0170ee907fe00b839681b3005c06c41d7802e140a01ac017006904fe00b90cc822f199c0ff40d1837a0fb2067c48f22fd03363d88ab2817f082438340a18c92027c15e406f885e17a2036c6ad0b1501ae00b8ac480d31bac08b4041802e3a142c382811171009e0518183026a04e40869142804b010414a81e7011e45643d540238fb2051a00bccc700d6008c09f80a1077e437c0378017019a009c0348455027e009469b838f0f4212fc3fc406b871e02840668069027e009469b81d3019d008e00b80cd027e008c012813b071a22fa034c13f002e0334011802502760e34036806903ad009609f80a1077e0e3c18780bf002e01ac92080d100d60094037813f01420efc1c787a10326131452a40d199d201ae01280cd027e02841c781d300d60d74067c5730bdd01ae09f80a103a620ba012c0170d6e0e3c09f830f004a1acc118806d00d201ac1f9826280d704fc036806b216901be09f8387071e04fc18780cf00de01b40358069004a03447738ecd1aca3bbc772840d0c0600fc1438ed51ab21d648c8878d0e2a1184059807481a301bc034838f071604fc18e80d1019e01b42cf8da51b4e362c206872b253a19b46d8459f871623442e2814f071e04fc036806b216a4a741e483f70e52167c7bc45c5827e0e3c18783e3019e01b40358069004a25547628fa31b0a0a140a78fa71e8e0fdc7de82eb1e2d0e2e00b80cd004604ec050838f027e0c3c18e806d00d20094131823119d2074c3b940cd827e028406880cd071617144228859105e1cec2da92ee8b8b0e2c09f806f00d20e3442c8484871704fc1c38447071e04fc187806d00d2005c01285c5027e028409888c881430e3c09f806d00d6008c00b80a1026a0e2c3b847878abe16023b8cce907ee0dd2050c13f071a0e3c18e80d1019e01b403590b525164a741e4866d0e52167c05090968e530e3c09f831d11fa3ca447740a1827e01b403590b5071a0e3c94583f7253a167c00b80bf071e04fc18780a100d21dc465f8e3b0e5236ba3b8c06d00d601a439c472985a62272342c40d086519de20687288bdf04fc3d0806f00d212145b38a508b8b08c4131459f844a04fc18e85c50b3e1fdc2e2c6230c4e23aa2cfc13f063a089446e438f80da01a4132838b870e04fa1adc3bf0b3d08de2f7835a83d304c40f486ad0a6904fe1c5813f0b8a08dc2a98676871708dc3b8813f846e04fc342813f07160e3c44681210706204a1c7c237027e0e3c4468237114614342a985248d0b0e0c42c45ef8d5a14e21c7c38f1071171609f85ef105e0e3c449806d00de171430c864d12ee228a2f7c5c5046e154c2b8856b1146223428692ad111a2fa440945c590d208de11b85c500da01bc30c80d1019e19aa11bc5c5046e01bc03488eb090a17bc663898711dd17be2f788830ab2226a2f7c42b088e235c2f78cc711dd17be03680690bde189c1018cc30cf519de3c3889a8b8b04fc2e28501112608dc068806f00da009c27b86770c32128c33e80cd017e077c44982370d0a07143f785670aba228a3f7c06f00d233f46be8f891f223db42658e288cef27b447745c58a020e3c4174237846e0e2e1c5813e846f19dc42e8685019e02fc035806911c608dc44481c51126140419187ef1ac508de03485fb00da1714130821d046e23f4280882e8b8b0bb418988fd0b8a19ea444c8e30b9e01a4342806d1112098417683ec9113238c034806f2232121243ac42b189119de42e806f00d212142238677114622342158559222d19de43a806900de121422280bf01a219dc284487580de01a4242844710ba140444480cd017e077c449868500de01b444681c50ac621d2444cd252249217635e8c8f11124aac42e48898d7a1b5428092b690eb3d5c7c486031f352176037806911ba1214223907511112136098853a908306344a4818a8ffb0f1415b47f78c4a235a2e2c6270c4223ba22cc3c5013e192415f41d7844a098a09fc13f00de01ac0348023002e075c3fb851f0276090c5f284590b8a1ff440988a30242395474d85471d411ff60358069002e008c28f813b0486154c46c90d10ff91fde0eb813f0d0a01ac03487f7111a216467688408fef075c0358069109a1fdc11a88598ad620ba3fbc0cd017e01ac0ef856b00da1fdc5428533231a111c35d86d50abe225c44d484d80d601a40118017027621a412141d783ae01a40358849027e213444681d719d204545f788a283af04fc42c88a3027e213442c888d03ae04545f74859909a32ec35c86d50aca157c43a41d7819a02fc59381d6909b033405f806b00d221340ef81d70ad604c4121484d827e1a1406880cd00d601a411a8cbf0ad6)))) (q (q (ReplayFast.packedGroup 6 0x24ee213873e908b211463142d385a63a32384c0830e11246e48d81c512750c163218164857b0afc15e83050519257e5ed88b9094525260db81d6925f09ec496c05b08a9236e140818c86b31ab428b8515072e0d623fdc8931815112e06488da866f0cc43658383048a0ddc1bd81b107761fea19ac3350f0e112c19b42e986621b2c1c1824506ee0dec0d887fb07760ed41744927854a15cc8474899871a0eec35685170a2a01aa449c44908721e1c09f8e6890ff011c36947818ca225da155c2ab15f110762b5873b14ea144c4b18bdb0872128a113c227083915962af8565150d15862b0887f136d15862b09196802b00543c08436900f121c403487f8ac245ea434c5671375155e54f8557158d203e22383a2901b04d401a8439002d201685e88be8ed722641304625803a08449504623a216162213ec27d0b223e4a16fc2df0c4616c2291c44908720cda229c64310fd0f4e3248164872b1cc493b43618ed62012197c43f23c90bc60698022824f099c1b082608203111c2b58100808f011c093844710d2040600088fd020214ca0f7c56b181623f4080c5150a2e0852023c89308a6049c0238625211204041c18331258e43445414101873626e2023c89308a6049c02389bd07060cc411292c7258a249a023c453024e159402383830662492c11289550cc22d5422683d3258a1bac35490e10856016c09b810924f60dec12092750b0e3c642914047824e114c449839b0d76272428689df065a19642b2804709ea0bc2023c32d0ba6203440789af0a4a1a3c31c85231752011c1ca81ef020210b4197489391261894496892e926309c4640863a925f21144c3492d88a6049c1cdd21b048a206c0008a470735224e7fc84531125249e33289bd154e3e5c1c18331044a0e844aa8973115a27f41389026923b0e1c488c30f06b524363239106842b089c10a8034920f3abc2c690ea8737175436586b31966185c236839a8f7b3a9c23e8ea70b9611c43de48fd8bea1aa429948f78bae17643c3478d8c8e1e3233ac0c301ae14221cdc6cb25121d2c1cd45379712449c28444538a02049c31f8001238e113c00d88fd088e04fc22981290a71114e47e81270c7e0004227801b238e04fc223867521c2114c43485368ceb23f409380010cea18fc2278031243a111c43488f691fb1b34152898691ef460c50682590c7e17c48c18a0d0d3a49fa477c56114c523ae23a824d1965238e0de891c88a7042409a8059000217e42f984530bdd23766d58e9f02aa3dd211cd2a30ee608e21f0d1230215045e3708116824f0f84280812691b3157c2b28a80908b15942af8a8287c3211431183e113da234246bc43909f123464c3855f1575233e1d983d5207d22fe8d38ad4917336a42708bda914713fc1ba488d8cba35d2052c629014a215a436c4a100660a12435c1c9080521763fd837a8fdf0f6c1ec86ce82df05bc3f746cf89e21b3a1efc6eb0d010f761ee83df01b11fee1988363028e04241ab4787826621723bac6a90eea14d2331d0490a690f8609386630a020f823b1c5650abe26ca331c001070e0c743b192c901be013c1c382450d9611ac435866304611b3e28280d887c31b3c093924d048a1b2c198838310da0dec1f083768d9f1b3c86889ed146d1b3e36689870d9e0a9486885670f0e0f243fd841312591fee60888be8f0f1e1c496811b037a488c5018ca7046e25e23c3d215117e280c32692868cc700bc19d8377111a0dea1f0c1b1241a0f8406f8663117116060da80d8824f049c31186270b02434456645818d96049c31388cf0d7609142c090d113921e1c83a8a868f0f0cc41c1837706f606c40a38109022239a22c0c8a3024e189c2c088830f0e4a4450447878f0e228a2c0c8a3068605c436588cf024e189c8688a3b023606f42c08565150e1fec55a913d141208dc45d89809147233c09386270002234486888a31261234646781270c4e434449889870aca2a1c45f864d0d76000446886271eca1be2468d21507ba0f7c0eb47a988921ea2467c1270c4e22ac4c348bf848a1b2c000900f0c2e1aa43ba853508e614e2455c5670abe2afa449d0d1150d049e093889288431084242485d825600d2093c625024e22aa0eac1d5070e0c6c20341278d96049c00088bf21a224bc1228387110611ac502886b10b91efe288859b0f7d22fe09390d1125e28e40de9223140a32bc4bd88bb8e82329a3fdc6df0d6a15ac53a8a210ff64b0408542e9a41a0f8406f82e9117311e48074127824e224c31288aba1a22b0a093c893108a049c1c3886904d5228e1df81d3070e226c20147ff87b2075a093c12721a228e2093c6bb024e48541e487ff07cd049e09389870abe271450283cd064e0fa40ab8348913b08ec44dc3d9112f0f6c0eb484593da2112123c24724e5049e36583c3066200040938383048a165a449d0d1158d22361ed81469113120429c488387aa0e1c8b146d98db204d2437c3c904d20ea2436c95504460e841da86b706721b8400086cb048a0dec3bb806b0bb62ab2435c33111922164084837a90bb4a444e24859872e4a2a422d0d1157120e617b91f68ddf0754377482f878a204e04f818e8fff19cc37c426b83a62ff413592ee8fef1ad486d43c1877a059211bd1f9030108a621585e8842f0f0429c82370a2e1454114821700690c46182831101b1) (q (ReplayFast.packedGroup 6 0x285209bc3a10452113437590e1045208941c1866100b60cc45aa895500d60c7c09b8109258a0de41bd8241155e11f423f8234889711fc133431f888e08a213dc4f1063d08a6174838304520cc41da87a712a908a611484f704f50d661ac853484f708a42808987008e21a435e85cf1066112c4c385530d7a21a4023827b0d3e21d4299427b9e6a1b9422583830cc204ac4c38331115a165c2a9823f07064b0c02383310d6e198496a827b005a177c357852f141a0944032855f0fc115963758241228a1c9a225c6bb04521b3428082a50da90ff6240853486470cc45aa837b246a0c8a1d8d2750b0d08a61748987008e0e0c0358229010e286c40f844b074908a611482230426261c2b28553027e14d444c91bc8453261c03583830aca4b0c2a983310cc2255409588d10402220406380cb07fa112c0a385b5047a219c299914310d208a41d848818706261c2a985650cc2226444048d18a261cec2c584190886257a35ec56711a109ee09581330d6e00d413d88808acb0ba42b2432386620ddc035866112aa48344d94201847e097c191925b241a04941004565930e1b3446c8565108a1af44fd49b386f636d412e491b838a06f449f46d18da222ac0e2893e917f2bfc5398afd23962b7a455c6d1123d228e71f8aa889fb295c27e895c913310e43c348938aca25b2440c1330b89216661287ab0b0d0d56554835513fd20ce10185ea8ff719445554795943a2c045268a9515f91d665548a7922362b42368c1bf037a292234dc13f0ff5178648d853795da4454564452595e2164c567432381a603041914421a35e14921ddc62113350e3629b89a0866f2bd42c98ad084fb44cc0a1421d8ef242520f0c27d04e901ae035850111920e3403581e104762ff444d41e180d64a2c1a783bb071a0784210806b07764a2c1c69139042604ac10e85e108020f2419b869b12023ca4479469b8d76000436945e197ee032c06382491f820fdc93c4421a51601ac1a783bb071a15ac0f0c5e103c200a444d84208a6f29ec555879512991086200824906e90d5e42289e6843b224c44c8c0a80d723241dd838d227201ac473919907b60f6428281d9026215cc152908f00021b3a035c06b026244e42b982a5043a011c1ab43718b5627da1abc38d06ae44e447b421d80d60e3489c8131124d02a6451840680d74a2c03583bb071a0d3c0f085e1021a02a41ed83c922720a942b983570a3a22044d940a9a2720a942b9838d06ae4a2c1ba8249080e13943328587211e011c3ac406b871a0d5c945834f0d6e14dc0548443228601ac34f86a50d52145406592d908de4952054c5370db604ac1c683572516088c112821d042602a4210869f06e21a6c1e483db0a6614742158439006a0ec436889010bd22392368cf2911551a6e095928b071a1a6c42c84390a651a6e05e80c703b227247e04371825614dc945821d044602a421086b90db60e341ab83bb06e20004023885908721cec4ef923920550dc609585372516087411180a908421a6c1c68357044a0eec35b86d106e222fa3acd2390ef24302368c6db13bd10861c6928b069e27341ed814706f609241268833084202f406585088843084c35b88590eb2108229bc12b071a0d5c2a9856f0a5a14dc50486b913b2281436849d997ee211c42c46d18b561b4491c866513b128261c6928b069e27341ed83d90a3a282400084be941316ac1c68c592472424a29bc56f0a5a154c095838d06ae4a2c112821d07761adc29b869b0d72277c1e483db06e2147445f804724721bea45fc8bf0812192c39648bf84ae0fdc45f49df8d7227bc1ba8249080e19944f884e513be2816023923913fb1de437b49ef89fe100a4efc6d113bd27663bc90c48a6f4a2c1c68357069e0eec4e683c907b6051c28e837b0b56093429b88bf008e0cd64ec83348a6f441429b49cd939a13fc1bc4881808e27bc440451d8a3a161a4fbd239211927c62728da893df3ca44a38aa5196e2b924eccf2913b127b62178aaa93d712fc32549e795ca2f1455249d995ca276457848bf9b5e3de40a78eee84fb22fc13e8621217922fe13e8621117d22064a68aab15d6220457b49df8ef248e486249db89ba2e224ecc59119bd27361bb89c98492101a47ac19711e9271e0ba8024847308e46834335866a337a4e2cff102a63b324dec9bd0bfe180c84149bd9fda17f47fb49b7936e36342fe8d92937738e47e28295204526e6171828484732f5c11c49b78bfe36224d9c38d211d2176018801f026d10f606180d303b10e06564859b15bd0cd6569859b15d501ae1dd88990a6614d421e812b066a01aa13ac9ef04e90d5e1dd83310d960e041ed824510b90d56138897484eb2afc2cd827483c30d541ab805903c123de3bc88f683df111c0f7481f8abe207a4d7c51312be10642c549ab908e13122edcb350bb61ca24d3c4431429216e353885b1061268e21584b29327011c8a9498194b629724bdca0f1efd17be09781290bdd24561f0813691ef1994848426f844a195a070c0e104de23dc48a491b923606f486b8a44866b1ab419a4041984a01023f0c0870fc11536361854c92771aa449d40698dca01a21c5c38b065f175c19748df80fe237a4b9c51521c910a62968428800b019c002497180c22d0226fc06709bd178619885e092c700fc2ad4493870e124a0e3c0e7038d) (ReplayFast.packedGroup 6 0x1ee64878c3113950eee1dd89a08f6b24244ab87bf130517be122806b0bde2d644b482628f57008c89181468f370c544b9443d863a15548cc8407087a441433783de8f2b222429a4787932206fc484476ba4720b423b1c0f903b107e63d486b503f2097a3acc6b5061e0c6c1fb8c530ff11c9e118825e8e331aa428e469b88861a6c11f837507b20f6c25f46d5877e0f6c43546cd8b5648e485f4229825e08a235dc6a90d5a4b6215ec2bd0c091a6e50a8513217204a403780348b2f0914365801b00ee11242cb82630d5a46e22f7c33d021217ba330c9e50c42278232cc9d70ac626fa302c5130a3917be12291888bd7288450a84490872120444380348bc323bc4c045c580b208c2095c12b231116d604380850575084611f821104bd15960e692b08aab091436584070f6a2af4764454981a60354337421f810e21ea02fc09b043e01dc224812f00bd14be017833b047e165a293c8d70b89141e8a1888b22ed0a86150826289c7485c41543b5876a423a24fd2890025113608483d688971ee4418435180b20d4409a444184120a62214c3870471108618e92c8876b141c46c8c6d0ec50e86271893a872f04a421441f980d607e21c6c3e311c5009e0298026871311fc3b5438589fe48c42e5438384c20d661b2826686af1aa42f78538864719643cd431f825e0642052c1d3077e0292174c3d5248d0af60d98da88557072495840ab861e02aa145c4470ad623f2137c2971c6508d62ae91fa844b025c80141438286339a111ca7315be123c57f42018c0a494a0a2c055055504de536813714c1050e2b3855f12f104de2aa8a6680d70ba40354133953610bc536412b8212165a070c057057901ae1c2812b00d501be3d5849f0b1501ae03584f700dd01ae0708145074201bc09b806b028644cc3bc8115063e1be41e684f50265050e137806e81c30804101806f01c204dc1d0806b02850806037814506620e0c1d0806b0446211c5fb82010f0d088e09b877900de13d413e4213a2661bda070c22501c1051603583a1070604dc3308203044a050e3bc831f028644cc9434143944628745cc8a28826727fc50588c7143104b65678a0b0c9e2b42037c383025a0ccc38c895500de084c3ad412d998e01bc3f383c3089a01ac09b8f3504261524096811502860a9409981450f56207c4198759120e46aa0a1c50102850516210915f14d5050e03781370fce0f0c79a8203089a01ac393413380d6223a037c06f02570ed41c1895506661c643d3406f998e051409586df06621adc09986d500de08940a1406f826e1adc09586df07060cc40a281330daa01ac79a83230dd608fc111892f046a146408a8885009a01bc280887080df44cc03787790df20f348af8bef141508d636f858b22761aba111d0e10be610ec354922082670514095869f2442217409982030d3a0514095869f0b16488420c925f003e00cc4b3848725061ae409b83a1022a01ac34d873b0616076c2a982351236088c2f08f7d0df21bec29285fd11e104ce09581450d3e488442e814502561a7c2c584870d7204dc1d092d5022a01ac099841d12be076c01982350516246c111830b1e923d8470586fb052a1494757899e861744d46d442238b5a1b341e689c122fd0516095806b07060cc409b86b70cc2080c109822504460514393850106160e2496087c486170e0c89b866100d604dc10182250256051439385650a021a7c18583750b0e06cc28e430b82560f2435c869f1606161a168d1330df50516330806b0a262fdc1ac85391cd2120421c81db072e2f940a2851c8287088c48a413382560894226895f08820b42095ccc700d604ac0998225026e22fc2938203022a1aec18585cf0bd60e3442e91330a021d9c2788143247216ac152846f0bfa42c2099c137025601ac09988bf06ae140491c8833226646ac36686fa86af01ac09b83a10a4e0454095835702670e0c79a86eb025604dc1d083eb0a4e01ac198844f21c204249628379064643ec1208aaf24ea04cc280923908fe337a099c9e9089504ae09b83a107d6149c96a811500d604cc09582130d3614ba095c527026e0e8496a811500d604ac280852fa47216ac0ed8235123616d4708852f011a44cc37d921314551b3652b83cd144d04ae1c18527026604dc1d083eb022a0cc4035812b0d9a080434d412b9e6a1bac095813707420fac2274527998e0e0c3308225040601ac09b85270f2a140491c86bb0616218c89986f72356270452b8f4b15a11e561c18661026e0e841f582250446084c101801708561aee35d88be8a4f0e0c3308225040601ac09b85270e4f1f843ca452780d604dc1c183a10cc2089418f87790cca0fac11182130d3648e42d581db12363e7a1c6c7950e4e149a1abc79500de0e341ab8a950ca618844ea895690672b3c5528a7715322bc240fcac91542231c576468993da29ea293c5ed0d12173c2938aa48fc31aec393c30b17322c2453d8dc915551b564af8c8917b51b3618f891b0b6a14bc0c0808d14f629dc4fc864f14f10fae47d87d1107a1fcc43983eb11851af62ac8aa08d7717b45bd85cf160916d648d8933127e28bc49c452f930626344c884fda47a3f32037c06f14b10e364a681bd07190dee82c8aa0863f296452684fd14a508d611a895c80df29345298a2b00de28ca11ac91f145622ac63b42298892))) (q (ReplayFast.packedGroup 6 0x1cdc1b8410b870e44e40548573054a3a7c120908f008e047415586cf11ed02a602f8077070e02a42358245098a04ac09740a98d6a017c03b9139070e04bc054830f063a09448b381a502160dd41ed81a7061212fc3ac41a787ee0f6c1e48257026a26640178605131216ac3b5804721263cdc71d8f7919d605d420b410b84ae13fc390896b057a0424918885701aa03a487384432286154c23d810b2472078462c410b9fe63f1484a907f0cee41da054c38700be04bc0d380a907b20f6c367838700be042c03b81f9042209220fcc10b034e0e1c02f91390d6a069409780a907b607e435c860510fe0cd2085c1a7070e017c89c86b5025e02a41ed872125520f2403b81350216181435c887f0ed5069e1c3805f025e1ad403b823f027e069c1b4836f0d5e092432e42b993261de20d3c23f00ee069c124c4830a4d069e1c3840709fe0ae403b823f027e093418a84e5220a161c0d38f450906009a0d3d167070e090489c897f087a459c23783870cda069a097c6b500ee044c11f81a50f29044e09f83fd002d017e89c838700be1b2c12280df0a5e0c3c13185c50462165c124405fa2720e1c02f830f022604bc15285731b56092403483db07ee1c846d08f7480d301a44234249854a15cc6d5916707c63a7c12483f711b909267f8837520de3ccc175815520423dd492781ab0fa904be1c3811300be0c7418786b5034a04bc12483db0e420d443fb831f0d36192a18fc3f707920c7489c838710920c7a1a8c35104c509261c383750e42042436a83870db104be1878387025e0f6c1f783f704c616e45f2412f863a0c3c89c838706ea0af409781ab06d904be0a38539005e1f6c131411380be0c741879139070e09240898115025e0a942b9908f1f86011c40f833d87760824330412fa2ce1ad4089805f049208fc184831d061e25fc19e812f07b627ac3fc412f870e1b540978527025200d4184831b070e125c390846924f61dc41cb433d86360c3c89c838723d20cf41ed8372867b0c6c18791e922720c7419e83a51326144c1c385df0cd60eec80286608bbf3de46758786874b0e1c19a804720e63de46d790251f8e38ec79b80e3138d0dce24b88b9132616ac91c89bb0f690cf618a831d070e441427284ff13e2439c23781a7866a011c25483a48227017c184830f22720e1c1f18113054a15cc66c908f1d3e011c08e817111ba090c1fb81c906e6051c8378f3302221d348b387492041044e02f831d22720e1c08983bf031a072430282ed0b56087402390930cf609d2089c05f04920c7489c8387034e0db415e85eb0a260cf4089436d870e0cd40238f791b5e05547514335870e08720d3c31d22720e1c4f889930439017e1c3805f04c9069634f86ba80bf06941ea83db07b244e41c3823f06da017c1528573209e36ac77582430272069c0a78f74834f039401381cf1e6638dc06c807f033e00e42648ec305920b0c84892cd2041017e0d2836d06de0da411f83db22720e1c35a805f0fde069c19a812f025200d464486ff0f46212410e4335870e069c0d286b506de08fc18a82670b8a0f843d0431f8b560cd20d3c1a500be0db41c38be480bf1ad40d2836f06d208fc1ed9139070e017c30281a704ce08e402c813f0d5e19742938553130e087633285ab247208720d3c5c504cd017e0d283f10d6a0dbc1b4823f07b61d8c0d3805f027e005c35784390bbd069e11f8387063e099a0d2c38704ca0e1c20391390482069c3bb82a50ae641bc8278dab1dd6039416381a5048604e40e78f3305560364013807f0992490c71b43a5a102424c77783a51b96151c50347778eee0ef41c382b902c91dde1c381a7047a08fc42e8266834f0e1c203913909fe06ac0a381110a3a16ac0d382a50ae6423474f83918722048453e41a7870e101c0d58147022213fc0d3475584ba051c017801b04611bbe7f684d11fe516e63bb81468aab0e1c1228ff10d9614bc44185fb07c641bc2aa85b9061e493c3aa8f3316564082366c5ad21e517c65768afd1592466c5804357888e0d5c2f8438ba38a00d4116838a856b1e8415a462584d238fa111caff044630f2174c647077a0c3c3c5872f0dde1894174466b95da2b2411a8940882f24142cd890283ab07bc13e889d03a909f6359827c83ab13d489c91670ef2075456989e51c9a2aaa0ead133023a04e433586f907920754053800b082e1ee47268983011a24ca20bc417154919ae4d88a611c9a299a231c9d713222bd48b38a1904e22bdc3288ac10d861bdc726863b0b1a48e42318a9a8a9f1fbc8cc83bf0879105e1aa88a28737163c2a7427d8d96291c12285d52436206c96c412d84fa0a942b9812d0d661b2c1138a470736175429787c50d9904b68b38779082e25dc096898284fb459c13e86cb148e313c12285d50dc64b6a13ec779226625dc37b827d13062b44505858d1261105e58389a11612459c3bc85d3078e28a210ac5d52436091493984e7042a0c243354215848a175436586b32436206c408927309ce477410a84170be21d2c15c485d84621f6c8dc431f84623ae418f412b8d9604aa423c9ef06e920ce5528123128d07964ba8123121105e663981e50c6d05de356833b067a198c29a8527026900ae0428019010e00ac75d87f3046205e473f8e5f02ee0e641fb8e828fcf046c48447e182c627423dac7b51319) (q (ReplayFast.packedGroup 6 0x4141558713078a05b47f784ab10d9016e28f817103623fa40698fed033a038c030807100b605b41c6840d007e06c47f4807f033a038c03082d508c207d438b807483eb07d47d1840d1fd21c4421b85e50bce1bd430642d58f0a479c38891ed0d0a0b1c2558b851fc1016e7f6803f01c6016a166c07103720dba02dc4230b31009603881b902b63fc407d8ff302aa3a1c39c810901c631a463586ad0d421aac1c58e1900720dac19c833b06623fa41448feb004a3fb437782f11e363fcc0ce80e302ea3fa401c8ff300c2016c16a816d9fb20b340b642d580fa0a14966828f1fee023c16a91ea804b04246348c6b028e031c78d817505563fbc20f89670f4a185c7d192cd004a3f620fec06b0275016e78d8fe9020a3fac02d853102760d3c1998fa3004a07f47ec4105881a041422f438b80e206e407d81551d0e1ce4071806107163c6c03f81b11fd2034c02980851fe60674084833906760cc42628135081605c442c838d1fb20b341cc816d140215e47f7841f1fda1bbc5da416d8b360e6403f816d22ea4ad21c6d0a305090e2e39c810f028d03ee7a8838b1b1503d607a80fb04c90e2e39c815524663a1a1b7c73902aa1c847434335975a2eac37641798ba205e210ac38704290cbe24f84590f8630e20dbc3cd036d0c7e5058a891ff6272a174c8f5124902a61e28813013e0f14054806b05d200c400f843f008a17242128c9b03210ba6054809f078a191c35984ed0dda214c8b040a985d20cbc3c9838b0152326425480a9193216bc88f42e9888a0112168c31f14a60dbc51182d1128e0cd417483b515e10ba61748501071a0b444198947154a0cd41b78a231e3a2c143bc83250d0e0cf443786f8876b44a41e48ca6871b0dbc51186e1066a0edc1e9838c874b1bd42df438d871a2bc418f8a5305a2251c0e185250b7d0e365828a770a022c1c1b78a230672194419a8acf2266371c25886f715ca0f242c683a90f4609a44034335863e294c4cd83a505ee2c1c03589e105a2251c19a83b509f60e3411b43b5933601ac4f0831f14a60cd4168894714ee02340de8180866b0b4419a43a5863e294c16880d1128d0b4618f82d115e2294c5478ace842f04c410b42d185d20dbc5119219063e294c1b78a2307720b445728501160e2db44cd83e903723434314811500820d243438b02872f123c34142d1959e166c168427d95f6080c1f3865505da09a413e4391a11641b4571436f85d22bec18f8a53079a19541c8829106de266a1c8c31f23ee294a1b7c31f14a60dbc1bac3c506e7488c0dc844a86df251c18f885b14a506fe08d81bf03010cd608d8946863f0ba418f83351062288a1b4c3870f8d0c7e1b483bf022a0dbc578831f15ca2b3c2ae83718b1e16f40dc818c863f045446486df063d0dbe08a836906db0efc0e9818c86d3251c03589e102360cd4511806b106227821a8d1330df10cf67988638866b01ac370831f91e601a2174c06b13c10ace035832c8557103c25686350e3e0242150c4db0b010a26298926e84fb190c3fe426b8cc2277200ec01d1d6d09262ba85aa847700d42628b74845b07944a741cf80d601a2056c0ad039e03620eac1d51f5d086695782a4842308b410c8034834b13440d240e180ce020c26591ec80bb01740704201a36a14ea0fcc0990511075628080991f2906de32886830dfa15e435341b38d464b4a0d3c56b22ed069607282c5259504be01d8464825b0acc100410b9cf213cc085880902ae3582085c4f31aa23552062c0d904ee06b411e406980d2042c0968993018904b61c38911107e0ba2062c3870189042e1c3810b0a9e0e1c89c8927008e15cc152827d11ed042e22383a3021504ae2418532821704ac4c9810a82570e1c2a7410ba2720e1c0968462818b14040ea40a9861e088422c4069870e017c05480c5021604e403486d50ffd042e02f889b02160e1c06291670152017c89c83e304761cbc095831d02ee0dd43be8b93025e493c0178803028e48c406a90e71e7104ae03b83870e5e0dd42b28147005e1c9a085c0c50152017c44d838722720f8c11d810b025604bc0bbc993023904be7438e991cc60bac745412b870e459c150410b870e1cbc1ba85650ea90316054805f070e090406281390daa075a062c241070e04ac1208897070e1cbc062810b008e0ed2085c387047609141209139023a3a7c422810b063a25b47518621024b1af4564410b870e0492062c553130e0e1c11d8245048244e408e810b063a075c06a81cd21ce03140d98f3882170e1c120812481530e1c02f86b50ad609ac054810b034a198c09a810911360dd2085c38700be0904085812b84a204962b281d68217017c1208897048a09041c3856b04d602a418a8177141a112409a899302120de435c81d7039a06dc2c68501227227f2054ce6911aa1a7c28b84490a5e203202fd139070e017c05482a50ae6042c4b48139021a0424095837507b60492095c38704a20aac092d08f008e14741b8410b870e44e40548573054a3a7c02f8077024a042c187831d04ae3f0c8478047067a17c2092c38722720a942b9812b19b21b2c23585550a5e13141ed87190f89042e1c39139015215cc152810b024a0f641ed86cf22720a941c38573025e011c847412f870e0a942b988f6825716ac1c8908c824b33640d2840706ea04940d5851d0046) (ReplayFast.packedGroup 6 0x2bac11f848f0e8a35a476784750e65062e57b8ad3142a044c5754149871a00041688ad30d8a052473488d503961a7c35285150a2e11243d5823a82932b4c57b811315d628544d389ae822715742c790c7225615ec1cd40ed80d6074c02f86df043903a6035804d024207ac416811b022a055c0a48155008e0e34168838501d203b429d8d6b1dd6094c1bd40ed85a200040768077090211ec0898a15047e16ac0f08efb0c063b4a076c47d142a16ac0f08d6c81d30b440dc806b01d206340c584050dca0e2c1da852b08862ec406080ed028e00bc42e8382876b14e450a869f0d521ab428b80232462078406980d51b5a19b445a836519950e2e0008077090211ec0898a15005e08fc918814703c2034c06a8ccc81d306e48bb838b03161014074438da5ce25021c5c2d11b560d946c885350bfe180c28a8dcf0fda36fa1c2c0011cd22354224856b0d3e1a94354813f008e08fc168837b0046034c06a84710cda11fc4db437b9ad63b4423a86031df1069e0d381ea86df189c168436ba5ca17b210bc1211dbd05ce1cf817310610046008821685870b0c0f38b62802b005429d435787ce2bec176820325660ada1a7c5910df908be117873a844b0f14112400d81de0032123c5dd048d067e0cf8d5a867749144f2406f806601ba199c10907090cc692e87bc85fb16c41bd42f1852e3eb216acedf085648141a642cd870e1cba157c63f06ad0aae4e190d1198e275a144c209180909ae18783bd133908de11b804723de280a11bccc7143108be289858b097626ba0fec04d024207aa0fbc0dd169e22c20fac94f024225d20f5c0471545078e02382d083b3080c104865715bd06c69478938835f0c9c45e8ade834747e47d64187823608da0c2c11b127d05e62b886da82d70edc58941458c660cb2096c12d099a1354857412da15a133c85b412ba30a17ca086cf8f07ca4272065c0c9019619ba083c957079a2572082c9bd112901b6134848700da4422081c65102f103fe359890c81f70f243db40f5878a284a02dc033003e08c2026c22f04d5012e6638a9b008e1b4c35f8a7e8087030c16e92f6804b158432c4009821201340fe4003804a3d440048d8b00b6000c70c80091b1600947a880f50b92010c0ec86d703563fcc766847708fa3fb43778feb0a8e0412021c171004a3d442e480031c3200246c5803901ba31a46358043030a11f47f5867f08ee20ac7fa82651fda1c5438b840d2316482459780911fee12ac4ed404388fa00947a880091b163a1c0a58ecd035620d40018e191fd611dc4158ff504ca3fb438a80010026125c206918b137a13242304009890611fc02180090a76013403580148013010c0128f510012171c7f98ff108fe3fac23c85010dba3fd47f6840d10461e14388806b02723a1c17e88c50c4e0472021cff108fe3fac0218e870a4200240128f510b8e3fcc2db84791fea3fb429e88230f121dbc0238568808705c40128f510012171c7f98ff108fe3fac026847909ea01ac78d8ff51fda068c000882300861e144b4900d232603f47ac84a7025605aa004c47f00123a1c026847900d63fd47f68001002a010c7f890e90549010e0128f511e363fac20680671fe2000c70c804300fa149c39d81e321c613fc7f98ecd1046040c7764015827204d40868532801304540128f511fe2053476690ef01ea06ac66b8191000700947a88c6b020e060c0c38e87025a000c25584b9098613047f78feb081e00246c5848308f23fc48bb8fed0996334c3bd918b1042363c22f4009800612e47f784c3095604b40128f51020e3c6c0c18e8701fe05c46348c6b029605647668ff1106a07d40d8872d16923fcc7f48fe1099a15e416380e50011000e00a8003028a098a001c0251ea2041c0c18e87002a362c0ac8ff108ee3fb423e8feb081a3fd40a58ecd025a06c43778f1b03ea06ac01d807f01fe02147f080e512e23b0c00182c10a0626f200ac12d004a3d440838f1b00fe060c74380ff030e03d4025847f01d2120c23c8feb0a763fc47fa8fed0a420534033840d1d9a00545088fe10472142407d84dd0ce63fda096c0251ea2041c0c18e87030e31a463585c9115e1bb47f8812d02b2362c02582af04bd041e0128f5101ea041c6c581af03b217247f881591d0e13d405141af820e362c03086071fd600947a88c6b032a06bc0d681ab1e363fcc7f48ecd00fe052c74381eb01463f8425584b901ca0b1c7f7840f099a18c431a4107804a3d440258107090601ac27a8ff10a0e04e48778e87029a3b320d8c1ab036107d60128f510356068c7f981b1a462044428e85aa82db011c316412b8af23fba07dd0cf21d222ca02dcff1138a056427f8e86804b00946c5805b1d9a054407d401584ae2e047d18fd90092179c0f3801480b700946c5805b1d0e055c07dc4831fe1016e0128d8b08fe04240128d8b00d625a4392877d025500960ad8ff108ee009403881b902b63fc407d8ff302aa3a1c39c810901c63fb478d82cd00b605b428f85311b523fac01f840d00d604d418a80531c3205d415587131fde12ac253416d80d604e202dc06b0362418c0b880d51e363fcc08480e305123fac01f877d06ee161c35c86c900b640340fb85731c3213d415584a11fdd016e7f6840d007e05c40d88fe901aa034c78d86ef1fe6067407180610372147c02d8e19031e))))) (q (q (q (ReplayFast.packedGroup 6 0xfe412a84b7190a11f437685f50c9502e614780c28163259c05980b9051e17ec30980b1007611dc76880750e2a46446ac81f105c63b6a0f8cd5903e24b4476d40b1851e11dc72c8f5f1bea02c47708293052e3b6c3798eca821b18f41a98aee801b00341bd84d109aa04348599091099a42ec05980b9051e11c4854803f00ea1c548c8838b02123d7c728838d1fae0a5c834824f1ae6402a1c6c35316b21cec889438b821a135426890b3099a42ec20f83e31d6a05547ce80f90356077c27a8e64821b0f8c26884d5016602e441a847708fa420c853803f00ea1c548c88363021a417c12790011ae60e1612a8fd0825b11dc096437b801a135478384d109aa097623b8efc801b01c426684d1051e16341c2800d04ba3b8477f838d1db60a4c1488df500aa3b2a12ec25d08ee3b7212ec25d08ee233212ec28f08ee030e0618ed70de6003c76382971be1030e1478293052237c402a8ec6801b0e1403884cd09a20034061838304ba11dc825425d851e0dec379898b04b90e0e23b907a86f70dec23b8d2286f702241f1883501de106c23b838b1ee1030e1479085071a388481e805580aa0dea006c385000e1334264800d018641841c1903b010e0b8c1cd80f91f220f941b1909e8737106c13b8d4f213d0e0e690828f05260a447258fd3010a03bc829841b0986427c1f28f9105621bb2061c28f001e030c26884cd06321354715906710561c6c3cc91fd0705030e26884cd06320a3c17b839b001e39ac7278e43008e030a1cdc28f00e213442668319071a0a4c1cd43b58116385414990330e760ab438a865b076a2244084863c876b15d464b8f208737410473580472066030e156871b0f32030a1c6c6f31ced0c6614790ab20ba0c64723829705263f3c379903686330a3c007400d870a0f8c26684d10b1a20d4006847706c60e8482d909b07ca3e1a006c38d08ee0f8c41a84d11ed20e6c41a836309a23df42668f8709920a3c78883650e1e3d4c7b18293063238340b8800c871b0e3423b839b86ca49ca1c5c3e50716426a1c6c47706c61334268838d20b60f9484d438d86c613441c584d11e4e415426483651fc61c3c80981bd063302dc1cc83190b3a232c3a8438b87ca0a3c1c5800f1c790e2e147829705263f243799028870b0f8c147806282db19c42fd816c8707011c061c9670bf618b2060c0c101861f54143422f916e0b7c17e862105a10416023811c81eb236456440df929a19444a540cb823a0d32041c11501e9020678682d080ff09a48d9407d8aa608ba03dc9b1121e02344a740419326331c065885f00821f3c03f807d037a05f2020ccc700821fc406f80cb10be01f404087570a0223fa020ccc700fe01f404081050dc223e40208dfb16a2237c33388ff104a19447014041998e041404180df02e214fc03d809b012e01042d385a901b209fc8df4083998e020a0c9c56b0a4d020e04188c0820b331c0824083998e01fc041819281bf331c06f883b242a0f24065885f225a234a06fccc701bd0dee25c879086b7326425141938326160a11cc38706b5037e4ad80de8327144445240cba27201ac40a91670195041603580cb1029037e03588148197256c41d406580d2006600c8878809f019406580df0472013c21040df88fe35ea027c04f0d96064a065c065063a037a032c239063a01941338265047e041400c80cb12ca08c2082c065033201a2032c31d020a097c2418064820b331c1a2824d06f601e423c84f10a020414914854919ae46621bdc31d11ce101c1ef84f124510d164c982d08317062c15542e5924228ac0e18a6c847b1f844d2423b806a0e3c96b41c993261b42078ca5915ee3eb44a640c595f627fa032c2510476093436d80c501e2074c0e4825322ce08e4200897f047a02140008065211e1fcc2b387e4847b0b9436740f1818a08ec0788253080103c628092bc818b11fc11d824d25161b941fd83bf07be0fc417384dd06f603c411e80c512d614ec1a2437b8a6601a41a2c13900022fcc751423b849a24f411d83df09ba1084914849284772f7c204422397262e54376421d8fce253a0f5c2331419078656486cd15bd069e035833a832708c41c3852e831720c411b41499dea36ec0a78f84822716fc2dd81b90aa6064c29d808b134503b608d894081d30454035804d023604840f58047071a03b407481a711aa112442040e9822a01ac0268121008e03a40898ad3151a2bda085c47f0215044e16886211592044c5468aec82270b4431081eb034e39a4289822281db0454035804d024207ac08d8047071a0b440748001022605040a681490c4203b452681e11cd223542b5869f0d5a1454224818b09f1078616886210a6d052608a806b009a046c09080e9008e044c0a6814103d60e34569814915ee078450a8fcd15d5078657b82d115a61b1458085cf00d6013421581e081db0e1c07641e18b7a17b42a28344829307ac0008e6911aa15ac0e9869f0d5a145422484f903162962089c1eb071a20b4000811302922bb473488d50ad6072c0e9869f0d4a1aa43568515089213e40118a4d031708fc3a0837e82932a34564411383d60e34168882d0c422b4c3628149070e078457b8c990aba044c0c58aeb08862b8475f87a283c32c240f582d1105a00040d38e6911aa15ac0e58a6f0d3e1a9435485150a2611248fa84f90046) (q (ReplayFast.packedGroup 6 0x1adc04380f704621bcc2e2803719522ca466e8b651916088c14981f702e2011c11640f780261ba43738825057502de2fd801319522ca46688cd5007e202a043c42b0dce131c35986b1048a33745b28cd5095a29ba042c0130fd20992039cccf09822d92021c03f007a312a009c0430026000466e40438026021c0008085049e096c63f8b43194210d45bb402f95f608da009c6b10d6a1adc0098073049e095412d80b7005e04e40828b8717162e0c587803d01c6053c03a82950e2a0d8c8c88db9172d00be039825b049e00bc0098b17016e361c07b8b1102a22cec58f86950d221ac423b8043166500be009807304b602dc12786950d221ac40178c0d1b0e03dc5db8153185611dc0218c22825b180c0f1402f80261ba40c6801300e6053c0718255049e03dc5dd803d0cbe1c5432d8bbf01c605c434886990dd21ad435b83d7031e2ecc01780fd032e05a41c9837f0efe0b6c5e182a3050903de37486b50d6e113205bc6e90d6a1b9c35b8c3316860ac40aa8be3016e0cd2039c01300e6035e5948c170dd21ad437386b704da055411180b7821202da039c6b119ba1a543488251000611e466880438c06186c0f1401381ee004c021812d00e611b426e919e80e703dc00986b100863374023812d01ae0b440eb800304a22ca436786b30dd21a4c35886b50dce1adc074882d044601cc27f813916ca2fd45e581711056054c38a865b178a067a0ebc6030bfe33442738ce0825b0364886828680871a4434c81ad03560de2009c24f07fe004c07b86910d321d847b9812d035a0dfa009c24f05b21a5434881cb0026010c30d846d0501004e4c9824f05b2072c1ff826f09de1404009831103ad09be13d826e85b30ffc07b86910d322c6439a837e85af28a43288a2684db09b45e542b1829e096c5a140438d2a1a4406b8042852b1ac435a86b717c604145be42878d221a6416d837684df1ac433287791a7d09b6594814f182d075e35b86b30d62013434886990dd221dc0eb82db05ae0b648df83770ef2095462f8cfb041216b2131c283069905161e685910afa47841a78687028a0e7212ec3cd06ad07c637a89d483db0c9c1a48afb022a080c32782d10c3a3a9c32291b483d73c343c5862505a103ee19380fb174506ce0e185be830b13842d7417595f6289a02dc05b03d504de2f08136828f08dc49f813f227a2b7209fc185055504ee50e8209134904d6178834c825b326413b405d8bae47143238211006a01742fc40eb81aa471409680d301d504b606a91c50a0216cc06b80eb851a0d8206ad2d301d6035406b83b70d563edc36740eb8baa0edc35580eb0c8e09b2088c2ab121e26a442889a4821f331c1a240cb890e18ea062c993198e28ca061d27d24b903060d980fe817702ec03589bf0406032a05dc20300d626fc91680c48083010418640058082001205cc0410b4902c6020870a81230104761408980821e0a038c0410f39018e020870c80b301043824055808245b2019c041060100c6020916e805b13a40f6402980d62bec4e8401f95ba4724521401b95f6285a007c98d182a285a006c00d052a0a5c643400d98760a4c61f4007899a1344264828f0b1a00340588031000e003c00d8383051e0b740358063011211dc3f58f7102aa3a6c7af8857062a04e46d484a880370b74035806300e241f48428089083e1fac7ba81550fea3a7c13181091ebe016442b8134801f0a3c1c38062800f0244268858d099a006c23b801f06ce13442c684cd003611dc00f83650b1a001c26884cd003611dc00f828f0052003c01680330c3602ec2a48146806713442c684cd0742006a016cb6b192a0a4c65a402988ee265c1718287131600cc73284f724e6373200fc28f2096007c379800f04de3efa00fd04b051e4074691829100aa3efa00dc38308ee416c00f8029003603f408781111e7a0d9c6878007051e1abc4cb90350526391407787310c02106c852817121361d743a182f90559007e00384771a1e0a3c1b1909b003e00b41af8ec91e7a3e1c1b283671ffa05541758ea9206a265c357858921e902de1eb8138805b11dc14783632136343c003835f1d923cf47c3836506ce3ff40aa82eb1d5240d42968e40803f001c23b8d0f006600b400f80b7027e0d7c0a385db0a9102de23b828f003e00cc1b1909b1d923cf47c383651ffa05541758ea9206a04ec70d89b88123001c266828f0122348483080b71c9602e475681551f2202cc81d82911fa6414c15888ae81730a3c05b8e4b01de348400380530e0502de147829705263f4c379903a816706ac2cf409189a2133418c80b7012232f466c828f2226003c7358b73052e0ed43798c548123134426683190b1a259c264841f01221ab439f4091a21e183c30880070d5e044427b9289028d00c626a84d10162163426680c3051e003c018809108ee410c728829505263f5c8348255212102460588031051e163426a84d1099a030c00790831c9240e41498295070a417a018c58d0992134426680c301720a3c4b38091006600c414380d3028d024626a84d1001e392401c80b300ea1c5c90480c10992128c25584f5012205c48768f8f02ea3cfa061c12d0aed02e6365828f1316483c147898b0e7e107c213861e8163134426a80b104ba3c1a058c4cd0b1a287c00384d1051e02c477c8bd51dce02e476e80630cfa) (ReplayFast.packedGroup 6 0x23c12080010d2a1a4435880e501c200f405e80fd021208140ad8c2304ee02cc2778615045d042626d88db0a1103f635a86b724dd038607284710d6a1adc62680bd007649bc5c3403980e6015c05b8037010a11c4057809301c231345ab80390179038605786e700261ba415f86b30d6a0c1c35886b7007a083c38b9209017a2dac14b849102e204f44c9822d173902f6405855b0bf615644164093806e023c0098cb5187e00f42ad854306b22f1a039c057016e00dc0428471011e090400080130d661ac435a84ab09ea13ac26084bf015e06540398cb5187e00f423288b70c420bf2039c0af00e631345ab84cb00720244405855b05920b1c2fd853d18be311c20a8c5680e700f410787172412024c5b5880b0bf617f43348b7880af02dc01b801300ae12ac25a84c118a232e405e8b6e80af02dc01b808508e2023c12080f70002004c35986b500e603bc97a822b00ae343c6288cb908aa00f4107840b0e2a462c5978d2b09ba1424140815b184d01ce35986b5060e02dc01b86b700e604f44c98e6b0dce004c37482bf0d621ad435b8c5119722dbc5d08297045901ce057801302e201cc6288cb916de197c90b849080e71ba44768072816f00dc04782410dd202dc59b822b096a01cc47680fc816f02dc0428013164a03dc23880e10002042407792f50e62142406c8171051e16dc1408b170b96071c0da8b2c821300dc58d8013164a1ba435886b50dce0afc5858297064103f658d8013164a2c2c14b86e70dd20afc35986b5060e1ac435b813d132608b458740b788e22ccc20880f701c200dc58d8013164a023c04284ab09822c2c049872323ce2cbc8888b470bf602da07ccb1b0bce2cc207bc0f7011e091406b400d802600345b08b5705222d7207bc0f708ee023c0428001006e004c35986950d221ba435886b50dce1adc30a8267048203e415f812703fa0d945d781390ae6060c4a440f9806e021423b808f0d221a5430a80130d661ac4023898b10ee1de46648c5f0522329207bc5c30d621ad42b9408f806e023a042c037010a004c09340e196662cec358869709ae136c2758b37167e16144c9853d1d81021604280370026091413040dd80261adc03a815b015e304c0ac8027171d032600980e5015e32d4051853d12462e3a042c0850cca00dc0098b43198a316c67b8d391a7e039401e82c70352135404840bd89c6024a057c01301ca03745b0408f80260982042c03700261a6437486b10d6a1adc34b84db010a02f406380c92506087c7db811f09ea1db44c983ea810b136c2c68037002602140218d091686331462d8cf701ca0b1c04780f90b8e142425580750e2a1c5c17c878f24121c440498b771052349c2078433015e11dc68c80e112c6210c0d0912a815f1ba437386b71a6614840138334811f004c6628b43006e316c0728085008630cc03a871b236e09840098cc519ee1a643748df30ea6328414783ab12fd010e0218b3100922c6a042c471006e004c5a18cc518b633dc68c80e5007a02140ff85c70cea01d425584c10e2e2ddc9048092810b2d0c01e8013198a0b1c35986e90d6a1b9c619819b010a132c693822b083212d45bb892d015e0cd2042cb43002633140728090806f00dc042824b0d221a54238861b0d62264c1688665010f07741774085806e1a543488085164200dc07e808501ee1ac435a824b008e0b44047863d0212021a07bc6b30d6203dc074410d8c060b42047cb9d0c062e2a043c0470d2a1a4434c86b10496186c1bf82d118ba0772042c08701fa00dc00986b30d6a1adc23b8b3b197a3404072803f055a1c5c9048085174a18f4086813902120a3c0b88bdd011e2dcc0138105829e30aa042c03f0d661ac407485fb002632f4125808518f1021e07e80370d321ba435886b50d6e154c24284d9010e2cc40978b0f0a42248c082814d02ae363c2af8b11162e0d8c0e98b2d0756457a097c0130d661a4434c86e90d6a1b9c35b824b0c7a043409c8109162208940a88b1703060aec1ae837e810f004c35986b502a6021c125863d021a04241478bc7177e0b14097408782b605640a986b30d621ad434b8b9b16fa2e0c01f8047054a224c2e38587010e2e9c310838082d3004c0ac8b8e825f04bc3b482f9055a054c5e8412f81ca0004348869905fe19cc1bf815302b62f9c3b98bb681fb00dc37486b50dce03f423b8b431a6604bc19a863d021205560a98be2825f03f423b8d3302b22d0a07ec0370dd21b9c5a18d091a3200fc20680fd066a052c5f1824b002633140728d1918fe0b4c69f812f0efe3282097c0b302aa30ca07ec013198a039435986b50d6e092c086813918fe18f41478171041e03f438b87012412328404782a716ed03de34a86911641021e0098b8f06ca02145c540738d661ad420c84b508a900de01b8b29199e021c66e847119a201cc2fd85fd19c2035e26e80b785ce19a2039cccf08e233440098ca901ca1acc37486b50dce1adc039823308323354097900d044501ce0098ca901ca333c25a8073179e3352043c01304c9021616287cb041d00de01b80130d661ba437386b719522ca467082c9007e099466e81f30ce60ab44b08715051e462c2e283cb0446334423b815919b100de0098265010a13741738037010e02dc3344087885620a424285c901ad00de0f980130d661ba435886b50dce))) (q (ReplayFast.packedGroup 6 0x4d2016c93922520f242e881c31b0209a41d28638804f01ac01388511215009e4c9885b1271004e0038013004e246411a8a348027004c013802d12263d2c495402d8386331c9118a171ed62802013c01300d60aac49a811b0315004e4c98013198e24e2009c013000e264c013802d12b2329c1e48a3f000e194437c86c3146900b64c98013004e0ce401689851946004c01683c915b222a432883e90d060f9c37c81c103760bcc36186fd099a02e2016c9930026009c19c802d198e2632016d1290792328a013c007198e290c9038adc8027264c575806b139e24dc08d800703b6290456d81c304ea16ac55a8e7b0aba04e42b78f988013000c3d84007a272264c03589d1000e285c19381b0800f001c1ea8ae900d6274449c88cf15d60ce41d482690dc219444c7833d15be048c32383c11521001e0038aeb119e0024168800d931a285c1918ae8801701ac60a89d08013001c575898d22ce285c03589d1035e030c50b4007931a19c4461806b13a2001c56f8ae9042a0b443278a1706720ecc39e400784122e6457d82d11106285a002c06b13a202fc4c64003800a000c23c919f00261b9c34080070d621ad44498845010e094c6708ca90ce63372003c0050906001423c8d33000634d4689919f0bfa043a001c005000609640028483000a11e4004800d1246002c4c9800500261acc37486b10d6a1b9c35b811d054a055c2ac89bf154201e462d8007186608240e5803d03e90036699800b9326000c002800b004e094c00640278016000c00286950d22351400486b30d62010c074400b88f20012004c993000600140048253001611e4006cc791a661a5434886b11a26186c086400b89060012004c0130dd21ac435a86e70d6e002415f800b0272063c15283210396167c006400b8dce004c3748009057e1ac435a800b0641002635889930d661ad401d8037007e00245c385e70249002600285530d621ad435b8027001200b42e582a4807f00142a986e90d6a1b9c35b8335004e0024619815117c500ee23f8004806f00142a986b50d6e2e6c0138009183e05445e8400b80262e1c5c78297001500b600180050d221a64363848a800f34e46998d190a7a248a001c0050d2a1a44358848308f2337466c8cd1000e000c30d860325d60b42003c00519ba11fc667848319b21acc35886b50d6e093462185e701ea23645508e4d13b9001634c802d006e140400280070d22058437f402d800a00dc28080130dce00b43404007806e001426d80130dce09141209280800b00dc35886b50ece00dc021803f000e00dc27b808500e6018400986b30d6a1adc6978cbd19de344c07282c7035213440388715090a34cc18381a500ea001463c803b0a8e49bc1b28b7c807f1ad401b85010d6200fc1528d32807f00dc278850500e6004c37380010d02106c06d8057008d001e039803708e2001c01f805b17a2054c680405b89ee140435986b10d6a016c6998d3917c60bf409b8541085e02464c98a8880b7004c373868109e2141400080db0086011e0828bdc807f00dc01f804319dd00fe01b8471007e010c680403f80e6001c01f81551a6500fe01b8007012613dc28080130d661ac435a803f178e32f42a082fd026e10bc0238a88807f01cc01f8037012606a434b84f70a0219c435986b50d6e039416382ad113e024438d828f099a1e640b6805b12ce31442c285e71009024e0218d2e800f00dc00984710a02141404280730ce20d8c0038cc11a0a33cc07282c7055a1c6c8db8303059e0f8c5388c2e800f00dc33880730a0a140400986e70d02024c23884f1000e33946568c1b19ee039415681ab21da000438d81df015a46dc1f182c10605001e01b867100e6141428080130dce1a040498141035202dc01f80a3197a03941638961000e0242051c03700261b9c34085010a0a01cc33886e90d6a1adc0518c33198a06ac87680b303be1db465083e308ce126c63f40a380e600fc01b80130dce1a0427b85010a0a000405e8c130166119c0b48c8718ca028c057877e817b00fc0d4867101ca0b1c15680910e361e640b686b30d621ad416f8595026618ba05bc47100264bcc6588c1f000206ac059846703be324463783e30935024e238809302b63402049c01302b632f46998001055a106c38d8c9f19dd021601b8043006e1ac435a876719b101ce01b86b10d6a015c3b38b3a80af00dc021c6b10d6a1404152403d8fb20ada01cc04710ed00de00986b30d621ad401b808501ee00e401e8b25167603e4130804324222d1c33985571601010e01b8013010a00e401e8b2501f2098435986b1008e2c0433980d7168d00f607b8085007200dc0218013007a32f461f8cb10bce037438d879900e6004c61f85e700ad01ce35986b50bf601ca01ec03700260984122803c80e72364315403d8d6200f435a8893010a1ac4039808f8c420dba039c085007a015e41686b10d66011c2ac8ac8807b00dc01c808501ee121462a8d010bce023c01e86730fd234d201ec6b30d62011c580403981ee00e47358d2101ee00e459d8013197a00dc62a803d041e1c548c584711a26023c042841110162cbc2fd80d71a6900e60428471011e09040008013016e015c03980390126038c60981ff0192330201cc0130dd21b9c01b80390e620adc042847101ee4bd407786b30d6a01cc1838057016e) (q (ReplayFast.packedGroup 6 0x1b440ed80150a7639ec2a985bd027d0056035801709ea1f7c00e86d108861e6c01b8af3008e014c00a8553247201ac2de8146803b01ac00b84f50f361f7c0238443006e4a1436f8a15057a01a400e86d103b600b434e86cb091a044401a84f7007900d62218a150a260c2c53a8553006a3d64302858d01a6152414684f70ef241c478a8f811ece14fc1cc913f046d00d6221928500d642843d0807709ee19943bc8f811e9e3e840a485e70b5900b6035801709ea110c01b92850dbe01a40ed87df0da2144c50a80470b16127400e82bd14ea1e6c01683a309ee00d423b803f007644d492383b11eb20b6c15a403f800609140fd87c10ef20f8415a824f1ef500ee94f82d10cca1de43058f8f025a3d7201ac00300d61b7c03482bd00a636a44d5888d226a4702016c06b002e13d42218037250a1b7c03487df0da213dc3ef806b0089005e01b87df08864a1427a802909ee005a014c06b070e01a436f85ab2472336a00bc0030fbe13d40238443006e4a1403580170dbe285428982290a960454094806f089e00d4302803f1006034c94480430ef207e44f186612089005e27a87df088600dc94285ab247200a4016809d007614ec29c80170d3e1aa411f80570cca11dc12340578c2e0b443bc91a8807713d43ef85ab247201ac01b8029005a04a40c4816502be254a016c7df247216ac01b806b0886131c57984eb200e11ac4b9848d0cca1de408a802d218a023c01d402988864b7404f802912a5011e00180371f4a13d43ef8047000a01ac3708443006e4a1403480990f362bcc04584f70da2015c02d8caf059603c202dc99109fa260a02bca3d145e2922023c7df00d61b842218037250a01a453a84f70ad602643688045807a253c155833b1352481c487403d8fbe29d42b58443142a04542a98513008a00f452c91f901e101164c8895d12f6242201ec7df200a32bc5268f1f0cad00de03587df0c92190427a8993006e00f43718bf700d21bac022894f05560cec43e89a8808b01ac5fb806900860ce404c801d23a9010e08a8831145208dc4f9887d12ad00fe00189dd132a2c045768a4d240e250441887d3143900f63ef84f513261914320802d13261f7c01b811500d61924320803b007e00f400282090e3a29944cf403d800a01ac01e403f800a01ac1a6803d93962994196403b84c60cea01bc06b0fbe13d44c986450c821bac37184430a76285429c8553000a142c34f86a90d5a48e4016803b006e2b4c4808af700d20dc40e485bc807719348ae8778806f48e4002857f006e2b444bb8af4806f263c13491090dfa29941cc8a0a805b48e457f8b0113a62b22014c4c7090643fa013c31524c9006e8fb829116a5003e328832c80170f3413e4005998e0012003c7a9032500164c9800b15be006c00285e7005100160058adf001e009c5758501000a29a4003802d085e2a4491c85ab1a761f5a016c01b0053080c007802715d6190c00383c506260afc0458005096629a2013c02d00d62744003800f078a2adc3618027064e285c6988a2d15d1009e00d806b00162b7c2f389d1011e085c5488ab70d8609142f183490d1e009c08a850b20ae19347788534804f01ac4e88349042e1a3c37b81151522142c7349238803701ac4e8800514d2002c56f801b15ba0d3408a83470d1617b4215842f11aa2a4200dcae9004e2bac03589d100162b7c57d8a171806006c441808e804f000c03589d115f6285c0078ae918ea006e0058adf0ba216dc03589d1000a29a4521834d1b9217b408a8a91085614ec2a992392261003e00d8007013201ac4e8800b001e2b7a00dc01b152226340058adf000a29a4217806b13a2007e104836a803701ac4e8800b15be2634006c209069a0d1c08a868b14622352005c00b001a2ba40b58080801b2ba400582210c8e001c1e2800d15d621541898388801b002c78682d1142e07ac54a8a4280172ba44c6800d142e002c575801b1486009c10d921a8037001c1df806b13a226340068a1700162bac0f68ae8801b001c63e800b15d62ba4328898d23fa290a005c003000e18fc64980030a0218fc4c688c3000e285c00682d10baa35ec92e81d502560abc21d8a9115d209c436588eb12861ca410c87e2800b001c00f8a17000a2b7c0548fd515d2263419182d0800b000c0028aeb0c82001c00d83bf0dda002c4c6809f062e463c166401b803e285c52183cd000e002c4c68391006d002e00f800b142d00164618007000a2b7c054864508a2006c21f8029071e471c3ad402995d2263450b80270c3a080c014401b95d21944003800515be02a44c6801b0b9a1aac2ec875b078e285a00dc00523ca2b7a002c06b13a200144c681d9003e006a002c00500d627440478007078a027c324803b05760284176830f04aa080c5218afb07ce0d2c50b403b800a023c01d801f142d00ee33888c3000e0e4c19781fb0c32444c2388044800b001c002810315d100de03589d0805b40c457440278c9e0b4200fc003019a001e4c98cc7000d004e0de88ba800f001c27a8012800f01ac4e88007148624e408d81bd2446285c209801f0792329c4c6401f98ee29a2009ccc7000e004c4c98a428027004c4c98adc8027004c01689931272009c50b806b13a2001c06a898d006e007a016c06b132624e40038adf15d2007c0138a1713a200b44c680378236) (ReplayFast.packedGroup 6 0x3b60ad830481c3049c10487dc81b3121c2478bdb0009028e02580c5225202b2050c18902222a340924085826a06cc057407d9e9604ca03ac11d01fa04b4097859310620454089405b8852114c1e280848067016c05180f700d60cb403e8103006601d4050800b01b10286022805a806701ac196807d020619c405180f7006603641e680a0806703b407a8033012716342cd805080fb028c07b81af00b500ce02d83b701da1b0c01986fa80b7028c07b80e100b601d40cf810300fa00a414482b280fb067c081807d023e038405180f700b601d417b80f5053e481c101828b01e101f600a80f480b703d400a82b300b6040c070811f0a0203c404681be80b703840d5807d000a03bc07a82af0052038402d855306fa0cb40cc80ec80fb03bc07a82af0052038404980d900b601f401f41af90b6004c06c41ab812603620cfc0e10126036404c92150792067a049c0a301ee0f341f3806b01260cb20d4cfd5005103d6035832d01ea393407641a58386068a0cfc0a301ee03845b6850100e9066e78683448333495c8794029932600a20cbc99305ad005e4c980168177264c05d413b932604ea0cac99303d9064e4c981ea80f7264c03d41919326470a0c6c9930439037e4c980de8313264c1724187932608f2083c993020d060e4c9831e82eb264c4f1402b932600aa0b7c993050505b64c981e482d3264c796416593261a220b0c99306a9057e4c987fa82b7264c29f41599326457a0abc993138105564c991d882a7264c43941519326205a0a7c9930fa105264c988a6828f264c450413f9326240209ec99310c104e64c98ad2826f264c505413593262b02099c993139504be4c989f2825b264c524412b93262962094c99314c1049e4c989b0824b264c533411f932629e208ec9931455045e4c98a7a8223264c536410f93262482086c993127d04264c9894c820b264c48441039326252a07ec993135103ee4c989a481f3264c4df40f79326295a07ac993155103c64c98af481df264c47d40ed93262b42074c99312e9039e4c989a081cb264c4c840e393262572070c993133d03764c987f281b7264c57b40d99326289a06bc99313f103564c9895681a7264c51440cd932627fa064c9931079030e4c98836817b264c48f40b99326245a05bc993130502d64c9894e8167264c48740af932624ca056c9931251028e4c980b3144e02bc00280a3016a252a051c2b3132602bc056891d15ea3e0c0598a27077a20c4037811514f2028c2dd40b58f7e2b42059c26b015902be056826b132602bc5548a2710ca0aca057c993015a02bc48e8af515a20cdc2ae85ba815f264c4a5841d015d02b64c9806b065a267c05680290412459c0ba40ad932602cc2808b0911f602b41e48f29016902b605987b7015902ce4c98ad115ea23ec0598b09233602d610a82d08167264c5688af5015a23ec157849513e902be57a823515a102b64c9894b22ce289c0359291065902ae94980d88147044c24a40a19326289c5848b6d07d2267c0dc83c50895027e4c989a10ca2267a007c00f0675027688f8004810f144c00240358dc20ce401a4085a4760aba041c651091e31848694081942a0012039c585000901466d48004808f0b2402a4033879234c2018c0310dc60efc18782b7243e11641b4825f0dbe0fd493340318dc60efc01882570b6a096420484010f9202ac26e80da806306641df803100a20c3c36f84a50dbe1b8400a809f1872426431e819080631b7c14783e307ea215c1f9824b06c60ba404f82a7128a02d48a38b8d0c121b1c4a980310ce2129401984cd12a100c605a83e30e9613240184029805201cc023809c80e701cc0404029808e00a45264073810e01cc5648047149a2bfc05680050702020c4a080a10131020e28890d914e61b0c0238a4d18621bdc5508651010901ce0568aff15921b8400283810a22011c52680731cad011e04080471282020c4ca8089837a061a041cac90112001457f83810a2243640418a72808f02240028ac90a220e0405183b90dc22bfc86c8a73008e299458040a3811200141f180a2810f250408d8086815b02248b38a4c811302244a081bd010202b40448941015e0fa41e4818123f2329c4ca40af811203b2056ca1d01122504035929113b9022656486c30112287490c86fb0b1a16242438e8504d22bfc3118f3a81131b0c0568a4d079a1bec2d185a1015a29341e686c300d6277447083e907ce1be407382c9011245d41cf806b13ba15d440e8830815b028403586df11ca017a051c6cd159102861f1809d949a2474526806b132a277457f8c7d01f62872049d01715f500a6472802881170f0c098884d03d214d4100852302dd021e4188a1c810b474c580408387c615d40418a1d076e1b840238b0115fe2994564408387260782040c06b13b901e64c98aaa80ef1b843d7407593262c22039c649007501c66638993147901be04188308007000c8b8406980063222030c00320d5008e001802280b7000c08b40578006199a029c0030f99011e0018764808b000c8ef40438006200a01fc003192500f60018fa48077000c883403780061bb201ac0030d5d00b600187d2803b401415540159326005200bc9cb023624ca00ac443006e4a143ef806b09ea00742d59239002a0e1c66d8068802b01ac00b84f50fbe007491c85ab0886)))) (q (q (ReplayFast.packedGroup 6 0xfe01f8032819f0d24343833d04d228b48d940cb84d20cf2063c58d030d0306134807a80ef01ac03b40ab982a00a203dc07b068902a63278344814f163409986c30dee1404007409b8172048c066409980e204e404bcb6d016d01ee01982b912dd01de802833a80d308240d7405380d603f2027cdc7006500f61dc8033007a00fe5898344807b000c01b802d00d602d406e83b90072175411381ef24a603a408a82d4807300fc01b802d00061404325403780062aca016c003013100860ce8b9e80071b841dc80030c9200da001c03900061b8402b802906720ebc01982690ba218e45f5802280071b840298021030e001434f86ad00050086016891d00420ee4027818f00d2074401e406987720eb41d5827f0d5a0a0407f8004809f00b448e80210772026c04b804f01fe01a406c80aa80d300b448e80210136013c07f809707b9013e04e8005018208ea01ec0ff07b900b60169167009e0ee401e8069075a0eac15486ad031e05140c2800480d3013c1dc86e104f20aa41d3818f035a01a4400818680d300cc2438eaf068a1b2c034835a809f011401c802900661744016804f022e123c19c91d1075d013e0168039005200cc328804f019e0442027c03312fa044c0924039877201da015c98f005218e42e983450c76121c2e683b90056051435680c101763edc01c86470476084447685f680730ee4356910907560b847db869f01321e9c07f8281066100ae0658186803305d404a816104e2048411b85631dd1005e0bc8019009e029c032807b00720f2400b838722ce101c0dc802a8073459c03d8179007600e203dc17900d6013c05a803b22ce03d2032c179014e01ec0358065002a02a2032c179014e01ac0278017070e009c06382b90cca3a946718064818f459c0358017069a20c406a80c9042a04ea053c019047101ee0bc806b016601ec8b380b880f7005c418404f82f20b341ea83c900d600242148039802e20c41a481970d0e1be2015c83101aa035c63b80b8803301ac0bc801705da0c3c18d830900320e1c0158039016a013c05380b300f60a6c134818102fe06e40638bb91a920e6407d40c782a20a82027c31b009d00e60bc802b061e0c7401c8309002e20c406387bb2435031e014916911060352026c20300d63b7c2158ea7005210bc070402b805601ac0bc838707ee00e402682450d9649c40e7402b870e00e400b92990bde2e547518001039d006600c81cd018e0e1c1ed81cf0dca100a00cc30900322ff40b340198072220c184830f02f201ac00b8fd502ce03240a780190055013600b81511b6e20c4064403982f201ac01c804d02020c3c18e82ed002e0ae48b3809501ea20c433c80d2812b03a405a886501a901360bc8309063a025415c8387212d00e60bc8345061e0c74035802900720c3c18e82ed00d605e447889ad02dd00e60148017007245a40264017802e042c0358cc702ed042e08a836c802f005c01dc387004d008e3288116802f15b408a8023021600cc46a803b00d6002400b811b03a9008e08a8e690d521a9434f88d50ad6075c0e6802308fe090a0ecc6150689075e734851711aa4a6423f923117c9042e08a8e690a2e15ac46a81d7253248c408541d7802a045473486a5104e0fec325803683ab0054734810f1b8e021a0e9c2730065072e08a81c7810e14d20dfc127017e1f72054c0a901f103d600780f480e7021c03941b3816606f40df81b3067506fe2808192836b0cec05981bd0367002465780b4832702cc15581c303260144012c2ab004a17020c9c0b3055604cc2ae90f6800b161c00241878b1200120a2c58b000903fe2d3800481b316a400240c18a32001205dc51b0009029636f800480db44e40c94061998e02ea027c91d014900ee48e8394804f01ac027400980120cec0228009067610a407e80fb079a009c32686430076001403083e705da0f7a01dc009067610a40d980fc804f002419d842901fa011403680fa801300cc013800901f6030401d84b081830f241e682cd01f902a6618813280db0f3437c803b8d8604ca013c033000a299409940098ce2003c004851302661b0c4bb82ab0ad6302c33184391fca1caa004c033001200a41db85d101f204cc28686c30d1e0c940cf4009804e0cec7868008804f01140134009804e00241a28033024e04cc6e38005076e3abc0368e3e804f009c36f80fb0076140407f80a9067500ee01d808381f20aac9008132807700ec155813300b715744fa403b804e1b7c07d86470a020f0419d80fd079a3ca46278344804f03ec00480050106016c19d81a3055603040938647123a00ec0598033030e03646008027094d0306004812701fa0f341cb803280b7020c280805a8107001407d80f90a1e020c214850101fa051415540838012049c002808301f502a607e8a950335020e19d8033001e0e5c041839921a900d62ea86cb0069002606080fd015202cc0de9223001203ea0d9c3cd035f43cc09940f582ea00cc07a81ae8363263c14c896f0052080c474834481eb03ec01981b101fa05d40a8821501e906c694383cd0d0e2e8a0d7c00f12de0d120c8c1910357055c10941a380661e04099419fa08e2c74258411f824e0444087811d0312068a089c7810065040e12e80b881ef04140e180e281eb263c01440f1805203740648c1502a103be0748e4d016d) (q (ReplayFast.packedGroup 6 0x160438004801703942c980b68007002c03580170106000c0078027003208dc04d81790199003e005826b01de009c001800f006600f40178781021900be01e802f0062080c1048029006e002c1d9813b08563a9c01f403d800600dc01380af0246040201bc027001e012c0898090806300bc013800f0016297c02580912336220c1a2402f8032009c11b80cd000605fa00cc003068605dc4184003801e002c00c891d000600bc11b80311e1a0d143298977026d00c60148019000600bc066803101ae10bc005891d046e158c29440318032000c01780cd00160c3c22c820314bd00be93e801900160c3c10f891d005e00c41a1805e805f002c007806d006500ae25880328033002c00b802d0686003c338802b00160efc01782030cae00cc04a8019032a01ec0668121009900be016802e805700e4015802f94be2bec066402b8016005c014820901d2061c072400f801e0e1c0054027802e002a007c00b004e003a009c33b02de2bea007c079001e036c9008138801f003c032800a801f01ac03c800f0052059410b833a801f00cc005800f0f163c34060400f827e002c07f80e70de209a41388ae701a5002e005800f034e00bc015800b001e05a4418801301a500be005802b001e04240d380e7011204aa00dc15b0205003e01e8037001600ac01e801b005e0114035800e808b009401583cd0dfa163403581b2805f00cc017865102460d3402283cd079e030c78e914b0232475c19e868b009218dc207870900c645d491b8b390d0e1d3c3d686f680b30bec0e083ec808b1be43438f1c805f00cc05c80df079a06dc03086828037002c01580130036041406f91fc803701ac01e8033001600bc00d8023024e048c067401b80d600ac00580130066006c01481b5008a0a2405b40458ca21b0c913917f00fa1bda00dc06b005600f432b820309ea3c3c00d403d805e00cc094800b02be00f400980910d86031407482f70df206c41e4807e805f002c019802b005e057c01e806b01f205dc067403d819a01ac062802b015a216c07c402f806600ac328802f007a030c05c806b01f63c7404d8f0f22960464194833d009210b402c86790ebe0b0a01ec037001600cc009803d09621b0c04b403d806e00cc328806b005600f40d980a7003500f61e4802b0016004c8fe816d019646ca01bc02b017a30c4038402f805600bc05e8ffb00a500be015803307260f3425886c3015e01ac0c1402b80d600cc02e802b007a00dc017812701ae0dd43ee402f808a00bc014802b007a10bc10b80090129011602e802b007a03e4066837501d100be017805d005600f401b8045024e035c0a987dd036e191c05d80051f960512022c651206201141e68683072e018603e86fc808b000401e80d50442011202ec02b007a0314097806b10ca03f2022c6470ca20f1494d85f90c3a01742158819095e0182015c02f008a027403886c3005502760228037023a00bc09780330ca209c486a863b152e01f624380c680df1e7c019404580661e7c017403780d6011401b806f001100de0198045005e00dc03e809d0ba206a204ec045005e19441e3407d815200ca01bc033006e002c083809f06a20114074806b016a0c9c7ea80b70052143436185d10d1d01160358037025e002c017804501aa0bdc0cb8678808b00dc07d80cd008a05d427a8236808b00dc097820308b20bb41f681b9105d00be00581a7001601e406c886501a500ae0198651006e0ee408e80711b8e1be48e6802a804b01ac07d400b80d60274280800b0556006c0a7807d01f5006e15580b303860092005c09d0a020114005802f064e2bec051801b01d1028e57d83270146445c00d84bc8147006c05b40458a0201140a780cd02d608da022c09d0a0200bc022804b015a02440e18a8c808b452c022810c801700bc10b80210a02027406681590016028a04ec06b01fa0314017821680c3163404e402f80d600bc07e80c51c9a01c2017c42b00d6042c0a7802f019a03e400580e9019a02ac31f80610bf100be085802f00d6053c07d884b0a020aaa017c10b029e00bc32183c509ee0614321842b085e00a46bd85f9068a49f40198157019203cc075418584ba035a017c10b030a053c0c7802e829f0ee40a7402f8a0200ba0c7c10b030a10ac1019183005210bc10487dd09f603920c2c185030f480405b41858b6e00b42158175040608248c1802882eb2bec0b5d201026d042e0b581750a0210ac0c2810b01ee47fc05b410b80d606140c3810b0089061e05981b3038616342b185bc830b01ac155810d01ca460478780290406460a0bac16b00d603a4056808901f105ae0358021001205ac066885b015905ae010806b001205d40b5817f813605e6463813682d701ac004883100d60024321816a82eb008403580090c860584418816b82460f340b3c15b06ad05862808236829f1b8460c803881d703ac04e87968277048c88e410b82460692080c2a51dd103fe10a834481bb436401940bb8d5202ec3c64005828a0d040024045a40202ba010c0450027004c06e802900660ce403586510ba20edc1478393001245fc4c78269033e0ea434386c307920d1c03881470dfa0f9c1f481e7099a0bec01040138256000c009810881eb01ac00440dd806605ac0cd40d9824200cc1dc80390692085c1a683250856080c39e8ea70689) (ReplayFast.packedGroup 6 0x2ba003c00b0026166c28886c300d6005c004800d0072003c003802921e61ecc08380fb0a9a00442a8401380d6002400680390016003c0148037016e04dc099806915f50036035800d0012002c2cd80270026074c3ee4013801600a4006859b001e144436180070aa215340178011036614041244011829a45a2006c00f001a0f3c1e880090052002c0138147024a02dc057802f00d604cc1048119003e0a7c1a384310a020bd4346832902aa12242be400d807e002607a801700420024005800d003643cc01d8136801b005c010800f001600dc027803c80130f1400b8021001a01ac004800b001e0dcc09b8197244d00361e280170042003c3218501001a002412e8013046d003600183c5002e48ec00581550492009c00381310022022c23984811d5628446e0814b1df5002e0068501001e005c0058021003a00640e49222803b002c05280570019004e00781c5008a2a3401b400b801a003c28080130286039400591308027000c0438013007200340078029200a00940e2850100d60072012c00f24460092009c00d0a02005c02080290006021c802806b0006021c01480b3003a08d4099400d80560034026802f002e0102006c02b001e0034009804301ca3d2c05b40438056003400980431072003a021c00f1096036a009c02b0006021c00680390f5200a42b58c0b00d610e407884f90026000c043800f079a029479480430689003601c802901aa011c035800d01f5011e09b805b046d00ae0248047001e0f34026813501b61b0c015404d8006021c6058439004e0012024c047002e00840018087004e08dc60584390009011e00b8021008e04dc0cb8976808f003c1e68045a25a003a01ec00f004e0f3406b401d803a0aaa01dc00f10b600f43218166805f003c01480490075003e00b800f004204bc03580fd005e005c0078021025e000c022802700d603f4193856b023a01c40198dc703960d22022c017000601c4013800f078a00840358074801f00a400b80e3001e00e4097806b182a03f2007c06b002e038c07e80290412000c00b80bd004e04748aa8269200a005c00180710d5a021c879917d001d00de1e68136803b000c80280e48037005c010800f008a012c8798136801f005c03880bd0f7e04ba003c003002a005c00d8037001e00741e28039000e0d0c001804706e601d2023c017006e003c00e83c5009a001a00dc037000e000c0238027003600dc007801d002e000c0b884570a161a94354808701da037408b811d152a45441a2401b803a003c001858d006e005c00381710052014c2cd80a500e603b4243801b02563114019401b879a006a029c3c5002e01361b98070808f422c7344037801e00e40018137006e0644023858d0b3601cc0438e6b1815011e0078039035600de0078039026e115c01b823722e625da01bc0c9000645442b58774803b00a40078039000e007401b8003026e082422b800d046e40144bb87070d3e1aa432685fd03b100360068002806f00740558006803b005c00780390006041c05b801b8d86024c37d4007800e01ac00480b4800f01ac0148017001e00e400180fd0266054407d83cd003643cc0528087000e302c2158043068a17a428081a68037003c01c80fb002e03f41e68003026600740144019826e02e411a8236801f01ac00780170042002400c80bd252204ba00cc00f0012006432180170042006c00780092522003c00c8017004204dc147803712ee058201bc671026e00dc1e883cf0dea134c02381c10b7e0582023c67100ce015406840378d86019c1f383e90df206ec0e084d3008d006600b800f004200640358009008a4a4406981370d8600dc0cb86f8806f00a402c811900060f241e783d1006e091408d823506920d348eb818b064a082c26f92e123e6014404392331cd1012e0b983e8808b005c01080af021202e436183cd0055006600b8021017a04bc94880f4801f009c0148017000600fc00c8045009201c405e812b023a01ac07e80bf0412003c14f8673244d012603583c90052012408480b3079a0bdc05c807f088101260de8caf01120cea022c017003200fc1e480290006038c08380b701ce04141e783d10672016403580b5023200dc12292e1031a05040de8235069a475c0ae80e50416137c2a9833323e6071a01bc067068a023c22e845b006d006600c80170a02010600580e501ee16fa00cc03f004e00a40018019015e043c03580b30412003c1a3801f23e6166c6e3832b065212b44da8499109d00660138029008a010403580188083009c01f8017023a0f441e780410a020622020c029002e000c092811d07da0bd403581bf024e03840209227001d0116014801700062c8c280842b011a00fc022817d0302068408a8081049243c40b1812d026a08dc1e783ed05ea489c0cc8041017e064a022c017039100fe01f803d807a005c02280712406140409640458052000c20980af21e601ac0439005016500f600b803c807f005c014803b007b038c20981048077000c01e813921e600ea01ec01700062db403890f3010e4014029403b810e01da00ed0f32406021c00e40378e0e081c1058059023202c2017d2910179005e00b802e80630cec0d182aa805f009c01d8003005e2e44028402f870e05541248cdb039e00048494027802a000a00cc12701c20daa007c0870539))) (q (ReplayFast.packedGroup 3 0xc013800b001200040078501055e09240d98011001b140400b800d014100460008003000e0abc04480ae801b14040aa9227001a0042007c027001601bc09c804f022d0026013800b001e0d143608009219204e42cd82b90ded0026004850102aa00b40428009000e140401680270016003c00b80030022044408f810f21ee04542a9820c80230d148e58032801f009c0048007001e049401a850b01ba005c013800b02aa140404c81f10271003e2cd9227001b001c001803304e64874011400b816e013c3ee4009800e000c00481370d86166c37b8197243a055a004c017000e000c1e687b3029204cc04c804b055e) (q (ReplayFast.packedGroup 2 0xc038813d000e12ac00482af001a0012004c0330002005c095800300e21b0c19f8dc70b1a0142000c0070012000c00080870e8d00260008027001200160018007255e175c0024009806200241a280030002001c223817b23760202004c001000617ec36080330572174c31b848700e6163437b4001800e) (ReplayFast.packedGroup 0 0xcc7000e000c407806b002e000c0008005002a0472002c0170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41804 : (runProg 6 (evenMask 217) (s41804,get4 s41804 0) p41804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h100 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s41804 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4286,Z7617,(R u1 Z5 1)⟩,⟨Z859,(R Z5551 u107 107),Z859,Z859⟩,⟨(R Z1654 u128 128),(R Z6272 u77 77),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2622,(R Z6926 u77 77),Z2622,Z2622⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4568,(R (R Z7752 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R Z5755 u107 107),Z1054,Z1054⟩,⟨(R u100 Z1859 100),(R Z6444 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7084,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),Z4724,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1206,Z5860,Z1206,Z1206⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6614,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z3319,Z7280,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5282 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1421 91),(R Z6108 u77 77),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6794,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3641,Z7460,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4390,(R Z7648 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z903 84),Z5578,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1700 65),Z6320,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z6978,Z2667,Z2667⟩⟩,⟨⟨Z294,(R Z4613 u107 107),Z7784,Z294⟩,⟨Z1103,Z5777,Z1103,Z1103⟩,⟨Z1919,(R Z6486 u116 116),Z1919,Z1919⟩,⟨(R u121 Z2957 121),(R Z7134 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z456 12),Z5010,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1228,Z5980,Z1228,Z1228⟩,⟨Z2151,Z6658,Z2151,Z2151⟩,⟨Z3373,(R Z7339 u77 77),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),Z5310,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6146,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2418 63),Z6835,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3799,(R Z7488 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4430,(R Z7683 u116 116),(R u1 Z41 1)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5629,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1746,Z6360,Z1746,Z1746⟩,⟨(R u126 Z2812 126),Z7010,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4643,Z7850,(R u71 Z320 71)⟩,⟨Z1129,(R Z5800 u107 107),Z1129,Z1129⟩,⟨(R u104 Z1963 104),Z6522,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7198,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z493,Z5045,Z493,Z493⟩,⟨(R u121 Z1280 121),Z6020,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R Z6712 u116 116),Z2196,Z2196⟩,⟨Z3443,(R Z7384 u77 77),Z3443,Z3443⟩⟩,⟨⟨Z772,(R Z5382 u107 107),Z772,Z772⟩,⟨(R u126 Z1544 126),Z6184,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6866,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4092,(R Z7525 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4464,Z7719,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5715,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1788 u36 36),Z6400,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2848,(R Z7056 u77 77),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z337 7),Z4685,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5828 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z6566 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7244,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z606,(R Z5259 u107 107),Z606,Z606⟩,⟨(R u91 Z1372 91),Z6058,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2254,Z6749,Z2254,Z2254⟩,⟨Z3522,Z7425,Z3522,Z3522⟩⟩,⟨⟨(R Z810 u76 76),Z5410,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1603 u127 127),Z6224,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2560,Z6892,Z2560,Z2560⟩,⟨(R Z4220 u107 107),(R Z7578 u28 28),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4296,Z7622,(R u1 Z11 1)⟩,⟨Z882,(R Z5556 u107 107),Z882,Z882⟩,⟨(R Z1658 u128 128),(R Z6292 u77 77),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2631,(R Z6936 u28 28),Z2631,Z2631⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4578,(R (R Z7757 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5759 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1873,Z6452,Z1873,Z1873⟩,⟨(R u57 Z2945 57),Z7101,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4935,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1213 84),(R Z5869 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2080 104),(R Z6622 u116 116),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3323,(R Z7293 u77 77),Z3323,Z3323⟩⟩,⟨⟨Z695,Z5287,Z695,Z695⟩,⟨(R u91 Z1427 91),Z6116,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6806,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3647,Z7470,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4403,Z7653,(R u65 Z28 65)⟩,⟨Z907,Z5584,Z907,Z907⟩,⟨Z1706,Z6328,Z1706,Z1706⟩,⟨(R (R Z2689 u20 20) u36 36),Z6986,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z298,Z4621,Z7814,Z298⟩,⟨Z1112,(R Z5784 u117 117),Z1112,Z1112⟩,⟨(R Z1923 u117 117),(R Z6494 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),Z7152,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z473,Z5019,Z473,Z473⟩,⟨(R u57 Z1244 57),(R Z5990 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6668 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3382,(R Z7347 u77 77),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),Z5350,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1495,Z6160,Z1495,Z1495⟩,⟨Z2431,(R Z6842 u28 28),Z2431,Z2431⟩,⟨Z3825,Z7503,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4446,(R Z7689 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),Z5636,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1753 100),Z6368,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u126 Z2818 126),Z7021,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4656,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z5805 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z6530,Z1977,Z1977⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7209,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u12 Z547 12),(R Z5051 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6028,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2208,Z6719,Z2208,Z2208⟩,⟨Z3471,Z7402,Z3471,Z3471⟩⟩,⟨⟨Z787,(R Z5387 u107 107),Z787,Z787⟩,⟨Z1553,Z6192,Z1553,Z1553⟩,⟨(R u104 Z2498 104),(R Z6872 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z4104,Z7532,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4535,Z7729,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5730,Z1023,Z1023⟩,⟨(R u100 Z1792 100),(R Z6410 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2874 u117 117),(R Z7064 u77 77),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4696 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5833 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z6576,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),(R Z7251 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z620,Z5265,Z620,Z620⟩,⟨(R u91 Z1378 91),Z6068,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2263 u36 36),Z6758,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3547,Z7437,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),(R Z5512 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6232,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6897,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4236,(R Z7588 u28 28),Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4304,(R Z7633 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),Z5561,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1672 1),Z6304,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,Z6943,Z2656,Z2656⟩⟩,⟨⟨Z269,(R Z4590 u107 107),(R Z7765 u28 28),Z269⟩,⟨Z1077,Z5766,Z1077,Z1077⟩,⟨Z1885,Z6462,Z1885,Z1885⟩,⟨(R u121 Z2949 121),Z7117,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4968,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),Z5962,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),Z6632,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3327,(R Z7300 u77 77),Z3327,Z3327⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),Z5296,(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R u84 Z1438 84),Z6128,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 Z2404 63),Z6814,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3663,Z7475,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4407 u117 117),Z7661,(R u65 Z32 65)⟩,⟨Z915,(R Z5613 u117 117),Z915,Z915⟩,⟨Z1731,Z6340,Z1731,Z1731⟩,⟨Z2731,(R Z6992 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z305 7),Z4631,Z7827,(R u7 Z305 7)⟩,⟨Z1119,(R Z5791 u107 107),Z1119,Z1119⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6502,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7162,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z485,(R Z5026 u107 107),Z485,Z485⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5998,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2177,Z6692,Z2177,Z2177⟩,⟨Z3388,(R (R Z7356 u28 28) u77 77),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),Z5371,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1499 u77 77),Z6168,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2451 u127 127),(R Z6847 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3962,(R Z7510 u116 116),Z3962,Z3962⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4452,(R Z7694 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),Z5644,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1757,Z6378,Z1757,Z1757⟩,⟨(R u63 Z2827 63),Z7033,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4666,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R Z6542 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7223,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z553 12),Z5222,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1326,(R Z6038 u77 77),Z1326,Z1326⟩,⟨(R Z2215 u171 171),Z6731,(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3500,(R Z7413 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z799,Z5395,Z799,Z799⟩,⟨(R u63 Z1563 63),Z6202,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2512 57),Z6884,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4116,Z7551,Z4116,Z4116⟩⟩⟩,⟨⟨⟨Z141,Z4546,(R Z7738 u28 28),Z141⟩,⟨Z1032,Z5740,Z1032,Z1032⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6422,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2878,Z7070,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),Z4703,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1186,Z5845,Z1186,Z1186⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6588,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z3229 63),Z7259,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z652,Z5270,Z652,Z652⟩,⟨(R u91 Z1386 91),Z6080,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u100 Z2285 100),(R Z6772 u77 77),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3608,(R Z7446 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z830 1),Z5518,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1635,(R Z6248 u77 77),Z1635,Z1635⟩,⟨(R Z2607 u116 116),Z6910,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4247,(R Z7593 u28 28),Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4372,(R Z7641 u116 116),(R u65 Z20 65)⟩,⟨Z897,Z5570,Z897,Z897⟩,⟨(R u65 Z1692 65),(R Z6312 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),(R Z6961 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z288,(R Z4600 u107 107),Z7770,Z288⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5771,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1895,Z6470,Z1895,Z1895⟩,⟨(R u121 Z2953 121),(R Z7128 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z446,Z4983,Z446,Z446⟩,⟨Z1224,Z5972,Z1224,Z1224⟩,⟨(R u121 Z2126 121),(R Z6646 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,(R Z7314 u77 77),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z710 7),Z5304,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1461,Z6136,Z1461,Z1461⟩,⟨Z2412,Z6822,Z2412,Z2412⟩,⟨Z3729,Z7483,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4414,Z7672,(R u1 Z36 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5619 u107 107),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u100 Z1740 100),Z6352,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6998 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4636 u117 117),Z7837,(R u7 Z316 7)⟩,⟨Z1125,(R Z5796 u107 107),Z1125,Z1125⟩,⟨(R u104 Z1954 104),Z6510,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3018,(R Z7182 u77 77),Z3018,Z3018⟩⟩,⟨⟨(R Z489 u76 76),Z5034,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6008,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2187 u110 110),(R Z6702 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3427,(R Z7364 u77 77),Z3427,Z3427⟩⟩,⟨⟨Z758,Z5377,Z758,Z758⟩,⟨(R u126 Z1536 126),Z6176,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2461,Z6857,Z2461,Z2461⟩,⟨Z4072,(R Z7520 u116 116),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4458,Z7706,(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),Z5650,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1776,Z6392,Z1776,Z1776⟩,⟨(R u63 Z2836 63),Z7049,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4675,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R Z5819 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6554 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7232,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z561 12),Z5239,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1338,Z6048,Z1338,Z1338⟩,⟨(R u12 Z2246 12),Z6742,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3506,Z7420,Z3506,Z3506⟩⟩,⟨⟨(R Z806 u76 76),Z5403,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u91 Z1584 91),Z6210,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2542 121),Z6888,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4204,(R Z7568 u28 28),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4558,(R (R Z7746 u28 28) u116 116),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1046,(R Z5748 u117 117),Z1046,Z1046⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6434,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z7078,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4715 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1198,(R Z5853 u117 117),Z1198,Z1198⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6596 u116 116),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7274,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z663,(R Z5278 u107 107),Z663,Z663⟩,⟨(R u91 Z1390 91),Z6098,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2310,(R Z6783 u28 28),Z2310,Z2310⟩,⟨Z3613,(R (R Z7451 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),Z5540,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1643,(R Z6260 u77 77),Z1643,Z1643⟩,⟨(R Z2612 u116 116),(R Z6918 u77 77),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4272,Z7599,Z4272,Z4272⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4288,Z7619,(R u1 Z6 1)⟩,⟨Z864,(R Z5552 u107 107),Z864,Z864⟩,⟨(R Z1655 u128 128),(R Z6280 u77 77),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2623,(R Z6931 u77 77),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4570,(R Z7753 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R Z5756 u107 107),Z1060,Z1060⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6446,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u57 Z2939 57),Z7086,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4928 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),(R Z5863 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6616,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3320,(R Z7281 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z689,(R Z5283 u107 107),Z689,Z689⟩,⟨(R u91 (R u84 Z1422 84) 91),Z6110,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6795,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3642,Z7462,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4392,(R Z7649 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),Z5579,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1701 65),Z6322,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,(R Z6980 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z295,(R Z4614 u107 107),(R Z7785 u116 116),Z295⟩,⟨Z1105,Z5780,Z1105,Z1105⟩,⟨(R Z1920 u117 117),(R Z6488 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2958 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z459,(R Z5012 u107 107),Z459,Z459⟩,⟨Z1232,Z5984,Z1232,Z1232⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6660,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3375,(R Z7342 u77 77),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),(R Z5336 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6148,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2420 63),Z6838,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3800,(R Z7491 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4432,Z7684,(R u1 Z42 1)⟩,⟨(R u84 Z950 84),Z5630,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1749 100),(R Z6362 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u126 Z2813 126),Z7012,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4644,(R Z7851 u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5802 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1966 104),Z6524,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7199,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z519 u27 27),(R Z5047 u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1288,(R Z6022 u116 116),Z1288,Z1288⟩,⟨Z2198,Z6713,Z2198,Z2198⟩,⟨Z3445,(R Z7385 u77 77),Z3445,Z3445⟩⟩,⟨⟨Z774,(R Z5383 u107 107),Z774,Z774⟩,⟨(R u126 Z1545 126),Z6186,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u104 Z2485 104),Z6868,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z4096,(R Z7527 u28 28),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4516,(R Z7721 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5718 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1789 u36 36),Z6404,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2858,(R (R Z7058 u28 28) u77 77),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z339 7),Z4686,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5829,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R Z6568 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3197 126),Z7247,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z609,Z5260,Z609,Z609⟩,⟨(R u91 Z1373 91),Z6060,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u12 Z2255 12),Z6753,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3524,Z7427,Z3524,Z3524⟩⟩,⟨⟨Z811,(R Z5413 u117 117),Z811,Z811⟩,⟨Z1606,(R Z6226 u116 116),Z1606,Z1606⟩,⟨Z2564,Z6893,Z2564,Z2564⟩,⟨Z4224,Z7581,Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4300 u117 117),Z7629,(R u1 Z13 1)⟩,⟨Z884,(R Z5557 u107 107),Z884,Z884⟩,⟨Z1659,Z6296,Z1659,Z1659⟩,⟨Z2632,Z6937,Z2632,Z2632⟩⟩,⟨⟨Z247,Z4580,(R Z7758 u28 28),Z247⟩,⟨(R Z1074 u117 117),Z5761,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1874,(R Z6454 u28 28),Z1874,Z1874⟩,⟨(R u57 Z2946 57),(R Z7108 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4944,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),Z5954,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2083,(R Z6624 u116 116),Z2083,Z2083⟩,⟨Z3324,(R Z7295 u77 77),Z3324,Z3324⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R Z5288 u117 117),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6118,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6808 u28 28),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3649,Z7471,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4404,Z7654,(R u65 Z29 65)⟩,⟨Z908,Z5606,Z908,Z908⟩,⟨Z1712,Z6334,Z1712,Z1712⟩,⟨(R (R Z2690 u20 20) u36 36),Z6988,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z302 7),Z4624,Z7819,(R u7 Z302 7)⟩,⟨Z1114,Z5786,Z1114,Z1114⟩,⟨Z1924,(R Z6496 u28 28),Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z7155,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z476,(R Z5021 u107 107),Z476,Z476⟩,⟨(R u57 Z1245 57),(R Z5992 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2164,Z6670,Z2164,Z2164⟩,⟨Z3384,(R Z7352 u77 77),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z736 71),Z5363,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1496 u77 77),(R Z6162 u116 116),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6844 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3854,Z7505,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4448,(R Z7690 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),(R Z5639 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1754 100),Z6370,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2821 u117 117),Z7023,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4658 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R (R Z5807 u107 107) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z6532,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7211,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u12 Z548 12),(R Z5052 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6030,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2209,Z6720,Z2209,Z2209⟩,⟨Z3472,Z7405,Z3472,Z3472⟩⟩,⟨⟨Z788,(R Z5388 u107 107),Z788,Z788⟩,⟨Z1556,(R Z6194 u28 28),Z1556,Z1556⟩,⟨(R (R Z2503 u110 110) u128 128),Z6873,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R Z4108 u117 117),Z7533,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4536,(R Z7734 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z5735,Z1025,Z1025⟩,⟨(R u100 Z1794 100),(R Z6412 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7065 u77 77),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4698,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1177,Z5835,Z1177,Z1177⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6578,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u126 Z3208 126),(R Z7253 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z621,Z5266,Z621,Z621⟩,⟨(R u91 Z1379 91),Z6074,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u100 Z2279 100),Z6760,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3548,Z7438,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z825 1),Z5513,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6236 u77 77),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6898,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z4240 u117 117),(R Z7589 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4306,Z7636,(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R Z5562 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1677 1),Z6306,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2658,Z6953,Z2658,Z2658⟩⟩,⟨⟨Z270,(R Z4594 u107 107),(R (R Z7766 u28 28) u116 116),Z270⟩,⟨Z1079,Z5768,Z1079,Z1079⟩,⟨Z1888,Z6464,Z1888,Z1888⟩,⟨(R u121 Z2950 121),(R Z7118 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z436 u77 77),Z4971,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u84 Z1221 84),Z5964,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2115 121),Z6638,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,(R Z7301 u77 77),Z3328,Z3328⟩⟩,⟨⟨(R Z704 u110 110),(R Z5299 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1447,(R Z6130 u28 28),Z1447,Z1447⟩,⟨(R u63 Z2407 63),Z6817,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3665,Z7476,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4408 u117 117),Z7663,(R u65 Z33 65)⟩,⟨Z917,Z5615,Z917,Z917⟩,⟨(R Z1734 u36 36),(R Z6342 u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2735,(R Z6994 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),Z4632,Z7829,(R u7 Z306 7)⟩,⟨Z1121,(R (R Z5792 u107 107) u117 117),Z1121,Z1121⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6504,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7167,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z486,(R Z5027 u107 107),Z486,Z486⟩,⟨(R u121 Z1268 121),Z6002,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2183 u110 110),(R Z6694 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3390,(R (R Z7358 u28 28) u77 77),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R Z5373 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1530 126),(R Z6170 u77 77),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6849,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z4056,Z7511,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4455 u117 117),(R (R Z7695 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),Z5645,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1758,Z6380,Z1758,Z1758⟩,⟨(R u63 Z2830 63),Z7038,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4667,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5814 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z6544 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7224,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z555 12),Z5227,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1328,(R Z6040 u77 77),Z1328,Z1328⟩,⟨Z2242,(R Z6732 u77 77),Z2242,Z2242⟩,⟨Z3501,Z7416,Z3501,Z3501⟩⟩,⟨⟨Z800,(R Z5399 u117 117),Z800,Z800⟩,⟨(R Z1574 u27 27),Z6204,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2518 57),(R Z6885 u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4192,Z7553,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4548,(R (R Z7739 u28 28) u116 116),(R u12 Z152 12)⟩,⟨Z1034,Z5741,Z1034,Z1034⟩,⟨(R u100 Z1846 100),Z6424,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2885,(R Z7072 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z366 71),Z4704,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1191,(R Z5847 u117 117),Z1191,Z1191⟩,⟨(R u104 Z2064 104),Z6590,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3230 63),Z7266,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z653,Z5274,Z653,Z653⟩,⟨(R u91 Z1387 91),Z6086,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6773 u77 77),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3609,(R Z7447 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z840 65),Z5519,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1637,(R Z6252 u77 77),Z1637,Z1637⟩,⟨(R Z2608 u116 116),Z6911,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4248,(R Z7594 u28 28),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4380,Z7642,(R u65 Z21 65)⟩,⟨Z899,(R Z5573 u117 117),Z899,Z899⟩,⟨(R u65 Z1694 65),Z6314,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),Z6965,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z290,(R Z4602 u107 107),Z7776,Z290⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5772,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1897,Z6472,Z1897,Z1897⟩,⟨(R u121 Z2954 121),(R Z7130 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4985,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1225 84),Z5974,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),(R Z6648 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,(R (R Z7322 u28 28) u77 77),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),Z5305,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1464,Z6138,Z1464,Z1464⟩,⟨(R u63 Z2413 63),Z6823,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3754,(R Z7484 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4415,Z7674,(R u1 Z37 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5622 u107 107),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u100 Z1741 100),Z6354,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z6999 u28 28) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z317 7),Z4640,Z7839,(R u7 Z317 7)⟩,⟨Z1126,(R Z5797 u107 107),Z1126,Z1126⟩,⟨Z1956,Z6512,Z1956,Z1956⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7184 u77 77),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z490 u76 76),Z5036,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6014,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2188 u110 110),(R Z6704 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3428,(R Z7371 u77 77),Z3428,Z3428⟩⟩,⟨⟨Z761,(R Z5378 u117 117),Z761,Z761⟩,⟨(R u126 Z1539 126),Z6178,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6862,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4080,Z7521,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4460,Z7712,(R u65 Z70 65)⟩,⟨(R u84 Z1013 84),(R Z5708 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1779,(R Z6394 u116 116),Z1779,Z1779⟩,⟨(R u63 Z2839 63),Z7050,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z334,Z4676,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5820,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6560 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z3120 u128 128),Z7234,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z564 12),(R Z5243 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1339,Z6052,Z1339,Z1339⟩,⟨Z2248,Z6744,Z2248,Z2248⟩,⟨Z3517,(R Z7421 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R Z807 u76 76),Z5405,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u91 Z1585 91),Z6212,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4210,Z7570,Z4210,Z4210⟩⟩⟩,⟨⟨⟨Z194,Z4560,(R Z7748 u28 28),Z194⟩,⟨Z1047,Z5750,Z1047,Z1047⟩,⟨(R u100 Z1853 100),Z6436,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7079,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4716 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1202,Z5854,Z1202,Z1202⟩,⟨(R u104 Z2070 104),Z6598,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7275,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5279 u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1391 91),Z6100,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2313,Z6787,Z2313,Z2313⟩,⟨Z3632,(R Z7452 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z849 65),Z5543,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1644,(R Z6264 u77 77),Z1644,Z1644⟩,⟨Z2613,(R Z6920 u77 77),Z2613,Z2613⟩,⟨Z4276,Z7606,Z4276,Z4276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4292,Z7620,(R u1 Z7 1)⟩,⟨Z869,(R Z5553 u107 107),Z869,Z869⟩,⟨(R Z1656 u128 128),(R Z6284 u77 77),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2629,Z6932,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4571,(R Z7755 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R (R Z5757 u107 107) u117 117),Z1070,Z1070⟩,⟨(R (R u100 Z1868 100) u116 116),Z6448,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u57 Z2940 57),Z7089,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4929,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1209 84),(R Z5864 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6618,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3321,Z7287,Z3321,Z3321⟩⟩,⟨⟨Z690,Z5285,Z690,Z690⟩,⟨(R u91 Z1424 91),Z6112,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2342 u110 110),(R Z6796 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3644,Z7467,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4396,(R (R Z7650 u28 28) u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z905 84),(R Z5581 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1703 65),Z6324,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2671,Z6981,Z2671,Z2671⟩⟩,⟨⟨Z296,(R Z4615 u107 107),Z7797,Z296⟩,⟨Z1107,Z5781,Z1107,Z1107⟩,⟨(R Z1921 u117 117),Z6490,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2959 121),(R Z7136 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z465,(R Z5017 u117 117),Z465,Z465⟩,⟨Z1235,Z5986,Z1235,Z1235⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6664,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3378,(R (R Z7343 u28 28) u77 77),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),Z5338,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1475,Z6154,Z1475,Z1475⟩,⟨Z2423,(R Z6840 u28 28),Z2423,Z2423⟩,⟨Z3821,Z7495,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4434 u107 107),(R Z7687 u116 116),(R u1 Z43 1)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5632,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u100 Z1750 100),(R Z6364 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u126 Z2815 126),Z7016,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4652,(R Z7852 u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,(R Z6526 u116 116),Z1969,Z1969⟩,⟨(R u57 Z3032 57),(R Z7205 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u91 Z531 91),Z5048,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1296,(R Z6024 u116 116),Z1296,Z1296⟩,⟨Z2202,Z6714,Z2202,Z2202⟩,⟨Z3446,(R (R Z7386 u77 77) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z777 12),(R Z5384 u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u126 Z1546 126),Z6188,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2487,Z6870,Z2487,Z2487⟩,⟨Z4100,(R Z7528 u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4524,Z7722,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5719 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1790 u36 36),Z6406,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7059 u77 77),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4688,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5830,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z6570,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3199 126),(R Z7249 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z615,Z5262,Z615,Z615⟩,⟨(R u91 Z1375 91),(R Z6062 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u12 Z2258 12),(R Z6754 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3545,Z7428,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),Z5415,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,(R Z6228 u116 116),Z1614,Z1614⟩,⟨Z2570,Z6894,Z2570,Z2570⟩,⟨Z4228,Z7582,Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4301,(R Z7630 u116 116),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),Z5559,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1663 1),Z6298,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u179 179),Z6939,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z267,Z4582,(R Z7763 u28 28),Z267⟩,⟨(R Z1075 u117 117),(R Z5764 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1876,(R Z6456 u28 28),Z1876,Z1876⟩,⟨(R u57 Z2947 57),Z7112,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4949,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,Z5956,Z1217,Z1217⟩,⟨(R u57 Z2086 57),Z6628,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,(R (R Z7297 u28 28) u77 77),Z3325,Z3325⟩⟩,⟨⟨(R (R Z701 u77 77) u110 110),Z5290,(R (R Z701 u77 77) u110 110),(R (R Z701 u77 77) u110 110)⟩,⟨(R u84 Z1431 84),Z6124,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,Z6811,Z2401,Z2401⟩,⟨Z3651,(R Z7472 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4405 u117 117),Z7659,(R u65 Z30 65)⟩,⟨Z909,(R Z5608 u107 107),Z909,Z909⟩,⟨Z1717,Z6336,Z1717,Z1717⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6990 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z303 7),Z4628,Z7820,(R u7 Z303 7)⟩,⟨Z1116,(R Z5789 u107 107),Z1116,Z1116⟩,⟨Z1931,Z6498,Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z7159,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z483,(R Z5022 u107 107),Z483,Z483⟩,⟨(R u57 Z1253 57),Z5994,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2166,Z6672,Z2166,Z2166⟩,⟨Z3385,(R (R Z7353 u28 28) u77 77),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z739 71),Z5366,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1497 u77 77),(R Z6164 u116 116),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R Z2449 u107 107),(R Z6845 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3866,Z7506,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4450,(R Z7691 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z999 84),Z5641,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1755,Z6374,Z1755,Z1755⟩,⟨Z2825,(R Z7025 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R Z4660 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z5808 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z6536 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R Z7217 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z550 12),Z5054,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6032,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2210 u171 171),Z6724,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3491,Z7408,Z3491,Z3491⟩⟩,⟨⟨Z794,Z5390,Z794,Z794⟩,⟨(R u63 Z1557 63),(R Z6196 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2507,Z6878,Z2507,Z2507⟩,⟨Z4112,Z7546,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4540 u117 117),(R Z7735 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1027,Z5736,Z1027,Z1027⟩,⟨(R u100 Z1797 100),Z6416,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2876 u127 127),(R Z7067 u77 77),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4700,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5841,Z1182,Z1182⟩,⟨(R u104 Z2058 104),Z6580,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z7254 u28 28),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z623,(R Z5268 u107 107),Z623,Z623⟩,⟨(R u91 Z1384 91),Z6076,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2280,Z6761,Z2280,Z2280⟩,⟨Z3550,Z7440,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z827 1),Z5516,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6240 u77 77),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6899 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4244,(R Z7590 u28 28),Z4244,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4307,Z7637,(R u1 Z18 1)⟩,⟨(R u84 Z894 84),Z5563,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1678 1),Z6308,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2660 u116 116),Z6955,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z271,(R Z4596 u107 107),(R Z7767 u28 28),Z271⟩,⟨Z1082,Z5769,Z1082,Z1082⟩,⟨Z1893,Z6466,Z1893,Z1893⟩,⟨(R u121 Z2951 121),Z7122,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,(R Z4975 u117 117),Z440,Z440⟩,⟨Z1222,(R Z5968 u77 77),Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z6642,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,(R Z7306 u77 77),Z3351,Z3351⟩⟩,⟨⟨Z705,Z5301,Z705,Z705⟩,⟨Z1458,(R Z6132 u28 28),Z1458,Z1458⟩,⟨(R u63 Z2409 63),Z6818,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3666,(R Z7477 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4412,Z7667,(R u65 Z34 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5617 u107 107),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1735 u36 36),(R Z6344 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2738,(R Z6995 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z314 7),(R Z4633 u117 117),(R Z7830 u116 116),(R u7 Z314 7)⟩,⟨Z1123,(R Z5793 u107 107),Z1123,Z1123⟩,⟨(R u104 Z1951 104),Z6506,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7169,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z487 u76 76),Z5029,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1270 121),Z6004,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2185 u110 110),Z6698,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3413,(R (R Z7359 u28 28) u77 77),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),Z5374,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1533 126),(R Z6172 u77 77),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6850,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z4060,Z7516,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4456 u117 117),Z7698,(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),(R Z5647 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1763,Z6386,Z1763,Z1763⟩,⟨Z2831,(R Z7043 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z331 71),Z4668,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5817,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z6546 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7228 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5231 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1336,Z6044,Z1336,Z1336⟩,⟨Z2243,Z6733,Z2243,Z2243⟩,⟨Z3503,Z7417,Z3503,Z3503⟩⟩,⟨⟨Z804,Z5400,Z804,Z804⟩,⟨(R u91 Z1580 91),Z6206,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2535 121),Z6886,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4197,(R Z7555 u116 116),Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4554 u107 107),(R Z7742 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨Z1038,Z5744,Z1038,Z1038⟩,⟨(R u100 Z1848 100),Z6426,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z7073,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4709 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1196,(R Z5848 u117 117),Z1196,Z1196⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6592,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u63 Z3231 63),Z7271,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z654,Z5275,Z654,Z654⟩,⟨(R u91 Z1388 91),Z6092,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2295,(R Z6775 u77 77),Z2295,Z2295⟩,⟨Z3610,(R Z7449 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z843 65),Z5534,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1638,(R (R Z6254 u28 28) u77 77),Z1638,Z1638⟩,⟨(R Z2610 u116 116),Z6913,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4260,(R (R Z7595 u28 28) u116 116),Z4260,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4384,(R Z7645 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),Z5575,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),Z6316,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),(R Z6972 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z291,(R Z4603 u107 107),Z7781,Z291⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5774,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1899,Z6480,Z1899,Z1899⟩,⟨(R u121 Z2955 121),(R Z7131 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4986,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u84 Z1226 84),Z5976,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2131 u107 107),Z6650,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3359,(R Z7326 u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),(R Z5307 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6142,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2415 63),Z6828,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3756,Z7485,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4416,Z7675,(R u1 Z38 1)⟩,⟨(R Z943 u27 27),(R Z5623 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1743,Z6356,Z1743,Z1743⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7002,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z318 71),Z4641,Z7841,(R u71 Z318 71)⟩,⟨Z1127,(R (R Z5798 u107 107) u117 117),Z1127,Z1127⟩,⟨Z1957,Z6518,Z1957,Z1957⟩,⟨(R u57 Z3020 57),(R Z7192 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z491,Z5037,Z491,Z491⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6016,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2194,Z6708,Z2194,Z2194⟩,⟨Z3430,(R Z7377 u77 77),Z3430,Z3430⟩⟩,⟨⟨(R u12 Z770 12),Z5379,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u126 Z1541 126),Z6180,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6863,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4084,(R Z7522 u28 28),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4462,Z7714,(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),Z5710,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1782,(R Z6396 u116 116),Z1782,Z1782⟩,⟨(R u63 Z2840 63),(R Z7053 u77 77),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4682,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5821,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z6562 u28 28) u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7241,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z5245,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨Z1340,Z6054,Z1340,Z1340⟩,⟨(R u12 Z2249 12),Z6745,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3519,Z7422,Z3519,Z3519⟩⟩,⟨⟨Z808,Z5406,Z808,Z808⟩,⟨(R u91 Z1590 91),Z6218,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2548 121),Z6890,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4212,Z7572,Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4562,(R Z7750 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z5753 u107 107),Z1049,Z1049⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6440,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u104 Z2914 104),Z7081,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z387,Z4722,Z387,Z387⟩,⟨(R Z1203 u20 20),Z5855,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2071 104),Z6600,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7277,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5280 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1392 91),Z6102,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6789,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3633,Z7454,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z854 65),Z5548,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1646,(R Z6268 u77 77),Z1646,Z1646⟩,⟨Z2619,(R (R Z6922 u28 28) u77 77),Z2619,Z2619⟩,⟨(R Z4278 u107 107),Z7612,(R Z4278 u107 107),(R Z4278 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4295,(R Z7621 u116 116),(R u1 Z10 1)⟩,⟨Z873,(R (R Z5555 u107 107) u117 117),Z873,Z873⟩,⟨(R Z1657 u128 128),(R (R Z6288 u77 77) u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2630,Z6934,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4576 u117 117),(R Z7756 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5758 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1871,Z6450,Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z7097 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4934,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1212,Z5866,Z1212,Z1212⟩,⟨(R u104 Z2076 104),Z6620,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3322,Z7289,Z3322,Z3322⟩⟩,⟨⟨Z692,Z5286,Z692,Z692⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6114,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6800,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3645,Z7468,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4400,(R Z7651 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),(R Z5582 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1704 65),Z6326,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2677,(R Z6982 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z297,(R Z4616 u107 107),Z7802,Z297⟩,⟨Z1108,(R Z5783 u117 117),Z1108,Z1108⟩,⟨(R Z1922 u117 117),Z6492,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2960 121),Z7139,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z472,Z5018,Z472,Z472⟩,⟨(R u57 Z1242 57),Z5988,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6666 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3380,(R Z7346 u77 77),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R Z5348 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1484,Z6158,Z1484,Z1484⟩,⟨Z2429,(R Z6841 u28 28),Z2429,Z2429⟩,⟨Z3823,(R Z7502 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4440,(R Z7688 u28 28),(R u1 Z44 1)⟩,⟨(R u91 Z958 91),(R Z5634 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u100 Z1752 100),Z6366,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u126 Z2816 126),Z7018,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4655,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R Z5804 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u110 110),(R Z6528 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3046 121),Z7208,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5049,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6026,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2207,Z6717,Z2207,Z2207⟩,⟨Z3447,(R Z7401 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z782,(R (R Z5386 u107 107) u117 117),Z782,Z782⟩,⟨Z1547,Z6190,Z1547,Z1547⟩,⟨(R u104 Z2489 104),Z6871,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z4103,(R (R Z7529 u28 28) u116 116),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4528,(R Z7728 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5723 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1791,Z6408,Z1791,Z1791⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7062 u77 77),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4695 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z5832 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z6572,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),(R Z7250 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z618,Z5263,Z618,Z618⟩,⟨(R u91 Z1377 91),(R Z6064 u28 28),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u12 Z2261 12),Z6756,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3546,Z7433,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),Z5510,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6230,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2576,Z6895,Z2576,Z2576⟩,⟨Z4232,Z7587,Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4303,Z7631,(R u1 Z15 1)⟩,⟨(R Z887 u20 20),Z5560,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),Z6300,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z6940,Z2651,Z2651⟩⟩,⟨⟨Z268,Z4584,(R (R Z7764 u28 28) u116 116),Z268⟩,⟨Z1076,Z5765,Z1076,Z1076⟩,⟨Z1879,Z6460,Z1879,Z1879⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7114,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z427 65),Z4950,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),Z5958,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2089 57),Z6630,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,(R Z7298 u77 77),Z3326,Z3326⟩⟩,⟨⟨(R (R Z702 u77 77) u110 110),(R Z5294 u117 117),(R (R Z702 u77 77) u110 110),(R (R Z702 u77 77) u110 110)⟩,⟨(R u84 Z1435 84),Z6126,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2402,Z6812,Z2402,Z2402⟩,⟨Z3661,Z7473,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4406 u117 117),Z7660,(R u65 Z31 65)⟩,⟨Z910,Z5609,Z910,Z910⟩,⟨Z1729,Z6338,Z1729,Z1729⟩,⟨(R (R Z2692 u20 20) u36 36),Z6991,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z304 7),Z4630,Z7822,(R u7 Z304 7)⟩,⟨Z1118,(R Z5790 u107 107),Z1118,Z1118⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6500,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2964 121),Z7160,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z484,(R Z5023 u107 107),Z484,Z484⟩,⟨(R Z1256 u27 27),Z5996,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2171,Z6690,Z2171,Z2171⟩,⟨Z3386,(R (R Z7355 u28 28) u77 77),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z740 71),Z5370,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1498 u77 77),Z6166,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6846 u28 28) u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3868,Z7508,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4451,(R Z7693 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1001 84),(R Z5643 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1756,Z6376,Z1756,Z1756⟩,⟨Z2826,(R Z7032 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z328 71),Z4664,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5809 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R Z6538 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3079,Z7221,Z3079,Z3079⟩⟩,⟨⟨(R u12 Z551 12),Z5206,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1322,Z6036,Z1322,Z1322⟩,⟨(R Z2212 u171 171),Z6725,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3498,Z7410,Z3498,Z3498⟩⟩,⟨⟨Z798,Z5394,Z798,Z798⟩,⟨(R u63 Z1562 63),Z6200,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2509 57),Z6880,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4115,Z7548,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4544,(R Z7737 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1030,Z5738,Z1030,Z1030⟩,⟨(R Z1817 u107 107),Z6418,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7068,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4702,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1184,Z5844,Z1184,Z1184⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6586,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z3228 63),(R (R Z7255 u28 28) u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z625,Z5269,Z625,Z625⟩,⟨(R u91 Z1385 91),Z6078,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u100 Z2282 100),(R Z6765 u77 77),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3559,(R Z7444 u28 28),Z3559,Z3559⟩⟩,⟨⟨(R u1 Z828 1),(R Z5517 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1634,(R Z6244 u77 77),Z1634,Z1634⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6900,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4246,(R Z7591 u28 28),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4308,Z7639,(R u65 Z19 65)⟩,⟨Z895,Z5564,Z895,Z895⟩,⟨(R u65 Z1689 65),(R Z6310 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),(R Z6957 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z287,(R Z4598 u107 107),(R (R Z7768 u28 28) u116 116),Z287⟩,⟨Z1088,(R Z5770 u117 117),Z1088,Z1088⟩,⟨Z1894,Z6468,Z1894,Z1894⟩,⟨(R u121 Z2952 121),Z7124,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z443 12),Z4977,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1223,Z5970,Z1223,Z1223⟩,⟨(R u121 Z2119 121),Z6644,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,(R (R Z7310 u28 28) u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),(R Z5303 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1459,Z6134,Z1459,Z1459⟩,⟨(R u63 Z2411 63),(R Z6819 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3668,Z7478,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,Z4413,Z7669,Z35⟩,⟨(R Z940 u20 20),(R Z5618 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1736 u36 36),Z6348,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6997 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4634 u117 117),Z7831,(R u7 Z315 7)⟩,⟨Z1124,(R Z5794 u107 107),Z1124,Z1124⟩,⟨(R u104 Z1953 104),Z6508,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7178 u28 28) u77 77),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z5033,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1271 121),Z6006,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2186,Z6700,Z2186,Z2186⟩,⟨Z3425,(R (R (R Z7360 u28 28) u77 77) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z754 u77 77),Z5375,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u126 Z1535 126),Z6174,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6856,Z2454,Z2454⟩,⟨Z4068,Z7518,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4457,Z7699,(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R Z5648 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1765,Z6390,Z1765,Z1765⟩,⟨(R u63 Z2833 63),Z7047,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4674,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5818,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6548 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7231,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z559 12),Z5233,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1337,Z6046,Z1337,Z1337⟩,⟨Z2245,(R Z6738 u28 28),Z2245,Z2245⟩,⟨Z3505,Z7419,Z3505,Z3505⟩⟩,⟨⟨(R Z805 u76 76),Z5401,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1582,Z6208,Z1582,Z1582⟩,⟨(R u121 Z2541 121),Z6887,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4200,Z7563,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4556 u107 107),(R Z7745 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1044,Z5745,Z1044,Z1044⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6428,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7076,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4712 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,Z5850,Z1197,Z1197⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6594 u116 116),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7272,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z657,(R Z5277 u107 107),Z657,Z657⟩,⟨(R u91 Z1389 91),(R Z6094 u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2308,Z6779,Z2308,Z2308⟩,⟨Z3611,(R Z7450 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z845 65),(R Z5538 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1640,(R (R Z6256 u28 28) u77 77),Z1640,Z1640⟩,⟨Z2611,(R Z6917 u77 77),Z2611,Z2611⟩,⟨Z4264,(R Z7596 u28 28),Z4264,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4388 u107 107),(R Z7646 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),(R Z5577 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1698 65),Z6318,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6976,Z2665,Z2665⟩⟩,⟨⟨Z293,(R Z4612 u107 107),Z7783,Z293⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5776,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1902,Z6484,Z1902,Z1902⟩,⟨(R u121 Z2956 121),(R Z7133 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z454 12),Z4989,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u84 Z1227 84),Z5978,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2136,Z6652,Z2136,Z2136⟩,⟨Z3372,(R Z7337 u77 77),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R Z5308 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6144,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2417 63),Z6833,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3795,Z7487,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4428,(R Z7676 u116 116),(R u1 Z39 1)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5628 u117 117),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1744,Z6358,Z1744,Z1744⟩,⟨(R u126 Z2809 126),Z7003,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4642,(R Z7849 u116 116),(R u71 Z319 71)⟩,⟨Z1128,(R Z5799 u107 107),Z1128,Z1128⟩,⟨(R u104 Z1962 104),Z6520,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3021 57),Z7196,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z492 u76 76),Z5040,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1279 121),Z6018,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2195,(R Z6710 u116 116),Z2195,Z2195⟩,⟨Z3441,(R Z7382 u77 77),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z771 12),Z5380,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u126 Z1542 126),Z6182,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6865,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z4088 u107 107),(R Z7524 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨Z87,Z4463,Z7717,Z87⟩,⟨(R (R u84 Z1018 84) u116 116),Z5714,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1787 u36 36),Z6398,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2842 63),(R Z7054 u77 77),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4684,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5826,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R (R Z6564 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7242,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z605,Z5258,Z605,Z605⟩,⟨(R u91 Z1370 91),Z6056,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u12 Z2252 12),(R Z6748 u77 77),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3521,(R Z7424 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z809 u76 76),Z5409,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u91 Z1591 91),Z6220,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2556 u117 117),(R Z6891 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4216,Z7577,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4564,(R Z7751 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z5754 u107 107),Z1051,Z1051⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6442 u116 116),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u104 Z2920 104),Z7083,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u1 Z392 1),Z4723,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),(R Z5858 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2072 104),Z6608,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3318,Z7279,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5281 u107 107) u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1393 91),Z6104,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6790,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3635,Z7455,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z856 65),Z5549,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1649,(R Z6270 u77 77),Z1649,Z1649⟩,⟨Z2620,(R Z6923 u77 77),Z2620,Z2620⟩,⟨Z4284,Z7615,Z4284,Z4284⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41804 ok41804)
